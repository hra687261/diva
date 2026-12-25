//! The first pass: from the syntax tree of `syn` to the program of `ir`. It resolves each
//! name to a local or a function, and finds the types as rustc does.

use std::collections::BTreeSet;

use proc_macro2::Span;
use syn::spanned::Spanned;
use syn::punctuated::Punctuated;
use syn::{BinOp, Ident, Lit, Pat, Token, UnOp};

use crate::contract::{ContractItem, Structs, contract, facts, term, writes};
use crate::ir::{
    Arith, Arm, Block, Cmp, Ctor, EnumInfo, Expr, File, FileError, FnId, Function, Kind, Local, LocalId, Loop,
    Pattern, Result, Stmt, Term, Variant, error, holds_array, unsupported,
};
use crate::modules::{Crate, Def, EnumId, FnDef, ModId, OPTION, Owner, RESULT, StructDef, VecFn};
use crate::types::{IntTy, Ty, Types};

const TYPES: &str = "this type (only integers, `bool`, `char`, tuples, arrays `[T; N]`, slices, `Vec`, `Option`, `Result`, `&T`, and the structs and enums of the crate)";

/// `u32`, the type of the code of a `char`.
const U32: IntTy = IntTy { bits: 32, signed: false };

/// `usize`, the type of an index.
const USIZE: IntTy = IntTy { bits: 64, signed: false };

/// The length `n` of `[T; n]` or `[v; n]`: an integer literal.
fn length(n: &syn::Expr) -> Result<u64> {
    match n {
        syn::Expr::Lit(syn::ExprLit { lit: Lit::Int(i), .. }) => i.base10_parse().or_else(|_| unsupported(n.span(), "this length")),
        _ => unsupported(n.span(), "this length (only an integer literal, for now)"),
    }
}

/// `t` has a type not known yet.
fn has_var(t: &Ty) -> bool {
    match t {
        Ty::Var(_) => true,
        Ty::Tuple(ts) | Ty::Enum(_, ts) => ts.iter().any(has_var),
        Ty::Array(t, _) | Ty::Slice(t) | Ty::Vec(t) => has_var(t),
        _ => false,
    }
}

/// `e`, the left side of `=`, writes into an element of an array.
fn has_index(e: &syn::Expr) -> bool {
    match e {
        syn::Expr::Paren(p) => has_index(&p.expr),
        syn::Expr::Field(f) => has_index(&f.base),
        syn::Expr::Index(_) => true,
        _ => false,
    }
}

/// The type named by `ty`, in the module `m` of the crate `c`, where `Self` is `this`.
fn type_of(c: &Crate, m: ModId, this: Option<Owner>, ty: &syn::Type) -> Result<Ty> {
    match ty {
        syn::Type::Tuple(t) if t.elems.is_empty() => Ok(Ty::Unit),
        syn::Type::Tuple(t) => Ok(Ty::Tuple(t.elems.iter().map(|e| type_of(c, m, this, e)).collect::<Result<_>>()?)),
        // `&[T]` and `&mut [T]` are slices, which share their array
        syn::Type::Reference(r) if matches!(&*r.elem, syn::Type::Slice(_)) => {
            let syn::Type::Slice(s) = &*r.elem else { unreachable!("matched above") };
            Ok(Ty::Slice(Box::new(type_of(c, m, this, &s.elem)?)))
        }
        // `&T` is a `T`: what it points to doesn't change while the reference is used. A
        // `&mut [T; N]` shares the array. A `&mut Vec<T>` is the slice of its elements: a push
        // through it is unsupported.
        syn::Type::Reference(r) if r.mutability.is_none() || matches!(&*r.elem, syn::Type::Array(_)) => {
            type_of(c, m, this, &r.elem)
        }
        syn::Type::Reference(r) if matches!(type_of(c, m, this, &r.elem), Ok(Ty::Vec(_))) => match type_of(c, m, this, &r.elem)? {
            Ty::Vec(u) => Ok(Ty::Slice(u)),
            _ => unreachable!("matched above"),
        },
        syn::Type::Paren(p) => type_of(c, m, this, &p.elem),
        syn::Type::Array(a) => Ok(Ty::Array(Box::new(type_of(c, m, this, &a.elem)?), length(&a.len)?)),
        syn::Type::Path(p) if p.qself.is_none() => {
            if let Some(id) = p.path.get_ident() {
                if id == "bool" {
                    return Ok(Ty::Bool);
                }
                if id == "char" {
                    return Ok(Ty::Char);
                }
                if let Some(t) = IntTy::named(&id.to_string()) {
                    return Ok(Ty::Int(t));
                }
            }
            // the generic arguments of the last name: `Option<i32>`
            let mut path = p.path.clone();
            let args = match path.segments.last_mut().map(|s| std::mem::take(&mut s.arguments)) {
                Some(syn::PathArguments::AngleBracketed(a)) => a.args.into_iter().collect(),
                _ => Vec::new(),
            };
            match c.path(m, this, &path) {
                Some(Def::Struct(s)) if args.is_empty() => Ok(Ty::Struct(s)),
                Some(Def::Vec) if args.len() == 1 => match &args[0] {
                    syn::GenericArgument::Type(t) => Ok(Ty::Vec(Box::new(type_of(c, m, this, t)?))),
                    a => unsupported(a.span(), TYPES),
                },
                Some(Def::Enum(e)) if args.len() == c.enums[e].params => {
                    let ts = args.iter().map(|a| match a {
                        syn::GenericArgument::Type(t) => type_of(c, m, this, t),
                        _ => unsupported(a.span(), TYPES),
                    });
                    Ok(Ty::Enum(e, ts.collect::<Result<_>>()?))
                }
                _ => unsupported(ty.span(), TYPES),
            }
        }
        _ => unsupported(ty.span(), TYPES),
    }
}

/// The fields of the struct `s`, in order, with their types.
fn struct_fields(c: &Crate, s: &StructDef) -> Result<Vec<(String, Ty)>> {
    let item = s.item;
    if !item.generics.params.is_empty() || item.generics.where_clause.is_some() {
        return unsupported(item.generics.span(), "generic structs (for now)");
    }
    let syn::Fields::Named(fields) = &item.fields else {
        return unsupported(item.span(), "this struct (only structs with named fields, for now)");
    };
    fields
        .named
        .iter()
        .map(|f| {
            let name = f.ident.as_ref().expect("a named field has a name").to_string();
            Ok((name, type_of(c, s.module, None, &f.ty)?))
        })
        .collect()
}

/// The variants of the enum `e`: their constructors, with the types of their fields.
/// `Option` is `Some(T)` or `None`, and `Result` is `Ok(T)` or `Err(E)`.
fn enum_info(c: &Crate, id: EnumId) -> Result<EnumInfo> {
    let e = &c.enums[id];
    let Some((m, item)) = e.item else {
        // the number of fields of each variant
        let fields = if id == OPTION { [1, 0] } else { [1, 1] };
        let variants = (e.variants.iter().zip(fields).enumerate())
            .map(|(i, (v, n))| Variant { ctor: v.clone(), fields: vec![(None, Ty::Param(i)); n] })
            .collect();
        return Ok(EnumInfo { params: e.params, variants });
    };
    if !item.generics.params.is_empty() || item.generics.where_clause.is_some() {
        return unsupported(item.generics.span(), "generic enums (for now)");
    }
    let mut variants = Vec::new();
    for v in &item.variants {
        if let Some((_, d)) = &v.discriminant {
            return unsupported(d.span(), "the value of a variant (for now)");
        }
        let fields = v
            .fields
            .iter()
            .map(|f| Ok((f.ident.as_ref().map(Ident::to_string), type_of(c, m, None, &f.ty)?)))
            .collect::<Result<_>>()?;
        variants.push(Variant { ctor: format!("{}::{}", e.name, v.ident), fields });
    }
    Ok(EnumInfo { params: 0, variants })
}

/// The index of the field `m` among the fields `fields` of a variant.
fn member(at: Span, fields: &[(Option<String>, Ty)], m: &syn::Member) -> Result<usize> {
    let i = match m {
        syn::Member::Named(x) => fields.iter().position(|(f, _)| f.as_ref().is_some_and(|f| x == f)),
        syn::Member::Unnamed(i) => Some(i.index as usize).filter(|i| *i < fields.len()),
    };
    i.map_or_else(|| unsupported(at, "this field"), Ok)
}

/// The name defined by `p`, which is a name or `_`, and whether it is `mut`.
fn pattern(p: &Pat) -> Result<(String, bool)> {
    match p {
        Pat::Ident(i) if i.by_ref.is_none() && i.subpat.is_none() => {
            Ok((i.ident.to_string(), i.mutability.is_some()))
        }
        Pat::Wild(_) => Ok(("_".to_string(), false)),
        _ => unsupported(p.span(), "this pattern (only a name or `_`)"),
    }
}

/// The name of `p`, if it is a single name, such as `x` or `f`.
fn single_name(p: &syn::ExprPath) -> Option<&Ident> {
    if p.qself.is_some() { None } else { p.path.get_ident() }
}

/// `e` is the function `path` of the standard library, written in full, such as
/// `std::process::exit`.
fn is_std(e: &syn::Expr, path: [&str; 3]) -> bool {
    let syn::Expr::Path(p) = e else { return false };
    p.qself.is_none()
        && p.path.leading_colon.is_none()
        && p.path.segments.len() == path.len()
        && p.path.segments.iter().zip(path).all(|(s, x)| s.ident == x)
}

/// The operator of the call `m`, if it is `a.checked_add(b)` or another `checked_*` method.
fn checked_op(m: &syn::ExprMethodCall) -> Option<Arith> {
    let op = match m.method.to_string().as_str() {
        "checked_add" => Arith::Add,
        "checked_sub" => Arith::Sub,
        "checked_mul" => Arith::Mul,
        "checked_div" => Arith::Div,
        "checked_rem" => Arith::Rem,
        _ => return None,
    };
    (m.args.len() == 1 && m.turbofish.is_none()).then_some(op)
}

/// `e` is `a.checked_add(b)`, or another `checked_*` method: the call and its operator.
fn checked_call(e: &syn::Expr) -> Option<(&syn::ExprMethodCall, Arith)> {
    match e {
        syn::Expr::MethodCall(m) => checked_op(m).map(|op| (m, op)),
        syn::Expr::Paren(p) => checked_call(&p.expr),
        _ => None,
    }
}

/// The uses of `a.checked_add(b)` that the frontend supports.
const CHECKED_USES: &str =
    "this use of `checked_*` (only `unwrap`, `expect`, `unwrap_or`, `is_some`, `is_none`, `match` and `if let`)";

/// A pattern on an `Option`: `Some(p)`, `None`, or `_`, which matches both.
enum OptionPat<'a> {
    Some(&'a Pat),
    None,
    Any,
}

fn option_pattern(p: &Pat) -> Result<OptionPat<'_>> {
    match p {
        Pat::TupleStruct(t) if t.qself.is_none() && t.path.is_ident("Some") && t.elems.len() == 1 => {
            Ok(OptionPat::Some(&t.elems[0]))
        }
        Pat::Ident(i) if i.ident == "None" && i.subpat.is_none() && i.by_ref.is_none() => Ok(OptionPat::None),
        Pat::Path(n) if n.qself.is_none() && n.path.is_ident("None") => Ok(OptionPat::None),
        Pat::Wild(_) => Ok(OptionPat::Any),
        _ => unsupported(p.span(), "this pattern (only `Some(x)`, `None` and `_`)"),
    }
}

/// The operator of `x op= e`.
fn update_op(op: &BinOp) -> Option<Arith> {
    Some(match op {
        BinOp::AddAssign(_) => Arith::Add,
        BinOp::SubAssign(_) => Arith::Sub,
        BinOp::MulAssign(_) => Arith::Mul,
        BinOp::DivAssign(_) => Arith::Div,
        BinOp::RemAssign(_) => Arith::Rem,
        BinOp::BitAndAssign(_) => Arith::BitAnd,
        BinOp::BitOrAssign(_) => Arith::BitOr,
        BinOp::BitXorAssign(_) => Arith::BitXor,
        _ => return None,
    })
}

/// The other binary operators.
pub enum Op {
    Arith(Arith),
    Cmp(Cmp),
    And,
    Or,
}

pub fn binary_op(op: &BinOp) -> Option<Op> {
    Some(match op {
        BinOp::Add(_) => Op::Arith(Arith::Add),
        BinOp::Sub(_) => Op::Arith(Arith::Sub),
        BinOp::Mul(_) => Op::Arith(Arith::Mul),
        BinOp::Div(_) => Op::Arith(Arith::Div),
        BinOp::Rem(_) => Op::Arith(Arith::Rem),
        BinOp::BitAnd(_) => Op::Arith(Arith::BitAnd),
        BinOp::BitOr(_) => Op::Arith(Arith::BitOr),
        BinOp::BitXor(_) => Op::Arith(Arith::BitXor),
        BinOp::Eq(_) => Op::Cmp(Cmp::Eq),
        BinOp::Ne(_) => Op::Cmp(Cmp::Ne),
        BinOp::Lt(_) => Op::Cmp(Cmp::Lt),
        BinOp::Le(_) => Op::Cmp(Cmp::Le),
        BinOp::Gt(_) => Op::Cmp(Cmp::Gt),
        BinOp::Ge(_) => Op::Cmp(Cmp::Ge),
        BinOp::And(_) => Op::And,
        BinOp::Or(_) => Op::Or,
        _ => return None,
    })
}

/// `if c { t } else { e }`
fn if_else(c: Expr, t: Expr, e: Expr) -> Kind {
    let then = Block::new(t.span, Vec::new(), Some(Box::new(t)));
    Kind::If(Box::new(c), then, Some(Box::new(e)))
}

fn boolean(at: Span, b: bool) -> Expr {
    Expr::new(at, Kind::Bool(b))
}

/// The macros of the standard library that the frontend knows.
enum StdMacro {
    /// `panic!`, `unreachable!`, `todo!` and `unimplemented!`
    Panic,
    Assert,
    Vec,
}

impl StdMacro {
    fn of(path: &syn::Path) -> Option<StdMacro> {
        let name = path.get_ident()?;
        if name == "panic" || name == "unreachable" || name == "todo" || name == "unimplemented" {
            Some(StdMacro::Panic)
        } else if name == "assert" {
            Some(StdMacro::Assert)
        } else if name == "vec" {
            Some(StdMacro::Vec)
        } else {
            None
        }
    }
}

/// `args` is empty, or a message that is a string literal.
fn message(at: Span, args: &[syn::Expr]) -> Result<()> {
    match args {
        [] | [syn::Expr::Lit(syn::ExprLit { lit: Lit::Str(_), .. })] => Ok(()),
        _ => unsupported(at, "this message (only a string literal, for now)"),
    }
}

/// How a method gets `self`.
#[derive(Clone, Copy, PartialEq)]
enum Receiver {
    /// `self` or `mut self`
    Value,
    /// `&self`: the value, as for any `&T`
    Shared,
    /// `&mut self`: the method gives its result and the new value of `self`, which the
    /// call writes back to the receiver
    Mut,
}

/// The types of the parameters and of the result of a function. A method gets `self`
/// first.
struct Signature {
    params: Vec<Local>,
    result: Ty,
    receiver: Option<Receiver>,
}

/// The type of the values of `owner`.
fn owner_type(owner: Owner) -> Ty {
    match owner {
        Owner::Struct(s) => Ty::Struct(s),
        Owner::Enum(e) => Ty::Enum(e, Vec::new()),
    }
}

/// The signature of the function `f`. Only functions without generics, whose parameters
/// are names, are supported.
fn signature(c: &Crate, f: &FnDef) -> Result<Signature> {
    let (sig, m) = (f.sig, f.module);
    if sig.constness.is_some() || sig.asyncness.is_some() || sig.abi.is_some() {
        return unsupported(sig.span(), "`const`, `async` and `extern` functions");
    }
    if !matches!(sig.safety, syn::Safety::Default) {
        return unsupported(sig.span(), "`unsafe` functions");
    }
    if !sig.generics.params.is_empty() || sig.generics.where_clause.is_some() {
        return unsupported(sig.generics.span(), "generic functions (for now)");
    }
    let mut params = Vec::new();
    let mut receiver = None;
    for input in &sig.inputs {
        match input {
            syn::FnArg::Typed(p) => {
                let (name, mutable) = pattern(&p.pat)?;
                params.push(Local { name, mutable, ty: type_of(c, m, f.owner, &p.ty)? });
            }
            syn::FnArg::Receiver(r) => {
                let other = || unsupported(r.span(), "this `self` (only `self`, `&self` and `&mut self`, for now)");
                let Some(owner) = f.owner else { return other() };
                let (kind, mutable) = match &r.kind {
                    syn::ReceiverKind::Value => (Receiver::Value, r.mutability.is_some()),
                    syn::ReceiverKind::Reference(_, _, None) => (Receiver::Shared, false),
                    syn::ReceiverKind::Reference(_, _, Some(_)) => (Receiver::Mut, true),
                    _ => return other(),
                };
                receiver = Some(kind);
                params.push(Local { name: "self".to_string(), mutable, ty: owner_type(owner) });
            }
        }
    }
    let result = match &sig.output {
        syn::ReturnType::Default => Ty::Unit,
        syn::ReturnType::Type(_, t) => type_of(c, m, f.owner, t)?,
    };
    Ok(Signature { params, result, receiver })
}

/// The lowering of one function.
struct Lower<'a> {
    krate: &'a Crate<'a>,
    /// The module of the function: names are resolved there.
    module: ModId,
    /// The type of the `impl` of the function, if it is in one: `Self`.
    this: Option<Owner>,
    /// `self`, in a method with `&mut self`: a `return` gives the result and `self`.
    write_back: Option<LocalId>,
    signatures: &'a [Signature],
    /// The fields of each struct, with their types.
    structs: &'a [Vec<(String, Ty)>],
    /// The variants of each enum.
    enums: &'a [EnumInfo],
    /// The type of the result of the function.
    result: Ty,
    types: Types,
    locals: Vec<Local>,
    /// The locals in scope, the last one defined last.
    scope: Vec<LocalId>,
    calls: BTreeSet<FnId>,
    /// The function `main`, which the program runs: no function may call it.
    main: Option<FnId>,
}

impl Lower<'_> {
    fn define(&mut self, l: Local) -> LocalId {
        self.locals.push(l);
        let x = self.locals.len() - 1;
        self.scope.push(x);
        x
    }

    /// The local in scope named `x`.
    fn local(&self, x: &Ident) -> Option<LocalId> {
        self.scope.iter().rev().copied().find(|&l| *x == self.locals[l].name)
    }

    fn unify(&mut self, at: Span, a: &Ty, b: &Ty) -> Result<()> {
        self.types
            .unify(a, b)
            .or_else(|_| unsupported(at, "this expression: DIVA can't find its type"))
    }

    /// `t` is an integer type.
    fn integer(&mut self, at: Span, t: &Ty) -> Result<()> {
        let i = self.types.fresh_int();
        self.unify(at, t, &i)
    }

    /// A value of type `t` may hold an array: it does, or its type isn't known yet.
    fn may_hold(&self, t: &Ty) -> bool {
        let t = self.types.deep(t);
        has_var(&t) || holds_array(&t, self.structs, self.enums, false)
    }

    /// `e`, of type `t`, with its own copy of the arrays that it holds (`Kind::Copy`). A value
    /// read from a place gets one, since the place or a reference to it may change after.
    fn copy(&self, e: Expr, t: Ty) -> Expr {
        if self.may_hold(&t) { Expr::new(e.span, Kind::Copy(Box::new(e), t)) } else { e }
    }

    /// `e` as a place, without a copy, if it is one: a local, or a field or an element of a
    /// place. Its type.
    fn place(&mut self, e: &syn::Expr) -> Result<Option<(Expr, Ty)>> {
        let at = e.span();
        match e {
            syn::Expr::Paren(p) => self.place(&p.expr),
            syn::Expr::Group(g) => self.place(&g.expr),
            syn::Expr::Path(p) => Ok(single_name(p)
                .and_then(|x| self.local(x))
                .map(|l| (Expr::new(at, Kind::Local(l)), self.locals[l].ty.clone()))),
            syn::Expr::Field(f) => {
                let Some((base, t)) = self.place(&f.base)? else { return Ok(None) };
                let (i, ty) = self.field(at, &t, &f.member)?;
                Ok(Some((Expr::new(at, Kind::Field(Box::new(base), i)), ty)))
            }
            syn::Expr::Index(ix) => {
                let Some((base, t)) = self.place(&ix.expr)? else { return Ok(None) };
                let (k, ty) = self.element(at, base, &t, &ix.index, Vec::new(), |a, j| Kind::Index(a, j))?;
                Ok(Some((Expr::new(at, k), ty)))
            }
            _ => Ok(None),
        }
    }

    /// `e` without a copy: the place if it is one (`place`), the slice `a[i..j]`, which is
    /// behind a reference or a receiver, or else its value.
    fn operand(&mut self, e: &syn::Expr) -> Result<(Expr, Ty)> {
        if let syn::Expr::Index(ix) = e {
            if let syn::Expr::Range(r) = &*ix.index {
                let (a, ta) = self.operand(&ix.expr)?;
                let (k, t) = self.range_slice(e.span(), a, &ta, r)?;
                return Ok((Expr::new(e.span(), k), t));
            }
        }
        if let Some(p) = self.place(e)? {
            return Ok(p);
        }
        self.expr(e)
    }

    /// The type of the elements of an array, a slice or a `Vec` of type `t`.
    fn elem_of(&self, at: Span, t: &Ty) -> Result<Ty> {
        match self.types.resolve(t) {
            Ty::Array(elem, _) | Ty::Slice(elem) | Ty::Vec(elem) => Ok(*elem),
            _ => unsupported(at, "this index (only on an array, a slice or a `Vec`, for now)"),
        }
    }

    /// The parts of `s()`, an array, a slice or a `Vec` of type `t`: the array that holds its
    /// elements, the index of the first one there (`None` for `0`), and their number. A slice
    /// is `(array, offset, length)`, and a `Vec` is `(array, length)`.
    fn parts(&self, at: Span, s: &dyn Fn() -> Expr, t: &Ty) -> (Expr, Option<Expr>, Expr) {
        let part = |j| Expr::new(at, Kind::Field(Box::new(s()), j));
        match self.types.resolve(t) {
            Ty::Array(_, n) => (s(), None, Expr::new(at, Kind::Int(n.to_string()))),
            Ty::Slice(_) => (part(0), Some(part(1)), part(2)),
            Ty::Vec(_) => (part(0), None, part(1)),
            _ => unreachable!("`elem_of` checks the type"),
        }
    }

    /// The array that holds the element `x` of `s()`, of type `t` (`parts`), and its index
    /// there.
    fn cell(&self, at: Span, s: &dyn Fn() -> Expr, t: &Ty, x: Expr) -> (Expr, Expr) {
        let (array, offset, _) = self.parts(at, s, t);
        let j = match offset {
            Some(o) => Expr::new(at, Kind::Exact(Arith::Add, Box::new(o), Box::new(x))),
            None => x,
        };
        (array, j)
    }

    /// `k(a, j)` for the element `base[i]` of an array, a slice or a `Vec` `base` of type `t`,
    /// and the type of the elements: `a` is the array that holds it, and `j` its index there
    /// (`cell`). Unless `base` is an array, `i` must be below its length, else Rust panics.
    /// `before`: statements that come first, unless `base` is an array.
    fn element<K>(&mut self, at: Span, base: Expr, t: &Ty, i: &syn::Expr, before: Vec<Stmt>, k: K) -> Result<(Kind, Ty)>
    where
        K: FnOnce(Box<Expr>, Box<Expr>) -> Kind,
    {
        if let syn::Expr::Range(r) = i {
            return unsupported(r.span(), "this slice (only `&a[i..j]` and `&mut a[i..j]`, for now)");
        }
        let elem = self.elem_of(at, t)?;
        let (v, ti) = self.expr(i)?;
        self.unify(i.span(), &ti, &Ty::Int(USIZE))?;
        if let Ty::Array(..) = self.types.resolve(t) {
            return Ok((k(Box::new(base), Box::new(v)), elem));
        }
        let scope = self.scope.len();
        let s = self.define(Local { name: "%s".to_string(), mutable: false, ty: t.clone() });
        let x = self.define(Local { name: "%i".to_string(), mutable: false, ty: Ty::Int(USIZE) });
        let l = self.define(Local { name: "%l".to_string(), mutable: false, ty: Ty::Int(USIZE) });
        self.scope.truncate(scope);
        let local = |y| Expr::new(at, Kind::Local(y));
        let below = Expr::new(at, Kind::Cmp(Cmp::Lt, Box::new(local(x)), Box::new(local(l))));
        let (_, _, len) = self.parts(at, &|| local(s), t);
        let mut stmts = before;
        stmts.extend([
            Stmt::Let { span: at, local: s, value: base },
            Stmt::Let { span: i.span(), local: x, value: v },
            Stmt::Let { span: at, local: l, value: len },
            Stmt::Expr(Expr::new(at, Kind::Assert(Box::new(below)))),
        ]);
        let (array, j) = self.cell(at, &|| local(s), t, local(x));
        let value = Expr::new(at, k(Box::new(array), Box::new(j)));
        Ok((Kind::Block(Block::new(at, stmts, Some(Box::new(value)))), elem))
    }

    /// `&base[r]`, where `base` is an array, a slice or a `Vec` of type `t`: the slice of the elements
    /// from `lo` to `hi`, excluded, that shares the array of `base`. A bound left out is `0`
    /// or the length. Rust panics unless `lo <= hi <= len`.
    fn range_slice(&mut self, at: Span, base: Expr, t: &Ty, r: &syn::ExprRange) -> Result<(Kind, Ty)> {
        let elem = self.elem_of(at, t)?;
        let usize = Ty::Int(USIZE);
        let scope = self.scope.len();
        let s = self.define(Local { name: "%s".to_string(), mutable: false, ty: t.clone() });
        let lo = self.define(Local { name: "%lo".to_string(), mutable: false, ty: usize.clone() });
        let hi = self.define(Local { name: "%hi".to_string(), mutable: false, ty: usize.clone() });
        self.scope.truncate(scope);
        let local = |y| Expr::new(at, Kind::Local(y));
        let int = |k: u64| Expr::new(at, Kind::Int(k.to_string()));
        let (array, offset, len) = self.parts(at, &|| local(s), t);
        let (_, _, len_again) = self.parts(at, &|| local(s), t);
        let mut bound = |e: &Option<Box<syn::Expr>>, missing: Expr| -> Result<Expr> {
            let Some(e) = e else { return Ok(missing) };
            let (v, tv) = self.expr(e)?;
            self.unify(e.span(), &tv, &usize)?;
            Ok(v)
        };
        let vlo = bound(&r.start, int(0))?;
        let mut vhi = bound(&r.end, len)?;
        if matches!(r.limits, syn::RangeLimits::Closed(_)) {
            vhi = Expr::new(at, Kind::Arith(Arith::Add, Box::new(vhi), Box::new(int(1)), usize.clone()));
        }
        let le = |a, b| Expr::new(at, Kind::Assert(Box::new(Expr::new(at, Kind::Cmp(Cmp::Le, Box::new(a), Box::new(b))))));
        let stmts = vec![
            Stmt::Let { span: at, local: s, value: base },
            Stmt::Let { span: at, local: lo, value: vlo },
            Stmt::Let { span: at, local: hi, value: vhi },
            Stmt::Expr(le(local(lo), local(hi))),
            Stmt::Expr(le(local(hi), len_again)),
        ];
        let exact = |op, a, b| Expr::new(at, Kind::Exact(op, Box::new(a), Box::new(b)));
        let offset = match offset {
            Some(o) => exact(Arith::Add, o, local(lo)),
            None => local(lo),
        };
        let fields = vec![(0, array), (1, offset), (2, exact(Arith::Sub, local(hi), local(lo)))];
        let value = Expr::new(at, Kind::Struct(fields));
        Ok((Kind::Block(Block::new(at, stmts, Some(Box::new(value)))), Ty::Slice(Box::new(elem))))
    }

    /// The statements that compute `v`, of type `tv`, in a new local, and that local, unless
    /// `t` is an array type: Rust computes `v` before `s[i]` in `s[i] = v`. For an array,
    /// `SetIndex` already does.
    fn first(&mut self, at: Span, t: &Ty, v: Expr, tv: Ty) -> (Vec<Stmt>, Expr) {
        if matches!(self.types.resolve(t), Ty::Array(..)) {
            return (Vec::new(), v);
        }
        let scope = self.scope.len();
        let x = self.define(Local { name: "%v".to_string(), mutable: false, ty: tv });
        self.scope.truncate(scope);
        (vec![Stmt::Let { span: at, local: x, value: v }], Expr::new(at, Kind::Local(x)))
    }

    /// `v`, of type `t`, where a value of type `expected` is expected: a `&[T; N]` or a
    /// `&Vec<T>` becomes the slice of all its elements, as in Rust.
    fn coerce(&mut self, at: Span, v: Expr, t: &Ty, expected: &Ty) -> Result<Expr> {
        if let (Ty::Slice(u), Ty::Array(w, _) | Ty::Vec(w)) = (self.types.resolve(expected), self.types.resolve(t)) {
            self.unify(at, &u, &w)?;
            let scope = self.scope.len();
            let s = self.define(Local { name: "%s".to_string(), mutable: false, ty: t.clone() });
            self.scope.truncate(scope);
            let local = || Expr::new(at, Kind::Local(s));
            let (array, offset, len) = self.parts(at, &local, t);
            let offset = offset.unwrap_or_else(|| Expr::new(at, Kind::Int("0".to_string())));
            let value = Expr::new(at, Kind::Struct(vec![(0, array), (1, offset), (2, len)]));
            let stmts = vec![Stmt::Let { span: at, local: s, value: v }];
            return Ok(Expr::new(at, Kind::Block(Block::new(at, stmts, Some(Box::new(value))))));
        }
        self.unify(at, t, expected)?;
        Ok(v)
    }

    /// The `mut` local that `e`, the left side of `=` or `+=`, names.
    fn assigned(&self, e: &syn::Expr) -> Result<LocalId> {
        let x = match e {
            syn::Expr::Path(p) => single_name(p).and_then(|x| self.local(x)),
            _ => None,
        };
        match x {
            Some(x) if self.locals[x].mutable => Ok(x),
            _ => unsupported(e.span(), "this left side of `=` (only a `mut` local or its fields)"),
        }
    }

    /// The index of the field `m` of the struct type `t`, and the type of the field.
    fn field(&self, at: Span, t: &Ty, m: &syn::Member) -> Result<(usize, Ty)> {
        if let (Ty::Tuple(ts), syn::Member::Unnamed(i)) = (self.types.resolve(t), m) {
            if let Some(ty) = ts.get(i.index as usize) {
                return Ok((i.index as usize, ty.clone()));
            }
        }
        let Ty::Struct(s) = self.types.resolve(t) else {
            return unsupported(at, "this field: DIVA can't find the type of the struct");
        };
        let syn::Member::Named(x) = m else { return unsupported(at, "fields without names (for now)") };
        let fields = &self.structs[s];
        match fields.iter().position(|(f, _)| x == f) {
            Some(i) => Ok((i, fields[i].1.clone())),
            None => unsupported(at, "this field"),
        }
    }

    /// `S { a: e1, b: e2 }`, or `S { a: e1, ..x }` for a local `x`.
    fn struct_value(&mut self, s: &syn::ExprStruct) -> Result<(Kind, Ty)> {
        if let Some(c) = s.qself.is_none().then(|| self.variant(&s.path)).flatten() {
            return self.ctor_struct(s, c);
        }
        let sid = match self.krate.path(self.module, self.this, &s.path) {
            Some(Def::Struct(sid)) if s.qself.is_none() => sid,
            _ => return unsupported(s.path.span(), "this struct (only the structs of the crate)"),
        };
        let ty = Ty::Struct(sid);
        let n = self.structs[sid].len();
        let mut fields = Vec::new();
        for f in &s.fields {
            let (i, tf) = self.field(f.span(), &ty, &f.member)?;
            let (v, t) = self.expr(&f.expr)?;
            self.unify(f.expr.span(), &t, &tf)?;
            fields.push((i, v));
        }
        if let Some(rest) = &s.rest {
            let base = match &**rest {
                syn::Expr::Path(p) => single_name(p).and_then(|x| self.local(x)),
                _ => None,
            };
            let Some(base) = base else {
                return unsupported(rest.span(), "this `..` (only `..x` for a local `x`, for now)");
            };
            let tb = self.locals[base].ty.clone();
            self.unify(rest.span(), &tb, &ty)?;
            for i in 0..n {
                if !fields.iter().any(|(j, _)| *j == i) {
                    let x = Expr::new(rest.span(), Kind::Local(base));
                    let f = Expr::new(rest.span(), Kind::Field(Box::new(x), i));
                    fields.push((i, self.copy(f, self.structs[sid][i].1.clone())));
                }
            }
        }
        Ok((Kind::Struct(fields), ty))
    }

    /// The variant that `p` names, if it names one.
    fn variant(&self, p: &syn::Path) -> Option<Ctor> {
        match self.krate.path(self.module, self.this, p)? {
            Def::Variant(enum_, variant) => Some(Ctor { enum_, variant }),
            _ => None,
        }
    }

    /// The type of the values of the variant `c`, with new variables for the parameters of
    /// its enum, and the types of its fields.
    fn instance(&mut self, c: Ctor) -> (Ty, Vec<Ty>) {
        let enums = self.enums;
        let info = &enums[c.enum_];
        let args: Vec<Ty> = (0..info.params).map(|_| self.types.fresh()).collect();
        let fields = info.variants[c.variant].fields.iter().map(|(_, t)| t.subst(&args)).collect();
        (Ty::Enum(c.enum_, args), fields)
    }

    /// `C(args)`: the variant `c`, with the fields `args`.
    fn ctor_call(&mut self, at: Span, c: Ctor, args: &[&syn::Expr]) -> Result<(Kind, Ty)> {
        let (ty, tys) = self.instance(c);
        if args.len() != tys.len() {
            return unsupported(at, "this variant");
        }
        let mut fields = Vec::new();
        for (i, (a, t)) in args.iter().zip(&tys).enumerate() {
            let (v, ta) = self.expr(a)?;
            self.unify(a.span(), &ta, t)?;
            fields.push((i, v));
        }
        Ok((Kind::Ctor(c, fields), ty))
    }

    /// `C { a: e1, b: e2 }`: the variant `c`, with the fields `a` and `b`.
    fn ctor_struct(&mut self, s: &syn::ExprStruct, c: Ctor) -> Result<(Kind, Ty)> {
        if let Some(rest) = &s.rest {
            return unsupported(rest.span(), "`..` in a variant");
        }
        let (ty, tys) = self.instance(c);
        let enums = self.enums;
        let names = &enums[c.enum_].variants[c.variant].fields;
        let mut fields = Vec::new();
        for f in &s.fields {
            let i = member(f.span(), names, &f.member)?;
            let (v, t) = self.expr(&f.expr)?;
            self.unify(f.expr.span(), &t, &tys[i])?;
            fields.push((i, v));
        }
        Ok((Kind::Ctor(c, fields), ty))
    }

    /// The pattern `p`, on a value of type `t`. Its names are added to the scope.
    fn pattern_on(&mut self, p: &Pat, t: &Ty) -> Result<Pattern> {
        let at = p.span();
        match p {
            Pat::Paren(q) => self.pattern_on(&q.pat, t),
            Pat::Wild(_) => Ok(Pattern::Any),
            // a name of a variant without fields, such as `None`, is that variant
            Pat::Ident(i) if i.by_ref.is_none() && i.subpat.is_none() => {
                match self.variant(&syn::Path::from(i.ident.clone())) {
                    Some(c) if i.mutability.is_none() => self.ctor_pattern(at, c, t, Vec::new()),
                    _ => {
                        let local = Local { name: i.ident.to_string(), mutable: i.mutability.is_some(), ty: t.clone() };
                        Ok(Pattern::Bind(self.define(local)))
                    }
                }
            }
            Pat::Path(q) if q.qself.is_none() => match self.variant(&q.path) {
                Some(c) => self.ctor_pattern(at, c, t, Vec::new()),
                None => unsupported(at, "this pattern"),
            },
            Pat::TupleStruct(q) if q.qself.is_none() => {
                let Some(c) = self.variant(&q.path) else { return unsupported(at, "this pattern") };
                let n = self.enums[c.enum_].variants[c.variant].fields.len();
                // `..` matches the fields that the other patterns don't give
                let elems: Vec<&Pat> = q.elems.iter().collect();
                let fields: Vec<Option<&Pat>> = match elems.iter().position(|e| matches!(e, Pat::Rest(_))) {
                    Some(r) if elems.len() - 1 <= n => (elems[..r].iter().map(|e| Some(*e)))
                        .chain(std::iter::repeat_n(None, n + 1 - elems.len()))
                        .chain(elems[r + 1..].iter().map(|e| Some(*e)))
                        .collect(),
                    None if elems.len() == n => elems.into_iter().map(Some).collect(),
                    _ => return unsupported(at, "this pattern"),
                };
                self.ctor_pattern(at, c, t, fields)
            }
            Pat::Struct(q) if q.qself.is_none() => {
                let Some(c) = self.variant(&q.path) else {
                    return unsupported(at, "this pattern (only on the variants of an enum, for now)");
                };
                let enums = self.enums;
                let names = &enums[c.enum_].variants[c.variant].fields;
                let mut fields = vec![None; names.len()];
                for f in &q.fields {
                    fields[member(f.span(), names, &f.member)?] = Some(&*f.pat);
                }
                self.ctor_pattern(at, c, t, fields)
            }
            Pat::Tuple(q) if q.elems.is_empty() => {
                self.unify(at, t, &Ty::Unit)?;
                Ok(Pattern::Any)
            }
            Pat::Tuple(q) => {
                let tys: Vec<Ty> = q.elems.iter().map(|_| self.types.fresh()).collect();
                self.unify(at, t, &Ty::Tuple(tys.clone()))?;
                let ps = q.elems.iter().zip(&tys).map(|(e, te)| self.pattern_on(e, te));
                Ok(Pattern::Tuple(ps.collect::<Result<_>>()?))
            }
            Pat::Lit(l) => {
                let (e, tl) = self.expr(&syn::Expr::Lit(l.clone()))?;
                self.unify(at, &tl, t)?;
                Ok(Pattern::Lit(e))
            }
            Pat::Slice(_) => unsupported(at, "patterns on arrays (for now)"),
            Pat::Or(o) => {
                let scope = self.scope.len();
                let alts = o.cases.iter().map(|q| self.pattern_on(q, t)).collect::<Result<Vec<_>>>()?;
                if self.scope.len() > scope {
                    return unsupported(at, "names in a pattern with `|` (for now)");
                }
                Ok(Pattern::Or(alts))
            }
            _ => unsupported(at, "this pattern (for now)"),
        }
    }

    /// The pattern of the variant `c`, on a value of type `t`, with the patterns `fields` of
    /// its fields, in order. A field without pattern matches any value.
    fn ctor_pattern(&mut self, at: Span, c: Ctor, t: &Ty, fields: Vec<Option<&Pat>>) -> Result<Pattern> {
        let (ty, tys) = self.instance(c);
        self.unify(at, &ty, t)?;
        if fields.len() != tys.len() {
            return unsupported(at, "this pattern");
        }
        let ps = fields.into_iter().zip(&tys).map(|(p, tf)| match p {
            Some(p) => self.pattern_on(p, tf),
            None => Ok(Pattern::Any),
        });
        Ok(Pattern::Ctor(c, ps.collect::<Result<_>>()?))
    }

    /// The arm `p if guard => body`, on a value of type `t`, and the type of `body`. The
    /// names of `p` are in scope in `guard` and in `body`.
    fn arm<B>(&mut self, p: &Pat, t: &Ty, guard: Option<&syn::Expr>, body: B) -> Result<(Arm, Ty)>
    where
        B: FnOnce(&mut Self) -> Result<(Expr, Ty)>,
    {
        let scope = self.scope.len();
        let pat = self.pattern_on(p, t)?;
        let guard = match guard {
            Some(g) => {
                let (c, tc) = self.expr(g)?;
                self.unify(g.span(), &tc, &Ty::Bool)?;
                Some(c)
            }
            None => None,
        };
        let (body, ty) = body(self)?;
        self.scope.truncate(scope);
        Ok((Arm { pat, guard, body }, ty))
    }

    /// `match s { p1 if g1 => e1, ... }`
    fn match_(&mut self, mt: &syn::ExprMatch) -> Result<(Kind, Ty)> {
        let (s, ts) = self.expr(&mt.expr)?;
        let ty = self.types.fresh();
        let mut arms = Vec::new();
        for arm in &mt.arms {
            // syn gives the guard with the pattern
            let (p, guard) = match &arm.pat {
                Pat::Guard(g) => (&*g.pat, Some(&*g.guard)),
                p => (p, None),
            };
            let (a, t) = self.arm(p, &ts, guard, |l| l.expr(&arm.body))?;
            self.unify(arm.body.span(), &t, &ty)?;
            arms.push(a);
        }
        Ok((Kind::Match(Box::new(s), arms), ty))
    }

    /// `e?`, on an `Option` or a `Result`: the value in `Some` or `Ok`. For `None` or `Err`,
    /// the function returns it. The function must return the same error type: the
    /// conversion with `From` isn't supported.
    fn try_(&mut self, at: Span, e: &syn::Expr) -> Result<(Kind, Ty)> {
        let (v, t) = self.expr(e)?;
        let (id, args) = match self.types.resolve(&t) {
            Ty::Enum(id, args) if id == OPTION || id == RESULT => (id, args),
            _ => return unsupported(at, "`?` on this (only on an `Option` or a `Result`)"),
        };
        // the result of the function: `Option<_>`, or `Result<_, E>` for the error type `E`
        let mut result = args.clone();
        result[0] = self.types.fresh();
        if self.types.unify(&self.result, &Ty::Enum(id, result)).is_err() {
            return unsupported(at, "`?` here (only where the function returns an `Option`, or a `Result` with the same error type)");
        }
        let scope = self.scope.len();
        let x = self.define(Local { name: "%x".to_string(), mutable: false, ty: args[0].clone() });
        let y = (id == RESULT).then(|| self.define(Local { name: "%e".to_string(), mutable: false, ty: args[1].clone() }));
        self.scope.truncate(scope);
        let local = |l| Expr::new(at, Kind::Local(l));
        let (some, none) = (Ctor { enum_: id, variant: 0 }, Ctor { enum_: id, variant: 1 });
        let (pats, fields) = match y {
            Some(y) => (vec![Pattern::Bind(y)], vec![(0, local(y))]),
            None => (Vec::new(), Vec::new()),
        };
        let back = Expr::new(at, Kind::Return(Some(Box::new(Expr::new(at, Kind::Ctor(none, fields))))));
        let arms = vec![
            Arm { pat: Pattern::Ctor(some, vec![Pattern::Bind(x)]), guard: None, body: local(x) },
            Arm { pat: Pattern::Ctor(none, pats), guard: None, body: back },
        ];
        Ok((Kind::Match(Box::new(v), arms), args[0].clone()))
    }

    /// `r.unwrap()`, `r.expect("...")`, `r.unwrap_or(d)`, `r.is_some()`, `r.is_none()`,
    /// `r.is_ok()` or `r.is_err()`, as a `match`, where `r` is the receiver, of type `t`: an
    /// `Option` or a `Result`.
    fn option_method(&mut self, m: &syn::ExprMethodCall, r: Expr, t: Ty) -> Result<(Kind, Ty)> {
        let at = m.span();
        let name = m.method.to_string();
        let is_str = |e: &syn::Expr| matches!(e, syn::Expr::Lit(syn::ExprLit { lit: Lit::Str(_), .. }));
        match (name.as_str(), m.args.len()) {
            ("unwrap" | "is_some" | "is_none" | "is_ok" | "is_err", 0) | ("unwrap_or", 1) => {}
            ("expect", 1) if is_str(&m.args[0]) => {}
            _ => return unsupported(at, "this method (for now)"),
        }
        let Ty::Enum(id, args) = self.types.resolve(&t) else { unreachable!("`method_call` checks the type") };
        let some = Ctor { enum_: id, variant: 0 };
        let arm = |pat, body| Arm { pat, guard: None, body };
        let local = |l| Expr::new(at, Kind::Local(l));
        let test = |yes| vec![arm(Pattern::Ctor(some, vec![Pattern::Any]), boolean(at, yes)), arm(Pattern::Any, boolean(at, !yes))];
        let scope = self.scope.len();
        let x = self.define(Local { name: "%x".to_string(), mutable: false, ty: args[0].clone() });
        let value = arm(Pattern::Ctor(some, vec![Pattern::Bind(x)]), local(x));
        let found = match name.as_str() {
            "is_some" if id == OPTION => (Kind::Match(Box::new(r), test(true)), Ty::Bool),
            "is_ok" if id == RESULT => (Kind::Match(Box::new(r), test(true)), Ty::Bool),
            "is_none" if id == OPTION => (Kind::Match(Box::new(r), test(false)), Ty::Bool),
            "is_err" if id == RESULT => (Kind::Match(Box::new(r), test(false)), Ty::Bool),
            // the panic of `unwrap` is a failure
            "unwrap" | "expect" => {
                let panic = Expr::new(at, Kind::Assert(Box::new(boolean(at, false))));
                (Kind::Match(Box::new(r), vec![value, arm(Pattern::Any, panic)]), args[0].clone())
            }
            // Rust computes the default `d` before the test
            "unwrap_or" => {
                let d = &m.args[0];
                let (v, td) = self.expr(d)?;
                self.unify(d.span(), &td, &args[0])?;
                let xr = self.define(Local { name: "%self".to_string(), mutable: false, ty: t.clone() });
                let xd = self.define(Local { name: "%d".to_string(), mutable: false, ty: args[0].clone() });
                let test = Expr::new(at, Kind::Match(Box::new(local(xr)), vec![value, arm(Pattern::Any, local(xd))]));
                let stmts = vec![
                    Stmt::Let { span: m.receiver.span(), local: xr, value: r },
                    Stmt::Let { span: d.span(), local: xd, value: v },
                ];
                (Kind::Block(Block::new(at, stmts, Some(Box::new(test)))), args[0].clone())
            }
            _ => return unsupported(at, "this method (for now)"),
        };
        self.scope.truncate(scope);
        Ok(found)
    }

    /// `place = v`, where `v` has the type `t`. `x.a.b = v` is
    /// `x = SetField(x, a, SetField(x.a, b, v))`, and `a[i] = v` changes the array `a` in
    /// place. `v` is computed first, as in Rust.
    fn assign(&mut self, place: &syn::Expr, v: Expr, t: Ty) -> Result<Kind> {
        let at = place.span();
        if let syn::Expr::Index(ix) = place {
            let (a, ta) = self.operand(&ix.expr)?;
            let te = self.elem_of(at, &ta)?;
            self.unify(at, &te, &t)?;
            // in a slice or a `Vec`, `v` comes first too
            let (before, v) = self.first(at, &ta, v, t);
            let (k, _) = self.element(at, a, &ta, &ix.index, before, |a, j| Kind::SetIndex(a, j, Box::new(v)))?;
            return Ok(k);
        }
        let syn::Expr::Field(f) = place else {
            let x = self.assigned(place)?;
            let tx = self.locals[x].ty.clone();
            self.unify(at, &tx, &t)?;
            return Ok(Kind::Assign(x, Box::new(v)));
        };
        if has_index(&f.base) {
            return unsupported(at, "an assignment to a field of an element of an array (for now)");
        }
        let (b, tb) = self.operand(&f.base)?;
        let (i, tf) = self.field(at, &tb, &f.member)?;
        self.unify(at, &tf, &t)?;
        self.assign(&f.base, Expr::new(at, Kind::SetField(Box::new(b), i, Box::new(v))), tb)
    }

    /// `e` and its type.
    fn expr(&mut self, e: &syn::Expr) -> Result<(Expr, Ty)> {
        let at = e.span();
        // the value of a place is a copy (`copy`)
        if matches!(e, syn::Expr::Path(_) | syn::Expr::Field(_) | syn::Expr::Index(_)) {
            if let Some((p, t)) = self.place(e)? {
                return Ok((self.copy(p, t.clone()), t));
            }
        }
        let (kind, ty) = match e {
            syn::Expr::Paren(p) => return self.expr(&p.expr),
            syn::Expr::Group(g) => return self.expr(&g.expr),
            syn::Expr::Lit(l) => match &l.lit {
                Lit::Int(i) => {
                    let ty = match i.suffix() {
                        "" => self.types.fresh_int(),
                        s => match IntTy::named(s) {
                            Some(t) => Ty::Int(t),
                            None => return unsupported(at, "this literal"),
                        },
                    };
                    (Kind::Int(i.base10_digits().to_string()), ty)
                }
                Lit::Bool(b) => (Kind::Bool(b.value), Ty::Bool),
                // a `char` is its code
                Lit::Char(c) => (Kind::Int(u32::from(c.value()).to_string()), Ty::Char),
                Lit::Byte(b) => (Kind::Int(b.value().to_string()), Ty::Int(IntTy { bits: 8, signed: false })),
                _ => return unsupported(at, "this literal (only integers, booleans, `char`s and bytes)"),
            },
            syn::Expr::Tuple(t) if t.elems.is_empty() => (Kind::Unit, Ty::Unit),
            syn::Expr::Tuple(t) => {
                let mut fields = Vec::new();
                let mut tys = Vec::new();
                for (i, e) in t.elems.iter().enumerate() {
                    let (v, ty) = self.expr(e)?;
                    fields.push((i, v));
                    tys.push(ty);
                }
                (Kind::Struct(fields), Ty::Tuple(tys))
            }
            // `&e` is the value of `e`, without a copy: what a `&T` points to doesn't change
            // while the reference is used. `*e` is a copy of it.
            syn::Expr::Reference(r) if r.mutability.is_none() => return self.operand(&r.expr),
            // `&mut a` on an array or a slice shares it. On a `Vec`, it is the slice of its
            // elements: a push through it would be lost.
            syn::Expr::Reference(r) => {
                let (v, t) = self.operand(&r.expr)?;
                return match self.types.resolve(&t) {
                    Ty::Array(..) | Ty::Slice(_) => Ok((v, t)),
                    Ty::Vec(u) => {
                        let slice = Ty::Slice(u);
                        Ok((self.coerce(at, v, &t, &slice)?, slice))
                    }
                    _ => unsupported(at, "`&mut` (only on an array, a slice or a `Vec`, for now)"),
                };
            }
            syn::Expr::Unary(u) if matches!(u.op, UnOp::Deref(_)) => {
                let (v, t) = self.expr(&u.expr)?;
                return Ok((self.copy(v, t.clone()), t));
            }
            syn::Expr::Path(p) => match p.qself.is_none().then(|| self.variant(&p.path)).flatten() {
                Some(c) if self.enums[c.enum_].variants[c.variant].fields.is_empty() => self.ctor_call(at, c, &[])?,
                Some(_) => return unsupported(at, "a variant used as a function (for now)"),
                None if self.function(p).is_some() => return unsupported(at, "a function used as a value (for now)"),
                None => return unsupported(at, "this name"),
            },
            syn::Expr::Array(a) => {
                let t = self.types.fresh();
                let mut es = Vec::new();
                for e in &a.elems {
                    let (v, te) = self.expr(e)?;
                    self.unify(e.span(), &te, &t)?;
                    es.push(v);
                }
                (Kind::Array(es), Ty::Array(Box::new(t), a.elems.len() as u64))
            }
            syn::Expr::Repeat(r) => {
                let n = length(&r.len)?;
                let (v, t) = self.expr(&r.expr)?;
                let len = Expr::new(r.len.span(), Kind::Int(n.to_string()));
                (Kind::Repeat(Box::new(v), Box::new(len), t.clone()), Ty::Array(Box::new(t), n))
            }
            // `a[i]` on a value `a` that isn't a place
            syn::Expr::Index(ix) => {
                let (a, ta) = self.expr(&ix.expr)?;
                self.element(at, a, &ta, &ix.index, Vec::new(), |a, j| Kind::Index(a, j))?
            }
            syn::Expr::Unary(u) => {
                let (a, t) = self.expr(&u.expr)?;
                match u.op {
                    UnOp::Neg(_) => {
                        self.integer(at, &t)?;
                        let zero = Expr::new(at, Kind::Int("0".to_string()));
                        (Kind::Arith(Arith::Sub, Box::new(zero), Box::new(a), t.clone()), t)
                    }
                    UnOp::Not(_) => {
                        if self.types.unify(&t, &Ty::Bool).is_err() {
                            self.integer(at, &t)?;
                            (Kind::BitNot(Box::new(a), t.clone()), t)
                        } else {
                            (if_else(a, boolean(at, false), boolean(at, true)), Ty::Bool)
                        }
                    }
                    _ => return unsupported(at, "this operator (for now)"),
                }
            }
            syn::Expr::Binary(b) => self.binary(b)?,
            syn::Expr::Assign(a) => {
                let (v, t) = self.expr(&a.right)?;
                (self.assign(&a.left, v, t)?, Ty::Unit)
            }
            syn::Expr::Struct(s) => self.struct_value(s)?,
            syn::Expr::Field(f) => {
                let (base, t) = self.expr(&f.base)?;
                let (i, ty) = self.field(at, &t, &f.member)?;
                (Kind::Field(Box::new(base), i), ty)
            }
            syn::Expr::Call(c) if is_std(&c.func, ["std", "process", "exit"]) => {
                let Some(a) = c.args.first() else { return unsupported(at, "this call") };
                let (v, t) = self.expr(a)?;
                self.unify(a.span(), &t, &Ty::Int(IntTy::I32))?;
                (Kind::Exit(Box::new(v)), self.types.fresh())
            }
            // `std::cmp::min(a, b)` is `a.min(b)`
            syn::Expr::Call(c)
                if c.args.len() == 2
                    && (is_std(&c.func, ["std", "cmp", "min"]) || is_std(&c.func, ["std", "cmp", "max"])) =>
            {
                let syn::Expr::Path(p) = &*c.func else { unreachable!("`is_std` checks a path") };
                let args: Vec<&syn::Expr> = c.args.iter().collect();
                let (r, tr) = self.expr(args[0])?;
                self.method(at, &p.path.segments[2].ident, (args[0].span(), r, tr), &args[1..])?
            }
            syn::Expr::Call(c) => self.call(c)?,
            syn::Expr::MethodCall(m) => self.method_call(m)?,
            syn::Expr::If(i) if matches!(&*i.cond, syn::Expr::Let(_)) => {
                let syn::Expr::Let(l) = &*i.cond else { unreachable!("matched above") };
                self.if_let(i, l)?
            }
            syn::Expr::Match(mt) => match checked_call(&mt.expr) {
                Some((call, op)) => self.checked_match(mt, call, op)?,
                None => self.match_(mt)?,
            },
            syn::Expr::If(i) => {
                let (c, tc) = self.expr(&i.cond)?;
                self.unify(i.cond.span(), &tc, &Ty::Bool)?;
                let (then, t) = self.block(&i.then_branch)?;
                let otherwise = match &i.else_branch {
                    Some((_, e2)) => {
                        let (v, te) = self.expr(e2)?;
                        self.unify(at, &t, &te)?;
                        Some(Box::new(v))
                    }
                    None => {
                        self.unify(at, &t, &Ty::Unit)?;
                        None
                    }
                };
                (Kind::If(Box::new(c), then, otherwise), t)
            }
            syn::Expr::Block(b) if b.label.is_none() => {
                let (b, t) = self.block(&b.block)?;
                (Kind::Block(b), t)
            }
            syn::Expr::Return(r) => {
                let (v, t) = match &r.expr {
                    Some(v) => {
                        let (v, t) = self.expr(v)?;
                        (Some(Box::new(v)), t)
                    }
                    None => (None, Ty::Unit),
                };
                let result = self.result.clone();
                self.unify(at, &t, &result)?;
                let v = match self.write_back {
                    Some(x) => Some(Box::new(self.with_self(at, v.map(|v| *v), x))),
                    None => v,
                };
                (Kind::Return(v), self.types.fresh())
            }
            syn::Expr::While(w) if w.label.is_none() => {
                let (c, tc) = self.expr(&w.cond)?;
                self.unify(w.cond.span(), &tc, &Ty::Bool)?;
                (Kind::While(Some(Box::new(c)), self.loop_body(&w.body)?), Ty::Unit)
            }
            // a `loop` ends only with `break` (its value is `()`), `return` or a panic
            syn::Expr::Loop(l) if l.label.is_none() => (Kind::While(None, self.loop_body(&l.body)?), self.types.fresh()),
            syn::Expr::ForLoop(f) if f.label.is_none() => self.for_loop(f)?,
            syn::Expr::Break(b) if b.label.is_none() && b.expr.is_none() => (Kind::Break, self.types.fresh()),
            syn::Expr::Continue(c) if c.label.is_none() => (Kind::Continue, self.types.fresh()),
            syn::Expr::While(_) | syn::Expr::Loop(_) | syn::Expr::ForLoop(_) | syn::Expr::Continue(_) => {
                return unsupported(at, "labels on loops (for now)");
            }
            syn::Expr::Break(_) => return unsupported(at, "`break` with a label or a value (for now)"),
            syn::Expr::Try(q) => self.try_(at, &q.expr)?,
            syn::Expr::Cast(c) => self.cast(c)?,
            syn::Expr::Macro(m) => self.macro_call(&m.mac)?,
            _ => return unsupported(at, "this expression (for now)"),
        };
        Ok((Expr::new(at, kind), ty))
    }

    /// `e as t`, where `t` is an integer type or `char`.
    fn cast(&mut self, c: &syn::ExprCast) -> Result<(Kind, Ty)> {
        let (e, from) = self.expr(&c.expr)?;
        match type_of(self.krate, self.module, self.this, &c.ty)? {
            Ty::Int(to) => Ok((Kind::Cast(Box::new(e), from, to), Ty::Int(to))),
            // rustc only casts a `u8` to a `char`. The code stays the same.
            Ty::Char => {
                self.unify(c.span(), &from, &Ty::Int(IntTy { bits: 8, signed: false }))?;
                Ok((e.kind, Ty::Char))
            }
            _ => unsupported(c.ty.span(), "casts to a type that isn't an integer type or `char` (for now)"),
        }
    }

    /// `a.checked_op(b)`, where `m` is the call: `some` if `a op b` fits in the type of `a`,
    /// else `none`. `some` gets the value of `a op b`. `none` gives statements to run before
    /// the test, its expression and its type.
    fn checked<S, N>(&mut self, at: Span, m: &syn::ExprMethodCall, op: Arith, some: S, none: N) -> Result<(Kind, Ty)>
    where
        S: FnOnce(&mut Self, Expr, Ty) -> Result<(Expr, Ty)>,
        N: FnOnce(&mut Self, Ty) -> Result<(Vec<Stmt>, Expr, Ty)>,
    {
        let (a, t) = self.expr(&m.receiver)?;
        self.integer(m.receiver.span(), &t)?;
        let (b, tb) = self.expr(&m.args[0])?;
        self.unify(m.args[0].span(), &tb, &t)?;
        let scope = self.scope.len();
        let xa = self.define(Local { name: "%a".to_string(), mutable: false, ty: t.clone() });
        let xb = self.define(Local { name: "%b".to_string(), mutable: false, ty: t.clone() });
        let mut stmts = vec![
            Stmt::Let { span: m.receiver.span(), local: xa, value: a },
            Stmt::Let { span: m.args[0].span(), local: xb, value: b },
        ];
        let local = |x| Expr::new(at, Kind::Local(x));
        let exact = |op| Expr::new(at, Kind::Exact(op, Box::new(local(xa)), Box::new(local(xb))));
        let fits = |e| Expr::new(at, Kind::Fits(Box::new(e), t.clone()));
        let (cond, value) = match op {
            // `None` for `b == 0`, and when `a / b` doesn't fit: for `MIN / -1`, also with `%`
            Arith::Div | Arith::Rem => {
                let zero = Expr::new(at, Kind::Int("0".to_string()));
                let nonzero = Expr::new(at, Kind::Cmp(Cmp::Ne, Box::new(local(xb)), Box::new(zero)));
                (Expr::new(at, if_else(nonzero, fits(exact(Arith::Div)), boolean(at, false))), exact(op))
            }
            // `a op b`, computed once, before the test
            _ => {
                let xc = self.define(Local { name: "%c".to_string(), mutable: false, ty: t.clone() });
                stmts.push(Stmt::Let { span: at, local: xc, value: exact(op) });
                (fits(local(xc)), local(xc))
            }
        };
        let (yes, ty) = some(self, value, t.clone())?;
        let (before, no, tn) = none(self, t)?;
        self.unify(at, &ty, &tn)?;
        self.scope.truncate(scope);
        stmts.extend(before);
        let test = Expr::new(at, if_else(cond, yes, no));
        Ok((Kind::Block(Block::new(at, stmts, Some(Box::new(test)))), ty))
    }

    /// `body`, with `p` (a name or `_`) defined as `v` of type `t`.
    fn bind<B>(&mut self, p: &Pat, v: Expr, t: Ty, body: B) -> Result<(Expr, Ty)>
    where
        B: FnOnce(&mut Self) -> Result<(Expr, Ty)>,
    {
        let at = p.span();
        let scope = self.scope.len();
        let (name, mutable) = pattern(p)?;
        let x = self.define(Local { name, mutable, ty: t });
        let (e, te) = body(self)?;
        self.scope.truncate(scope);
        let block = Block::new(e.span, vec![Stmt::Let { span: at, local: x, value: v }], Some(Box::new(e)));
        Ok((Expr::new(at, Kind::Block(block)), te))
    }

    /// `a.checked_op(b).f(args)`, where `call` is `a.checked_op(b)`, for `f` = `unwrap`,
    /// `expect`, `unwrap_or`, `is_some` or `is_none`.
    fn checked_use(&mut self, m: &syn::ExprMethodCall, call: &syn::ExprMethodCall, op: Arith) -> Result<(Kind, Ty)> {
        let at = m.span();
        let is_str = |e: &syn::Expr| matches!(e, syn::Expr::Lit(syn::ExprLit { lit: Lit::Str(_), .. }));
        let nothing = |_: &mut Self, _| Ok((Vec::new(), boolean(at, false), Ty::Bool));
        match (m.method.to_string().as_str(), m.args.len()) {
            // the panic of `unwrap` is the failure of the overflow check
            ("unwrap", 0) | ("expect", 1) if m.args.iter().all(is_str) => {
                let (a, t) = self.expr(&call.receiver)?;
                self.integer(call.receiver.span(), &t)?;
                let (b, tb) = self.expr(&call.args[0])?;
                self.unify(call.args[0].span(), &tb, &t)?;
                Ok((Kind::Arith(op, Box::new(a), Box::new(b), t.clone()), t))
            }
            // Rust computes the default `d` before the test
            ("unwrap_or", 1) => self.checked(at, call, op, |_, v, t| Ok((v, t)), |s, t| {
                let d = &m.args[0];
                let (v, td) = s.expr(d)?;
                s.unify(d.span(), &td, &t)?;
                let x = s.define(Local { name: "%d".to_string(), mutable: false, ty: t.clone() });
                Ok((vec![Stmt::Let { span: d.span(), local: x, value: v }], Expr::new(at, Kind::Local(x)), t))
            }),
            ("is_some", 0) => self.checked(at, call, op, |_, _, _| Ok((boolean(at, true), Ty::Bool)), nothing),
            ("is_none", 0) => self.checked(
                at,
                call,
                op,
                |_, _, _| Ok((boolean(at, false), Ty::Bool)),
                |_, _| Ok((Vec::new(), boolean(at, true), Ty::Bool)),
            ),
            _ => unsupported(at, CHECKED_USES),
        }
    }

    /// `match a.checked_op(b) { Some(x) => e1, None => e2 }`, where `call` is
    /// `a.checked_op(b)`. The patterns are `Some(x)`, `None` or `_`.
    fn checked_match(&mut self, mt: &syn::ExprMatch, call: &syn::ExprMethodCall, op: Arith) -> Result<(Kind, Ty)> {
        // the first arm that matches `Some(_)`, and the first one that matches `None`
        let mut some = None;
        let mut none = None;
        for arm in &mt.arms {
            let (s, n) = match option_pattern(&arm.pat)? {
                OptionPat::Some(p) => (Some(p), false),
                OptionPat::None => (None, true),
                OptionPat::Any => (Some(&arm.pat), true),
            };
            if some.is_none() {
                some = s.map(|p| (p, &*arm.body));
            }
            if none.is_none() && n {
                none = Some(&*arm.body);
            }
        }
        // rustc checks that the arms match every value
        let (Some((p, e1)), Some(e2)) = (some, none) else {
            return unsupported(mt.span(), "this `match`");
        };
        self.checked(mt.span(), call, op, |s, v, t| s.bind(p, v, t, |s| s.expr(e1)), |s, _| {
            let (e, t) = s.expr(e2)?;
            Ok((Vec::new(), e, t))
        })
    }

    /// `if let p = e { ... } else { ... }`: a `match` with the arms `p` and `_`.
    fn if_let(&mut self, i: &syn::ExprIf, l: &syn::ExprLet) -> Result<(Kind, Ty)> {
        let at = i.span();
        let then = |s: &mut Self| {
            let (b, t) = s.block(&i.then_branch)?;
            Ok((Expr::new(i.then_branch.span(), Kind::Block(b)), t))
        };
        let otherwise = |s: &mut Self| -> Result<(Expr, Ty)> {
            match &i.else_branch {
                Some((_, e)) => s.expr(e),
                None => Ok((Expr::new(at, Kind::Unit), Ty::Unit)),
            }
        };
        let Some((call, op)) = checked_call(&l.expr) else {
            let (s, ts) = self.expr(&l.expr)?;
            let (yes, t) = self.arm(&l.pat, &ts, None, then)?;
            let (no, te) = otherwise(self)?;
            self.unify(at, &t, &te)?;
            let arms = vec![yes, Arm { pat: Pattern::Any, guard: None, body: no }];
            return Ok((Kind::Match(Box::new(s), arms), t));
        };
        let no_stmts = |r: Result<(Expr, Ty)>| r.map(|(e, t)| (Vec::new(), e, t));
        match option_pattern(&l.pat)? {
            OptionPat::Some(p) => {
                self.checked(at, call, op, |s, v, t| s.bind(p, v, t, then), |s, _| no_stmts(otherwise(s)))
            }
            OptionPat::None => self.checked(at, call, op, |s, _, _| otherwise(s), |s, _| no_stmts(then(s))),
            OptionPat::Any => unsupported(l.pat.span(), "`if let _` (for now)"),
        }
    }

    /// `r.f(args)`, for a method `f` of the integer types or of `char`.
    fn method_call(&mut self, m: &syn::ExprMethodCall) -> Result<(Kind, Ty)> {
        if m.turbofish.is_some() {
            return unsupported(m.span(), "this method (for now)");
        }
        if let Some((call, op)) = checked_call(&m.receiver) {
            return self.checked_use(m, call, op);
        }
        if checked_op(m).is_some() {
            return unsupported(m.span(), CHECKED_USES);
        }
        let (r, tr) = self.operand(&m.receiver)?;
        match self.types.resolve(&tr) {
            Ty::Array(..) | Ty::Slice(_) | Ty::Vec(_) => self.array_method(m, r, tr),
            Ty::Struct(s) => self.user_method(m, Owner::Struct(s), r, tr),
            Ty::Enum(id, _) if id != OPTION && id != RESULT => self.user_method(m, Owner::Enum(id), r, tr),
            t => {
                let r = self.copy(r, tr.clone());
                if let Ty::Enum(..) = t {
                    return self.option_method(m, r, tr);
                }
                let args: Vec<&syn::Expr> = m.args.iter().collect();
                self.method(m.span(), &m.method, (m.receiver.span(), r, tr), &args)
            }
        }
    }

    /// A method on an array, a slice or a `Vec` `a` of type `t`, where `r` is `a` without a
    /// copy. `push`, `pop` and `clear` write the new `Vec` back to `a` (`write_back`).
    fn array_method(&mut self, m: &syn::ExprMethodCall, r: Expr, t: Ty) -> Result<(Kind, Ty)> {
        let at = m.span();
        let tt = self.types.resolve(&t);
        let elem = self.elem_of(at, &t)?;
        let usize = Ty::Int(USIZE);
        let int = |k: &str| Expr::new(at, Kind::Int(k.to_string()));
        let len = |r| match tt {
            Ty::Array(..) => Kind::Len(Box::new(r)),
            Ty::Slice(_) => Kind::Field(Box::new(r), 2),
            _ => Kind::Field(Box::new(r), 1),
        };
        let vec = matches!(tt, Ty::Vec(_));
        let args: Vec<&syn::Expr> = m.args.iter().collect();
        match (m.method.to_string().as_str(), args.as_slice()) {
            ("len", []) => Ok((len(r), usize)),
            ("is_empty", []) => Ok((Kind::Cmp(Cmp::Eq, Box::new(Expr::new(at, len(r))), Box::new(int("0"))), Ty::Bool)),
            ("clone", []) if !matches!(tt, Ty::Slice(_)) => Ok((Kind::Clone(Box::new(r), t.clone()), t)),
            ("swap", [i, j]) => self.swap(at, r, &t, i, j),
            ("push", [x]) if vec => {
                let (v, tx) = self.expr(x)?;
                self.unify(x.span(), &tx, &elem)?;
                let new = Expr::new(at, Kind::Push(Box::new(r), Box::new(v)));
                Ok((self.write_back(&m.receiver, new, t)?, Ty::Unit))
            }
            ("clear", []) if vec => {
                let new = Expr::new(at, Kind::Struct(vec![(0, Expr::new(at, Kind::Field(Box::new(r), 0))), (1, int("0"))]));
                Ok((self.write_back(&m.receiver, new, t)?, Ty::Unit))
            }
            // `if %v.1 == 0 { None } else { a = {%v.0, %n}; Some(%v.0[%n]) }`, where `%n` is
            // `%v.1 - 1`
            ("pop", []) if vec => {
                let scope = self.scope.len();
                let v = self.define(Local { name: "%v".to_string(), mutable: false, ty: t.clone() });
                let n = self.define(Local { name: "%n".to_string(), mutable: false, ty: usize.clone() });
                self.scope.truncate(scope);
                let local = |y| Expr::new(at, Kind::Local(y));
                let part = |j| Expr::new(at, Kind::Field(Box::new(local(v)), j));
                let empty = Expr::new(at, Kind::Cmp(Cmp::Eq, Box::new(part(1)), Box::new(int("0"))));
                let option = |variant, fields| Expr::new(at, Kind::Ctor(Ctor { enum_: OPTION, variant }, fields));
                let new = Expr::new(at, Kind::Struct(vec![(0, part(0)), (1, local(n))]));
                let back = self.write_back(&m.receiver, new, t.clone())?;
                let last = Expr::new(at, Kind::Index(Box::new(part(0)), Box::new(local(n))));
                let stmts = vec![
                    Stmt::Let { span: at, local: n, value: Expr::new(at, Kind::Exact(Arith::Sub, Box::new(part(1)), Box::new(int("1")))) },
                    Stmt::Expr(Expr::new(at, back)),
                ];
                let some = Expr::new(at, Kind::Block(Block::new(at, stmts, Some(Box::new(option(0, vec![(0, last)]))))));
                let test = Expr::new(at, if_else(empty, option(1, Vec::new()), some));
                let stmts = vec![Stmt::Let { span: m.receiver.span(), local: v, value: r }];
                Ok((Kind::Block(Block::new(at, stmts, Some(Box::new(test)))), Ty::Enum(OPTION, vec![elem])))
            }
            ("iter", []) => unsupported(m.method.span(), "`iter` here (only in `for x in a.iter()`, for now)"),
            _ => unsupported(
                m.method.span(),
                "this method (only `len`, `is_empty`, `clone`, `swap`, `push`, `pop`, `clear`, and `iter` in a `for`, for now)",
            ),
        }
    }

    /// `a.swap(i, j)` on an array, a slice or a `Vec` `a` of type `t`, where `r` is `a`: Rust
    /// panics unless `i` and `j` are below the length, in this order.
    fn swap(&mut self, at: Span, r: Expr, t: &Ty, i: &syn::Expr, j: &syn::Expr) -> Result<(Kind, Ty)> {
        let elem = self.elem_of(at, t)?;
        let usize = Ty::Int(USIZE);
        let (vi, ti) = self.expr(i)?;
        self.unify(i.span(), &ti, &usize)?;
        let (vj, tj) = self.expr(j)?;
        self.unify(j.span(), &tj, &usize)?;
        let scope = self.scope.len();
        let s = self.define(Local { name: "%s".to_string(), mutable: false, ty: t.clone() });
        let x = self.define(Local { name: "%i".to_string(), mutable: false, ty: usize.clone() });
        let y = self.define(Local { name: "%j".to_string(), mutable: false, ty: usize.clone() });
        let (a, b) = (
            self.define(Local { name: "%a".to_string(), mutable: false, ty: elem.clone() }),
            self.define(Local { name: "%b".to_string(), mutable: false, ty: elem }),
        );
        self.scope.truncate(scope);
        let local = |l| Expr::new(at, Kind::Local(l));
        let base = || local(s);
        let below = |k| {
            let (_, _, len) = self.parts(at, &base, t);
            Stmt::Expr(Expr::new(at, Kind::Assert(Box::new(Expr::new(at, Kind::Cmp(Cmp::Lt, Box::new(local(k)), Box::new(len)))))))
        };
        let get = |k| {
            let (array, index) = self.cell(at, &base, t, local(k));
            Expr::new(at, Kind::Index(Box::new(array), Box::new(index)))
        };
        let set = |k, v| {
            let (array, index) = self.cell(at, &base, t, local(k));
            Stmt::Expr(Expr::new(at, Kind::SetIndex(Box::new(array), Box::new(index), Box::new(local(v)))))
        };
        let stmts = vec![
            Stmt::Let { span: at, local: s, value: r },
            Stmt::Let { span: i.span(), local: x, value: vi },
            Stmt::Let { span: j.span(), local: y, value: vj },
            below(x),
            below(y),
            Stmt::Let { span: at, local: a, value: get(x) },
            Stmt::Let { span: at, local: b, value: get(y) },
            set(x, b),
            set(y, a),
        ];
        Ok((Kind::Block(Block::new(at, stmts, None)), Ty::Unit))
    }

    /// `receiver = v`, for a method that changes its receiver, of type `t`: a `mut` local or
    /// a field of one.
    fn write_back(&mut self, receiver: &syn::Expr, v: Expr, t: Ty) -> Result<Kind> {
        if !matches!(receiver, syn::Expr::Path(_) | syn::Expr::Field(_)) {
            return unsupported(receiver.span(), "this receiver of a method that changes it (only a `mut` local or its fields, for now)");
        }
        self.assign(receiver, v, t)
    }

    /// `r.f(args)`, for a method `f` of the `impl` of `owner`, becomes `owner::f(r, args)`.
    /// `r` is the receiver, of type `tr`. It is passed according to the `self` of `f`:
    /// - `&self`: `r` itself.
    /// - `self`: a copy of `r` (`copy`).
    /// - `&mut self`: `r` itself. `f` gives its result and the new `self`, which is written
    ///   back to `r` (`write_back`).
    fn user_method(&mut self, m: &syn::ExprMethodCall, owner: Owner, r: Expr, tr: Ty) -> Result<(Kind, Ty)> {
        let at = m.span();
        let f = match self.krate.methods.get(&(owner, m.method.to_string())) {
            Some(&f) if self.signatures[f].receiver.is_some() => f,
            _ => return unsupported(m.method.span(), "this method"),
        };
        self.calls.insert(f);
        let signatures = self.signatures;
        let sig = &signatures[f];
        let r = if sig.receiver == Some(Receiver::Value) { self.copy(r, tr.clone()) } else { r };
        let mut args = vec![r];
        for (a, p) in m.args.iter().zip(&sig.params[1..]) {
            let (v, t) = self.expr(a)?;
            args.push(self.coerce(a.span(), v, &t, &p.ty)?);
        }
        if sig.receiver != Some(Receiver::Mut) {
            return Ok((Kind::Call(f, args), sig.result.clone()));
        }
        // `let %r = f(r, args); r = %r.1; %r.0`
        let scope = self.scope.len();
        let pair = Ty::Tuple(vec![sig.result.clone(), tr.clone()]);
        let x = self.define(Local { name: "%r".to_string(), mutable: false, ty: pair });
        self.scope.truncate(scope);
        let part = |i| Expr::new(at, Kind::Field(Box::new(Expr::new(at, Kind::Local(x))), i));
        let back = self.write_back(&m.receiver, part(1), tr)?;
        let stmts = vec![
            Stmt::Let { span: at, local: x, value: Expr::new(at, Kind::Call(f, args)) },
            Stmt::Expr(Expr::new(at, back)),
        ];
        Ok((Kind::Block(Block::new(at, stmts, Some(Box::new(part(0))))), sig.result.clone()))
    }

    /// `(v, self)`, where `self` is the local `x`: what a method with `&mut self` gives.
    /// Without `v`, `((), self)`.
    fn with_self(&self, at: Span, v: Option<Expr>, x: LocalId) -> Expr {
        let v = v.unwrap_or_else(|| Expr::new(at, Kind::Unit));
        Expr::new(at, Kind::Struct(vec![(0, v), (1, Expr::new(at, Kind::Local(x)))]))
    }

    /// `receiver.name(args)` at `at`, for a method `name` of the integer types or of `char`.
    /// `receiver` is the span, the code and the type of the receiver. The call is replaced
    /// by the code of the method, on a local `%self` set to the receiver, and a local
    /// `%other` set to the argument. `pow` with an exponent that isn't a literal is a loop
    /// (`Lower::pow`).
    fn method(&mut self, at: Span, name: &Ident, receiver: (Span, Expr, Ty), args: &[&syn::Expr]) -> Result<(Kind, Ty)> {
        let exponent = match (name.to_string().as_str(), args) {
            ("pow", [syn::Expr::Lit(syn::ExprLit { lit: Lit::Int(n), .. })]) => Some(n.base10_parse::<u32>().or_else(|_| unsupported(n.span(), "this exponent"))?),
            ("pow", [n]) => return self.pow(at, receiver, n),
            _ => None,
        };
        if args.len() > 1 {
            return unsupported(at, "this method (for now)");
        }
        let (rspan, r, tr) = receiver;
        let scope = self.scope.len();
        let me = self.define(Local { name: "%self".to_string(), mutable: false, ty: tr.clone() });
        let mut stmts = vec![Stmt::Let { span: rspan, local: me, value: r }];
        let other = match args.first() {
            Some(_) if exponent.is_some() => None,
            Some(a) => {
                let (v, t) = self.expr(a)?;
                self.unify(a.span(), &t, &tr)?;
                let x = self.define(Local { name: "%other".to_string(), mutable: false, ty: tr.clone() });
                stmts.push(Stmt::Let { span: a.span(), local: x, value: v });
                Some(x)
            }
            None => None,
        };
        self.scope.truncate(scope);
        let x = || Expr::new(at, Kind::Local(me));
        let int = |n: &str| Expr::new(at, Kind::Int(n.to_string()));
        let cmp = |op, a, b| Expr::new(at, Kind::Cmp(op, Box::new(a), Box::new(b)));
        let ite = |c, a, b| Expr::new(at, if_else(c, a, b));
        let and = |a, b| ite(a, b, boolean(at, false));
        let or = |a, b| ite(a, boolean(at, true), b);
        // `lo <= self && self <= hi`, for the ASCII methods
        let within = |lo: char, hi: char| {
            let (lo, hi) = (u32::from(lo).to_string(), u32::from(hi).to_string());
            and(cmp(Cmp::Le, int(&lo), x()), cmp(Cmp::Le, x(), int(&hi)))
        };
        let t = self.types.resolve(&tr);
        let ascii = matches!(t, Ty::Char | Ty::Int(IntTy { bits: 8, signed: false }));
        let (value, ty) = match (name.to_string().as_str(), t, other) {
            ("abs", Ty::Int(i), None) if i.signed => {
                let neg = Expr::new(at, Kind::Arith(Arith::Sub, Box::new(int("0")), Box::new(x()), tr.clone()));
                (ite(cmp(Cmp::Lt, x(), int("0")), neg, x()), tr)
            }
            ("signum", Ty::Int(i), None) if i.signed => {
                let rest = ite(cmp(Cmp::Eq, x(), int("0")), int("0"), int("1"));
                (ite(cmp(Cmp::Lt, x(), int("0")), int("-1"), rest), tr)
            }
            ("is_positive", Ty::Int(i), None) if i.signed => (cmp(Cmp::Gt, x(), int("0")), Ty::Bool),
            ("is_negative", Ty::Int(i), None) if i.signed => (cmp(Cmp::Lt, x(), int("0")), Ty::Bool),
            ("min", Ty::Int(_), Some(y)) => {
                let y = || Expr::new(at, Kind::Local(y));
                (ite(cmp(Cmp::Le, x(), y()), x(), y()), tr)
            }
            ("max", Ty::Int(_), Some(y)) => {
                let y = || Expr::new(at, Kind::Local(y));
                (ite(cmp(Cmp::Le, x(), y()), y(), x()), tr)
            }
            // `x * x * ... * x`, with the check of each product. A product of fewer factors is
            // smaller, so it overflows only if the result does.
            ("pow", Ty::Int(_), None) => {
                let n = exponent.expect("the exponent of `pow` is a literal");
                let mut p = if n == 0 { int("1") } else { x() };
                for _ in 1..n {
                    p = Expr::new(at, Kind::Arith(Arith::Mul, Box::new(p), Box::new(x()), tr.clone()));
                }
                (p, tr)
            }
            ("wrapping_add" | "wrapping_sub" | "wrapping_mul", Ty::Int(i), Some(y)) => {
                let op = match name.to_string().as_str() {
                    "wrapping_add" => Arith::Add,
                    "wrapping_sub" => Arith::Sub,
                    _ => Arith::Mul,
                };
                let y = Expr::new(at, Kind::Local(y));
                (Expr::new(at, Kind::Wrapping(op, Box::new(x()), Box::new(y), i)), tr)
            }
            ("is_ascii", _, None) if ascii => (cmp(Cmp::Le, x(), int("127")), Ty::Bool),
            ("is_ascii_digit", _, None) if ascii => (within('0', '9'), Ty::Bool),
            ("is_ascii_lowercase", _, None) if ascii => (within('a', 'z'), Ty::Bool),
            ("is_ascii_uppercase", _, None) if ascii => (within('A', 'Z'), Ty::Bool),
            ("is_ascii_alphabetic", _, None) if ascii => (or(within('a', 'z'), within('A', 'Z')), Ty::Bool),
            ("is_ascii_alphanumeric", _, None) if ascii => {
                (or(within('0', '9'), or(within('a', 'z'), within('A', 'Z'))), Ty::Bool)
            }
            // a lowercase letter is 32 after its uppercase letter
            ("to_ascii_uppercase", _, None) if ascii => {
                let up = Expr::new(at, Kind::Arith(Arith::Sub, Box::new(x()), Box::new(int("32")), Ty::Int(U32)));
                (ite(within('a', 'z'), up, x()), tr)
            }
            ("to_ascii_lowercase", _, None) if ascii => {
                let low = Expr::new(at, Kind::Arith(Arith::Add, Box::new(x()), Box::new(int("32")), Ty::Int(U32)));
                (ite(within('A', 'Z'), low, x()), tr)
            }
            _ => return unsupported(name.span(), "this method (for now)"),
        };
        Ok((Kind::Block(Block::new(at, stmts, Some(Box::new(value)))), ty))
    }

    /// `x.pow(n)` for an exponent `n` that isn't a literal: `%p = 1`, then `%p *= x`, `n`
    /// times. Each product is checked. A product of fewer factors is smaller, so it overflows
    /// only if the result does.
    fn pow(&mut self, at: Span, receiver: (Span, Expr, Ty), n: &syn::Expr) -> Result<(Kind, Ty)> {
        let (rspan, x, t) = receiver;
        self.integer(rspan, &t)?;
        let (e, tn) = self.expr(n)?;
        self.unify(n.span(), &tn, &Ty::Int(U32))?;
        let scope = self.scope.len();
        let xx = self.define(Local { name: "%x".to_string(), mutable: false, ty: t.clone() });
        let xn = self.define(Local { name: "%n".to_string(), mutable: true, ty: Ty::Int(U32) });
        let xp = self.define(Local { name: "%p".to_string(), mutable: true, ty: t.clone() });
        self.scope.truncate(scope);
        let local = |l| Expr::new(at, Kind::Local(l));
        let int = |v: &str| Expr::new(at, Kind::Int(v.to_string()));
        let more = Expr::new(at, Kind::Cmp(Cmp::Gt, Box::new(local(xn)), Box::new(int("0"))));
        let body = Block::new(
            at,
            vec![
                Stmt::Expr(Expr::new(at, Kind::Update(Arith::Mul, xp, Box::new(local(xx)), t.clone()))),
                Stmt::Expr(Expr::new(at, Kind::Update(Arith::Sub, xn, Box::new(int("1")), Ty::Int(U32)))),
            ],
            None,
        );
        let repeat = Kind::While(Some(Box::new(more)), Loop { invariants: Vec::new(), body });
        let stmts = vec![
            Stmt::Let { span: rspan, local: xx, value: x },
            Stmt::Let { span: n.span(), local: xn, value: e },
            Stmt::Let { span: at, local: xp, value: int("1") },
            Stmt::Expr(Expr::new(at, repeat)),
        ];
        Ok((Kind::Block(Block::new(at, stmts, Some(Box::new(local(xp))))), t))
    }

    /// `a << k` (`left`) or `a >> k`. `k` may have another integer type than `a`.
    fn shift(&mut self, at: Span, left: bool, a: &syn::Expr, amount: &syn::Expr) -> Result<(Kind, Ty)> {
        let (e, t) = self.expr(a)?;
        self.integer(at, &t)?;
        let (k, tk) = self.expr(amount)?;
        self.integer(amount.span(), &tk)?;
        Ok((Kind::Shift { left, e: Box::new(e), k: Box::new(k), t: t.clone() }, t))
    }

    fn binary(&mut self, b: &syn::ExprBinary) -> Result<(Kind, Ty)> {
        let at = b.span();
        match b.op {
            BinOp::Shl(_) | BinOp::Shr(_) => return self.shift(at, matches!(b.op, BinOp::Shl(_)), &b.left, &b.right),
            // `a <<= k` is `a = a << k`
            BinOp::ShlAssign(_) | BinOp::ShrAssign(_) if has_index(&b.left) => {
                return unsupported(at, "`<<=` and `>>=` on an element of an array (for now)");
            }
            BinOp::ShlAssign(_) | BinOp::ShrAssign(_) => {
                let (new, t) = self.shift(at, matches!(b.op, BinOp::ShlAssign(_)), &b.left, &b.right)?;
                return Ok((self.assign(&b.left, Expr::new(at, new), t)?, Ty::Unit));
            }
            _ => {}
        }
        if let Some(op) = update_op(&b.op) {
            // `a[i] += v` changes the array `a` in place
            if let syn::Expr::Index(ix) = &*b.left {
                let (v, tv) = self.expr(&b.right)?;
                let (a, ta) = self.operand(&ix.expr)?;
                let t = self.elem_of(at, &ta)?;
                self.unify(at, &t, &tv)?;
                self.integer(at, &t)?;
                let (before, v) = self.first(at, &ta, v, t.clone());
                let update = |a, j| Kind::UpdateIndex(op, a, j, Box::new(v), t);
                return Ok((self.element(at, a, &ta, &ix.index, before, update)?.0, Ty::Unit));
            }
            if let syn::Expr::Field(_) = &*b.left {
                // `x.a += v` is `x.a = x.a + v`
                let (v, tv) = self.expr(&b.right)?;
                if v.effects {
                    return unsupported(b.right.span(), "an assignment, a jump or a loop in the right side of `+=` on a field (for now)");
                }
                let (old, t) = self.expr(&b.left)?;
                self.unify(at, &t, &tv)?;
                self.integer(at, &t)?;
                let new = Expr::new(at, Kind::Arith(op, Box::new(old), Box::new(v), t.clone()));
                return Ok((self.assign(&b.left, new, t)?, Ty::Unit));
            }
            let x = self.assigned(&b.left)?;
            let t = self.locals[x].ty.clone();
            let (v, tv) = self.expr(&b.right)?;
            self.unify(at, &t, &tv)?;
            self.integer(at, &t)?;
            return Ok((Kind::Update(op, x, Box::new(v), t), Ty::Unit));
        }
        let Some(op) = binary_op(&b.op) else { return unsupported(at, "this operator (for now)") };
        let (l, tl) = self.expr(&b.left)?;
        let (r, tr) = self.expr(&b.right)?;
        Ok(match op {
            Op::Arith(op) => {
                self.unify(at, &tl, &tr)?;
                self.integer(at, &tl)?;
                (Kind::Arith(op, Box::new(l), Box::new(r), tl.clone()), tl)
            }
            Op::Cmp(op) => {
                self.unify(at, &tl, &tr)?;
                match self.types.resolve(&tl) {
                    Ty::Struct(_) | Ty::Tuple(_) => return unsupported(at, "comparisons of structs and tuples (for now)"),
                    Ty::Enum(..) => return unsupported(at, "comparisons of enums (for now)"),
                    Ty::Array(..) | Ty::Slice(_) | Ty::Vec(_) => {
                        return unsupported(at, "comparisons of arrays, slices and `Vec`s (for now)");
                    }
                    _ => {}
                }
                (Kind::Cmp(op, Box::new(l), Box::new(r)), Ty::Bool)
            }
            // `a && b` is `if a { b } else { false }`, and `a || b` is `if a { true } else { b }`
            Op::And => (if_else(l, r, boolean(at, false)), Ty::Bool),
            Op::Or => (if_else(l, boolean(at, true), r), Ty::Bool),
        })
    }

    /// `for x in a..b { ... }` or `for x in a..=b { ... }`.
    fn for_loop(&mut self, f: &syn::ExprForLoop) -> Result<(Kind, Ty)> {
        let syn::Expr::Range(r) = &*f.expr else { return self.for_each(f) };
        let (Some(a), Some(b)) = (&r.start, &r.end) else {
            return unsupported(r.span(), "a range without a start or an end");
        };
        let (start, ta) = self.expr(a)?;
        let (end, tb) = self.expr(b)?;
        self.unify(r.span(), &ta, &tb)?;
        self.integer(r.span(), &ta)?;
        let (name, mutable) = pattern(&f.pat)?;
        if mutable {
            return unsupported(f.pat.span(), "`for mut` (for now)");
        }
        let scope = self.scope.len();
        let var = self.define(Local { name, mutable, ty: ta });
        let body = self.loop_body(&f.body)?;
        self.scope.truncate(scope);
        let inclusive = matches!(r.limits, syn::RangeLimits::Closed(_));
        let kind = Kind::For { var, start: Box::new(start), end: Box::new(end), inclusive, body, each: None };
        Ok((kind, Ty::Unit))
    }

    /// `for y in a { ... }` on an array, a slice or a `Vec` `a`: `let %s = a; for %i in
    /// 0..len { ... }`, where each iteration starts with `y = %s[%i]`. An array is copied, as
    /// Rust copies it, but not with `a.iter()`, which borrows it.
    fn for_each(&mut self, f: &syn::ExprForLoop) -> Result<(Kind, Ty)> {
        let at = f.span();
        let (a, ta) = match &*f.expr {
            syn::Expr::MethodCall(m) if m.method == "iter" && m.args.is_empty() && m.turbofish.is_none() => {
                self.operand(&m.receiver)?
            }
            e => self.expr(e)?,
        };
        let elem = match self.types.resolve(&ta) {
            Ty::Array(elem, _) | Ty::Slice(elem) | Ty::Vec(elem) => elem,
            _ => return unsupported(f.expr.span(), "this `for` (only on a range `a..b` or `a..=b`, an array, a slice or a `Vec`, for now)"),
        };
        let (name, mutable) = pattern(&f.pat)?;
        if mutable {
            return unsupported(f.pat.span(), "`for mut` (for now)");
        }
        let scope = self.scope.len();
        let s = self.define(Local { name: "%s".to_string(), mutable: false, ty: ta.clone() });
        let i = self.define(Local { name: "%i".to_string(), mutable: false, ty: Ty::Int(USIZE) });
        let y = self.define(Local { name, mutable: false, ty: *elem });
        let body = self.loop_body(&f.body)?;
        self.scope.truncate(scope);
        let local = |l| Expr::new(at, Kind::Local(l));
        let (_, _, end) = self.parts(at, &|| local(s), &ta);
        let (array, j) = self.cell(at, &|| local(s), &ta, local(i));
        let each = Expr::new(at, Kind::Index(Box::new(array), Box::new(j)));
        let start = Box::new(Expr::new(at, Kind::Int("0".to_string())));
        let kind = Kind::For { var: i, start, end: Box::new(end), inclusive: false, body, each: Some((y, Box::new(each))) };
        let stmts = vec![Stmt::Let { span: f.expr.span(), local: s, value: a }];
        Ok((Kind::Block(Block::new(at, stmts, Some(Box::new(Expr::new(at, kind))))), Ty::Unit))
    }

    /// The body `b` of a loop, whose first statements may be `invariant!(e);`.
    fn loop_body(&mut self, b: &syn::Block) -> Result<Loop> {
        let mut invariants = Vec::new();
        let mut rest = b.stmts.as_slice();
        while let Some((syn::Stmt::Macro(m), more)) = rest.split_first() {
            if !matches!(self.krate.contract_item(self.module, &m.mac.path), Some(ContractItem::Invariant)) {
                break;
            }
            let e: syn::Expr = m
                .mac
                .parse_body()
                .or_else(|e| error(e.span(), format!("the invariant can't be read: {e}")))?;
            let names = |x: &Ident| self.local(x).map(|i| (Term::Local(i), self.types.resolve(&self.locals[i].ty)));
            let structs = Structs { krate: self.krate, fields: self.structs };
            invariants.push(term(&e, &names, &structs, "a local here")?);
            rest = more;
        }
        let (body, t) = self.stmts(b.span(), rest)?;
        self.unify(b.span(), &t, &Ty::Unit)?;
        Ok(Loop { invariants, body })
    }

    /// A call of `panic!`, `unreachable!`, `todo!`, `unimplemented!` or `assert!`.
    /// `invariant!` is only at the start of a loop (`loop_body`).
    fn macro_call(&mut self, m: &syn::Macro) -> Result<(Kind, Ty)> {
        let at = m.span();
        if matches!(self.krate.contract_item(self.module, &m.path), Some(ContractItem::Invariant)) {
            return unsupported(at, "`invariant!` here (only at the start of the body of a loop)");
        }
        let Some(mac) = StdMacro::of(&m.path) else {
            return unsupported(at, "this macro (only `panic!`, `unreachable!`, `todo!`, `unimplemented!`, `assert!` and `vec!`, for now)");
        };
        if let StdMacro::Vec = mac {
            return self.vec_macro(at, &m.tokens);
        }
        let args: Vec<syn::Expr> = match m.parse_body_with(Punctuated::<syn::Expr, Token![,]>::parse_terminated) {
            Ok(args) => args.into_iter().collect(),
            Err(_) => return unsupported(at, "these arguments of a macro"),
        };
        Ok(match mac {
            StdMacro::Panic => {
                message(at, &args)?;
                (Kind::Assert(Box::new(boolean(at, false))), self.types.fresh())
            }
            StdMacro::Assert => {
                let Some((c, rest)) = args.split_first() else { return unsupported(at, "`assert!()`") };
                message(at, rest)?;
                let (c, t) = self.expr(c)?;
                self.unify(at, &t, &Ty::Bool)?;
                (Kind::Assert(Box::new(c)), Ty::Unit)
            }
            StdMacro::Vec => unreachable!("`vec!` is read above"),
        })
    }

    /// The function of the crate that `p` names, if it names one.
    fn function(&self, p: &syn::ExprPath) -> Option<FnId> {
        if p.qself.is_some() {
            return None;
        }
        match self.krate.path(self.module, self.this, &p.path)? {
            Def::Fn(f) => Some(f),
            _ => None,
        }
    }

    /// A call of a function of the crate, or of a variant `C(args)`.
    fn call(&mut self, c: &syn::ExprCall) -> Result<(Kind, Ty)> {
        if let syn::Expr::Path(p) = &*c.func {
            if let Some(v) = p.qself.is_none().then(|| self.variant(&p.path)).flatten() {
                let args: Vec<&syn::Expr> = c.args.iter().collect();
                return self.ctor_call(c.span(), v, &args);
            }
        }
        let f = match &*c.func {
            syn::Expr::Path(p) if p.qself.is_none() => match self.krate.path(self.module, self.this, &p.path) {
                Some(Def::VecFn(f)) => return self.vec_fn(c, f),
                _ => self.function(p),
            },
            syn::Expr::Path(p) => self.function(p),
            _ => None,
        };
        let Some(f) = f else {
            return unsupported(c.func.span(), "this function (only the functions of the crate)");
        };
        if Some(f) == self.main {
            return unsupported(c.span(), "a call of `main`");
        }
        self.calls.insert(f);
        let signatures = self.signatures;
        let sig = &signatures[f];
        let mut args = Vec::new();
        for (a, p) in c.args.iter().zip(&sig.params) {
            let (v, t) = self.expr(a)?;
            args.push(self.coerce(a.span(), v, &t, &p.ty)?);
        }
        Ok((Kind::Call(f, args), sig.result.clone()))
    }

    /// The call `c` of `Vec::new()` or `Vec::with_capacity(n)`: a `Vec` is `(array, length)`.
    /// The cells of the array after the length are never read.
    fn vec_fn(&mut self, c: &syn::ExprCall, f: VecFn) -> Result<(Kind, Ty)> {
        let at = c.span();
        let t = self.types.fresh();
        let args: Vec<&syn::Expr> = c.args.iter().collect();
        let array = match (f, args.as_slice()) {
            (VecFn::New, []) => Expr::new(at, Kind::Array(Vec::new())),
            (VecFn::WithCapacity, [n]) => {
                let (n, tn) = self.expr(n)?;
                self.unify(n.span, &tn, &Ty::Int(USIZE))?;
                let zero = Expr::new(at, Kind::Zero(t.clone()));
                Expr::new(at, Kind::Repeat(Box::new(zero), Box::new(n), t.clone()))
            }
            _ => return unsupported(at, "this call"),
        };
        let zero = Expr::new(at, Kind::Int("0".to_string()));
        Ok((Kind::Struct(vec![(0, array), (1, zero)]), Ty::Vec(Box::new(t))))
    }

    /// `vec![...]`, whose tokens are `tokens`: the same as an array literal, but a `Vec`.
    /// `vec![v; n]` computes `v`, then `n`, and clones `v` for each element (`Repeat`).
    fn vec_macro(&mut self, at: Span, tokens: &proc_macro2::TokenStream) -> Result<(Kind, Ty)> {
        let mut group = proc_macro2::Group::new(proc_macro2::Delimiter::Bracket, tokens.clone());
        group.set_span(at);
        let e: syn::Expr = match syn::parse2(proc_macro2::TokenTree::Group(group).into()) {
            Ok(e) => e,
            Err(_) => return unsupported(at, "these arguments of `vec!`"),
        };
        let usize = Ty::Int(USIZE);
        match &e {
            syn::Expr::Array(a) => {
                let (v, t) = self.expr(&e)?;
                let Ty::Array(u, _) = t else { unreachable!("an array literal is an array") };
                let len = Expr::new(at, Kind::Int(a.elems.len().to_string()));
                Ok((Kind::Struct(vec![(0, v), (1, len)]), Ty::Vec(u)))
            }
            syn::Expr::Repeat(r) => {
                let (v, t) = self.expr(&r.expr)?;
                let (n, tn) = self.expr(&r.len)?;
                self.unify(r.len.span(), &tn, &usize)?;
                let scope = self.scope.len();
                let x = self.define(Local { name: "%x".to_string(), mutable: false, ty: t.clone() });
                let k = self.define(Local { name: "%n".to_string(), mutable: false, ty: usize });
                self.scope.truncate(scope);
                let local = |y| Expr::new(at, Kind::Local(y));
                let array = Expr::new(at, Kind::Repeat(Box::new(local(x)), Box::new(local(k)), t.clone()));
                let value = Expr::new(at, Kind::Struct(vec![(0, array), (1, local(k))]));
                let stmts = vec![Stmt::Let { span: r.expr.span(), local: x, value: v }, Stmt::Let { span: r.len.span(), local: k, value: n }];
                Ok((Kind::Block(Block::new(at, stmts, Some(Box::new(value)))), Ty::Vec(Box::new(t))))
            }
            _ => unsupported(at, "these arguments of `vec!`"),
        }
    }

    /// `b` and its type.
    fn block(&mut self, b: &syn::Block) -> Result<(Block, Ty)> {
        self.stmts(b.span(), &b.stmts)
    }

    /// The block of the statements `ss`, at `span`, and its type. A block without a value may
    /// end with a `return`, so its type is not known: it is a new variable.
    fn stmts(&mut self, span: Span, ss: &[syn::Stmt]) -> Result<(Block, Ty)> {
        let scope = self.scope.len();
        let mut stmts = Vec::new();
        let mut value = None;
        let mut ty = self.types.fresh();
        for (i, s) in ss.iter().enumerate() {
            match s {
                syn::Stmt::Local(l) => stmts.extend(self.let_(l)?),
                syn::Stmt::Expr(e, None) if i + 1 == ss.len() => {
                    let (v, t) = self.expr(e)?;
                    value = Some(Box::new(v));
                    ty = t;
                }
                syn::Stmt::Expr(e, _) => stmts.push(Stmt::Expr(self.expr(e)?.0)),
                syn::Stmt::Item(item) => return unsupported(item.span(), "items in a function"),
                syn::Stmt::Macro(m) => {
                    let (kind, _) = self.macro_call(&m.mac)?;
                    stmts.push(Stmt::Expr(Expr::new(m.span(), kind)));
                }
            }
        }
        self.scope.truncate(scope);
        Ok((Block::new(span, stmts, value), ty))
    }

    /// The statements of `let p = e;`.
    fn let_(&mut self, l: &syn::Local) -> Result<Vec<Stmt>> {
        let (pat, annotation) = match &l.pat {
            Pat::Type(p) => (&*p.pat, Some(type_of(self.krate, self.module, self.this, &p.ty)?)),
            p => (p, None),
        };
        let Some(init) = &l.init else {
            return unsupported(l.span(), "`let` without a value (for now)");
        };
        if let Some((_, d)) = &init.diverge {
            return unsupported(d.span(), "`let ... else`");
        }
        let (mut value, mut ty) = self.expr(&init.expr)?;
        if let Some(a) = annotation {
            value = self.coerce(l.span(), value, &ty, &a)?;
            ty = a;
        }
        let mut stmts = Vec::new();
        self.bind_let(l.span(), pat, value, ty, &mut stmts)?;
        Ok(stmts)
    }

    /// The statements of `let p = v`, where `v` has the type `t`, added to `stmts`. `p` is
    /// a name, `_`, or a tuple of such patterns: `let (a, b) = v` is
    /// `let %t = v; let a = %t.0; let b = %t.1`.
    fn bind_let(&mut self, at: Span, p: &Pat, v: Expr, t: Ty, stmts: &mut Vec<Stmt>) -> Result<()> {
        let Pat::Tuple(q) = p else {
            let (name, mutable) = pattern(p)?;
            let local = self.define(Local { name, mutable, ty: t });
            stmts.push(Stmt::Let { span: at, local, value: v });
            return Ok(());
        };
        let tys: Vec<Ty> = q.elems.iter().map(|_| self.types.fresh()).collect();
        self.unify(at, &t, &Ty::Tuple(tys.clone()))?;
        let x = self.define(Local { name: "%t".to_string(), mutable: false, ty: t });
        stmts.push(Stmt::Let { span: at, local: x, value: v });
        for (i, (e, te)) in q.elems.iter().zip(tys).enumerate() {
            let part = Expr::new(at, Kind::Field(Box::new(Expr::new(at, Kind::Local(x))), i));
            self.bind_let(e.span(), e, part, te, stmts)?;
        }
        Ok(())
    }
}


/// The functions of the crate `c`. The function `main` of the root is the program.
pub fn krate(c: &Crate) -> std::result::Result<File, FileError> {
    let in_file = |f: usize| move |error| FileError { file: c.modules[c.functions[f].module].file, error };
    let structs = c
        .structs
        .iter()
        .map(|s| struct_fields(c, s).map_err(|error| FileError { file: c.modules[s.module].file, error }))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let enums = (0..c.enums.len())
        .map(|e| {
            enum_info(c, e).map_err(|error| {
                let m = c.enums[e].item.map_or(0, |(m, _)| m);
                FileError { file: c.modules[m].file, error }
            })
        })
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let signatures = (0..c.functions.len())
        .map(|f| signature(c, &c.functions[f]).map_err(in_file(f)))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let main = c.functions.iter().position(|f| f.module == 0 && f.owner.is_none() && f.sig.ident == "main");
    let mut lowered = Vec::new();
    for (id, sig) in signatures.iter().enumerate() {
        lowered.push(function(c, id, sig, main, &signatures, &structs, &enums).map_err(in_file(id))?);
    }
    let bases = c.sources.iter().map(|s| s.base).collect();
    Ok(File { conversion_check: false, functions: lowered, structs, enums, main, bases })
}

/// The function `id` of the crate `c`, whose signature is `sig`.
fn function(
    c: &Crate,
    id: FnId,
    sig: &Signature,
    main: Option<FnId>,
    signatures: &[Signature],
    structs: &[Vec<(String, Ty)>],
    enums: &[EnumInfo],
) -> Result<Function> {
    let def = &c.functions[id];
    let mut l = Lower {
        krate: c,
        module: def.module,
        this: def.owner,
        // `self` is the first parameter
        write_back: (sig.receiver == Some(Receiver::Mut)).then_some(0),
        signatures,
        structs,
        enums,
        result: sig.result.clone(),
        types: Types::default(),
        locals: sig.params.clone(),
        scope: (0..sig.params.len()).collect(),
        calls: BTreeSet::new(),
        main,
    };
    let (mut body, t) = l.block(def.block)?;
    let span = def.block.span();
    l.unify(span, &t, &sig.result)?;
    let contract = contract(def.attrs, c, def.module, &def.sig, &sig.params, sig.result.clone(), structs)?;
    let mut result = sig.result.clone();
    // a method with `&mut self` gives `(v, self)`, where `v` is the value of its body
    if let Some(x) = l.write_back {
        if contract.is_some() {
            return unsupported(def.sig.ident.span(), "a contract on a method with `&mut self` (for now)");
        }
        let v = l.define(Local { name: "%v".to_string(), mutable: false, ty: t });
        let value = l.with_self(span, Some(Expr::new(span, Kind::Local(v))), x);
        let stmts = vec![Stmt::Let { span, local: v, value: Expr::new(span, Kind::Block(body)) }];
        body = Block::new(span, stmts, Some(Box::new(value)));
        result = Ty::Tuple(vec![result, l.locals[x].ty.clone()]);
    }
    Ok(Function {
        name: def.name.clone(),
        file: c.modules[def.module].file,
        span: def.span,
        name_span: def.sig.ident.span(),
        params: sig.params.len(),
        locals: l.locals,
        body,
        types: l.types,
        contract,
        result,
        calls: l.calls.into_iter().collect(),
        writes: writes(&def.sig, &sig.params, structs, enums),
        facts: facts(&sig.params, structs),
    })
}
