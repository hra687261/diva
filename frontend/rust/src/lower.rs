//! The first pass: from the syntax tree of `syn` to the program of `ir`. It resolves each
//! name to a local or a function, and finds the types as rustc does.

use std::collections::BTreeSet;

use proc_macro2::Span;
use syn::spanned::Spanned;
use syn::punctuated::Punctuated;
use syn::{BinOp, Ident, Lit, Pat, Token, UnOp};

use crate::contract::{ContractItem, contract, term};
use crate::ir::{
    Arith, Block, Cmp, Expr, File, FileError, FnId, Function, Kind, Local, LocalId, Loop, Result, Stmt,
    Term, error, unsupported,
};
use crate::modules::{Crate, Def, ModId, StructDef};
use crate::types::{IntTy, Ty, Types};

const TYPES: &str = "this type (only integers, `bool`, `char`, `()` and the structs of the crate)";

/// `u32`, the type of the code of a `char`.
const U32: IntTy = IntTy { bits: 32, signed: false };

/// The type named by `ty`, in the module `m` of the crate `c`.
fn type_of(c: &Crate, m: ModId, ty: &syn::Type) -> Result<Ty> {
    match ty {
        syn::Type::Tuple(t) if t.elems.is_empty() => Ok(Ty::Unit),
        syn::Type::Paren(p) => type_of(c, m, &p.elem),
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
            match c.path(m, &p.path) {
                Some(Def::Struct(s)) => Ok(Ty::Struct(s)),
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
            Ok((name, type_of(c, s.module, &f.ty)?))
        })
        .collect()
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
}

impl StdMacro {
    fn of(path: &syn::Path) -> Option<StdMacro> {
        let name = path.get_ident()?;
        if name == "panic" || name == "unreachable" || name == "todo" || name == "unimplemented" {
            Some(StdMacro::Panic)
        } else if name == "assert" {
            Some(StdMacro::Assert)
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

/// The types of the parameters and of the result of a function.
struct Signature {
    params: Vec<Local>,
    result: Ty,
}

/// The signature of `f`. Only functions without generics, whose parameters are names,
/// are supported.
fn signature(c: &Crate, m: ModId, f: &syn::ItemFn) -> Result<Signature> {
    let sig = &f.sig;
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
    for input in &sig.inputs {
        match input {
            syn::FnArg::Typed(p) => {
                let (name, mutable) = pattern(&p.pat)?;
                params.push(Local { name, mutable, ty: type_of(c, m, &p.ty)? });
            }
            syn::FnArg::Receiver(r) => return unsupported(r.span(), "`self` (for now)"),
        }
    }
    let result = match &sig.output {
        syn::ReturnType::Default => Ty::Unit,
        syn::ReturnType::Type(_, t) => type_of(c, m, t)?,
    };
    Ok(Signature { params, result })
}

/// The lowering of one function.
struct Lower<'a> {
    krate: &'a Crate<'a>,
    /// The module of the function: names are resolved there.
    module: ModId,
    signatures: &'a [Signature],
    /// The fields of each struct, with their types.
    structs: &'a [Vec<(String, Ty)>],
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

    fn unify(&mut self, at: Span, a: Ty, b: Ty) -> Result<()> {
        self.types
            .unify(a, b)
            .or_else(|_| unsupported(at, "this expression: DIVA can't find its type"))
    }

    /// `t` is an integer type.
    fn integer(&mut self, at: Span, t: Ty) -> Result<()> {
        let i = self.types.fresh_int();
        self.unify(at, t, i)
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

    /// The index of the field `m` of the struct type `t`, the number of fields, and the
    /// type of the field.
    fn field(&self, at: Span, t: Ty, m: &syn::Member) -> Result<(usize, usize, Ty)> {
        let Ty::Struct(s) = self.types.resolve(t) else {
            return unsupported(at, "this field: DIVA can't find the type of the struct");
        };
        let syn::Member::Named(x) = m else { return unsupported(at, "fields without names (for now)") };
        let fields = &self.structs[s];
        match fields.iter().position(|(f, _)| x == f) {
            Some(i) => Ok((i, fields.len(), fields[i].1)),
            None => unsupported(at, "this field"),
        }
    }

    /// `S { a: e1, b: e2 }`, or `S { a: e1, ..x }` for a local `x`.
    fn struct_value(&mut self, s: &syn::ExprStruct) -> Result<(Kind, Ty)> {
        let sid = match self.krate.path(self.module, &s.path) {
            Some(Def::Struct(sid)) if s.qself.is_none() => sid,
            _ => return unsupported(s.path.span(), "this struct (only the structs of the crate)"),
        };
        let ty = Ty::Struct(sid);
        let n = self.structs[sid].len();
        let mut fields = Vec::new();
        for f in &s.fields {
            let (i, _, tf) = self.field(f.span(), ty, &f.member)?;
            let (v, t) = self.expr(&f.expr)?;
            self.unify(f.expr.span(), t, tf)?;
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
            self.unify(rest.span(), self.locals[base].ty, ty)?;
            for i in 0..n {
                if !fields.iter().any(|(j, _)| *j == i) {
                    let x = Expr::new(rest.span(), Kind::Local(base));
                    fields.push((i, Expr::new(rest.span(), Kind::Field(Box::new(x), i, n))));
                }
            }
        }
        Ok((Kind::Struct { fields, n }, ty))
    }

    /// `place = v`, where `v` has the type `t`. `x.a.b = v` gives `x` a new struct. `v` is
    /// computed first, as in Rust.
    fn assign(&mut self, place: &syn::Expr, v: Expr, t: Ty) -> Result<Kind> {
        let at = place.span();
        let syn::Expr::Field(f) = place else {
            let x = self.assigned(place)?;
            self.unify(at, self.locals[x].ty, t)?;
            return Ok(Kind::Assign(x, Box::new(v)));
        };
        let (_, tb) = self.expr(&f.base)?;
        let (i, n, tf) = self.field(at, tb, &f.member)?;
        self.unify(at, tf, t)?;
        let mut fields = vec![(i, v)];
        for j in (0..n).filter(|&j| j != i) {
            let (b, _) = self.expr(&f.base)?;
            fields.push((j, Expr::new(at, Kind::Field(Box::new(b), j, n))));
        }
        self.assign(&f.base, Expr::new(at, Kind::Struct { fields, n }), tb)
    }

    /// `e` and its type.
    fn expr(&mut self, e: &syn::Expr) -> Result<(Expr, Ty)> {
        let at = e.span();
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
            syn::Expr::Path(p) => match single_name(p).and_then(|x| self.local(x)) {
                Some(l) => (Kind::Local(l), self.locals[l].ty),
                None => match self.function(p) {
                    Some(_) => return unsupported(at, "a function used as a value (for now)"),
                    None => return unsupported(at, "this name"),
                },
            },
            syn::Expr::Unary(u) => {
                let (a, t) = self.expr(&u.expr)?;
                match u.op {
                    UnOp::Neg(_) => {
                        self.integer(at, t)?;
                        let zero = Expr::new(at, Kind::Int("0".to_string()));
                        (Kind::Arith(Arith::Sub, Box::new(zero), Box::new(a), t), t)
                    }
                    UnOp::Not(_) => {
                        if self.types.unify(t, Ty::Bool).is_err() {
                            self.integer(at, t)?;
                            (Kind::BitNot(Box::new(a), t), t)
                        } else {
                            (if_else(a, boolean(at, false), boolean(at, true)), Ty::Bool)
                        }
                    }
                    _ => return unsupported(at, "`*` (for now)"),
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
                let (i, n, ty) = self.field(at, t, &f.member)?;
                (Kind::Field(Box::new(base), i, n), ty)
            }
            syn::Expr::Call(c) if is_std(&c.func, ["std", "process", "exit"]) => {
                let Some(a) = c.args.first() else { return unsupported(at, "this call") };
                let (v, t) = self.expr(a)?;
                self.unify(a.span(), t, Ty::Int(IntTy::I32))?;
                (Kind::Exit(Box::new(v)), self.types.fresh())
            }
            // `std::cmp::min(a, b)` is `a.min(b)`
            syn::Expr::Call(c)
                if c.args.len() == 2
                    && (is_std(&c.func, ["std", "cmp", "min"]) || is_std(&c.func, ["std", "cmp", "max"])) =>
            {
                let syn::Expr::Path(p) = &*c.func else { unreachable!("`is_std` checks a path") };
                let args: Vec<&syn::Expr> = c.args.iter().collect();
                self.method(at, &p.path.segments[2].ident, args[0], &args[1..])?
            }
            syn::Expr::Call(c) => self.call(c)?,
            syn::Expr::MethodCall(m) => self.method_call(m)?,
            syn::Expr::If(i) if matches!(&*i.cond, syn::Expr::Let(_)) => {
                let syn::Expr::Let(l) = &*i.cond else { unreachable!("matched above") };
                self.if_let(i, l)?
            }
            syn::Expr::Match(mt) => match checked_call(&mt.expr) {
                Some((call, op)) => self.checked_match(mt, call, op)?,
                None => return unsupported(at, "`match` (only on `a.checked_add(b)` and the other `checked_*` methods, for now)"),
            },
            syn::Expr::If(i) => {
                let (c, tc) = self.expr(&i.cond)?;
                self.unify(i.cond.span(), tc, Ty::Bool)?;
                let (then, t) = self.block(&i.then_branch)?;
                let otherwise = match &i.else_branch {
                    Some((_, e2)) => {
                        let (v, te) = self.expr(e2)?;
                        self.unify(at, t, te)?;
                        Some(Box::new(v))
                    }
                    None => {
                        self.unify(at, t, Ty::Unit)?;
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
                self.unify(at, t, self.result)?;
                (Kind::Return(v), self.types.fresh())
            }
            syn::Expr::While(w) if w.label.is_none() => {
                let (c, tc) = self.expr(&w.cond)?;
                self.unify(w.cond.span(), tc, Ty::Bool)?;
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
            syn::Expr::Cast(c) => self.cast(c)?,
            syn::Expr::Macro(m) => self.macro_call(&m.mac)?,
            _ => return unsupported(at, "this expression (for now)"),
        };
        Ok((Expr::new(at, kind), ty))
    }

    /// `e as t`, where `t` is an integer type or `char`.
    fn cast(&mut self, c: &syn::ExprCast) -> Result<(Kind, Ty)> {
        let (e, from) = self.expr(&c.expr)?;
        match type_of(self.krate, self.module, &c.ty)? {
            Ty::Int(to) => Ok((Kind::Cast(Box::new(e), from, to), Ty::Int(to))),
            // rustc only casts a `u8` to a `char`. The code stays the same.
            Ty::Char => {
                self.unify(c.span(), from, Ty::Int(IntTy { bits: 8, signed: false }))?;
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
        self.integer(m.receiver.span(), t)?;
        let (b, tb) = self.expr(&m.args[0])?;
        self.unify(m.args[0].span(), tb, t)?;
        let scope = self.scope.len();
        let xa = self.define(Local { name: "%a".to_string(), mutable: false, ty: t });
        let xb = self.define(Local { name: "%b".to_string(), mutable: false, ty: t });
        let mut stmts = vec![
            Stmt::Let { span: m.receiver.span(), local: xa, value: a },
            Stmt::Let { span: m.args[0].span(), local: xb, value: b },
        ];
        let local = |x| Expr::new(at, Kind::Local(x));
        let exact = |op| Expr::new(at, Kind::Exact(op, Box::new(local(xa)), Box::new(local(xb))));
        let fits = |e| Expr::new(at, Kind::Fits(Box::new(e), t));
        let (cond, value) = match op {
            // `None` for `b == 0`, and when `a / b` doesn't fit: for `MIN / -1`, also with `%`
            Arith::Div | Arith::Rem => {
                let zero = Expr::new(at, Kind::Int("0".to_string()));
                let nonzero = Expr::new(at, Kind::Cmp(Cmp::Ne, Box::new(local(xb)), Box::new(zero)));
                (Expr::new(at, if_else(nonzero, fits(exact(Arith::Div)), boolean(at, false))), exact(op))
            }
            // `a op b`, computed once, before the test
            _ => {
                let xc = self.define(Local { name: "%c".to_string(), mutable: false, ty: t });
                stmts.push(Stmt::Let { span: at, local: xc, value: exact(op) });
                (fits(local(xc)), local(xc))
            }
        };
        let (yes, ty) = some(self, value, t)?;
        let (before, no, tn) = none(self, t)?;
        self.unify(at, ty, tn)?;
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
                self.integer(call.receiver.span(), t)?;
                let (b, tb) = self.expr(&call.args[0])?;
                self.unify(call.args[0].span(), tb, t)?;
                Ok((Kind::Arith(op, Box::new(a), Box::new(b), t), t))
            }
            // Rust computes the default `d` before the test
            ("unwrap_or", 1) => self.checked(at, call, op, |_, v, t| Ok((v, t)), |s, t| {
                let d = &m.args[0];
                let (v, td) = s.expr(d)?;
                s.unify(d.span(), td, t)?;
                let x = s.define(Local { name: "%d".to_string(), mutable: false, ty: t });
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

    /// `if let Some(x) = a.checked_op(b) { ... } else { ... }`, or with `None`.
    fn if_let(&mut self, i: &syn::ExprIf, l: &syn::ExprLet) -> Result<(Kind, Ty)> {
        let Some((call, op)) = checked_call(&l.expr) else {
            return unsupported(l.span(), "`if let` (only on `a.checked_add(b)` and the other `checked_*` methods, for now)");
        };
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
        let args: Vec<&syn::Expr> = m.args.iter().collect();
        self.method(m.span(), &m.method, &m.receiver, &args)
    }

    /// `receiver.name(args)` at `at`, for a method `name` of the integer types or of `char`.
    /// The call is replaced by the code of the method, on a local `%self` set to `receiver`,
    /// and a local `%other` set to the argument. `pow` with an exponent that isn't a literal
    /// is a loop (`Lower::pow`).
    fn method(&mut self, at: Span, name: &Ident, receiver: &syn::Expr, args: &[&syn::Expr]) -> Result<(Kind, Ty)> {
        let exponent = match (name.to_string().as_str(), args) {
            ("pow", [syn::Expr::Lit(syn::ExprLit { lit: Lit::Int(n), .. })]) => Some(n.base10_parse::<u32>().or_else(|_| unsupported(n.span(), "this exponent"))?),
            ("pow", [n]) => return self.pow(at, receiver, n),
            _ => None,
        };
        if args.len() > 1 {
            return unsupported(at, "this method (for now)");
        }
        let (r, tr) = self.expr(receiver)?;
        let scope = self.scope.len();
        let me = self.define(Local { name: "%self".to_string(), mutable: false, ty: tr });
        let mut stmts = vec![Stmt::Let { span: receiver.span(), local: me, value: r }];
        let other = match args.first() {
            Some(_) if exponent.is_some() => None,
            Some(a) => {
                let (v, t) = self.expr(a)?;
                self.unify(a.span(), t, tr)?;
                let x = self.define(Local { name: "%other".to_string(), mutable: false, ty: tr });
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
        let t = self.types.resolve(tr);
        let ascii = matches!(t, Ty::Char | Ty::Int(IntTy { bits: 8, signed: false }));
        let (value, ty) = match (name.to_string().as_str(), t, other) {
            ("abs", Ty::Int(i), None) if i.signed => {
                let neg = Expr::new(at, Kind::Arith(Arith::Sub, Box::new(int("0")), Box::new(x()), tr));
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
                    p = Expr::new(at, Kind::Arith(Arith::Mul, Box::new(p), Box::new(x()), tr));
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
    fn pow(&mut self, at: Span, receiver: &syn::Expr, n: &syn::Expr) -> Result<(Kind, Ty)> {
        let (x, t) = self.expr(receiver)?;
        self.integer(receiver.span(), t)?;
        let (e, tn) = self.expr(n)?;
        self.unify(n.span(), tn, Ty::Int(U32))?;
        let scope = self.scope.len();
        let xx = self.define(Local { name: "%x".to_string(), mutable: false, ty: t });
        let xn = self.define(Local { name: "%n".to_string(), mutable: true, ty: Ty::Int(U32) });
        let xp = self.define(Local { name: "%p".to_string(), mutable: true, ty: t });
        self.scope.truncate(scope);
        let local = |l| Expr::new(at, Kind::Local(l));
        let int = |v: &str| Expr::new(at, Kind::Int(v.to_string()));
        let more = Expr::new(at, Kind::Cmp(Cmp::Gt, Box::new(local(xn)), Box::new(int("0"))));
        let body = Block::new(
            at,
            vec![
                Stmt::Expr(Expr::new(at, Kind::Update(Arith::Mul, xp, Box::new(local(xx)), t))),
                Stmt::Expr(Expr::new(at, Kind::Update(Arith::Sub, xn, Box::new(int("1")), Ty::Int(U32)))),
            ],
            None,
        );
        let repeat = Kind::While(Some(Box::new(more)), Loop { invariants: Vec::new(), body });
        let stmts = vec![
            Stmt::Let { span: receiver.span(), local: xx, value: x },
            Stmt::Let { span: n.span(), local: xn, value: e },
            Stmt::Let { span: at, local: xp, value: int("1") },
            Stmt::Expr(Expr::new(at, repeat)),
        ];
        Ok((Kind::Block(Block::new(at, stmts, Some(Box::new(local(xp))))), t))
    }

    /// `a << k` (`left`) or `a >> k`, where `k` is the literal `amount`.
    fn shift(&mut self, at: Span, left: bool, a: &syn::Expr, amount: &syn::Expr) -> Result<(Kind, Ty)> {
        let syn::Expr::Lit(syn::ExprLit { lit: Lit::Int(k), .. }) = amount else {
            return unsupported(amount.span(), "a shift by an amount that isn't a literal (for now)");
        };
        let k = k.base10_parse::<u32>().or_else(|_| unsupported(k.span(), "this shift amount"))?;
        let (e, t) = self.expr(a)?;
        self.integer(at, t)?;
        Ok((Kind::Shift { left, e: Box::new(e), k, t }, t))
    }

    fn binary(&mut self, b: &syn::ExprBinary) -> Result<(Kind, Ty)> {
        let at = b.span();
        match b.op {
            BinOp::Shl(_) | BinOp::Shr(_) => return self.shift(at, matches!(b.op, BinOp::Shl(_)), &b.left, &b.right),
            // `a <<= k` is `a = a << k`
            BinOp::ShlAssign(_) | BinOp::ShrAssign(_) => {
                let (new, t) = self.shift(at, matches!(b.op, BinOp::ShlAssign(_)), &b.left, &b.right)?;
                return Ok((self.assign(&b.left, Expr::new(at, new), t)?, Ty::Unit));
            }
            _ => {}
        }
        if let Some(op) = update_op(&b.op) {
            if let syn::Expr::Field(_) = &*b.left {
                // `x.a += v` is `x.a = x.a + v`
                let (v, tv) = self.expr(&b.right)?;
                if v.effects {
                    return unsupported(b.right.span(), "an assignment, a jump or a loop in the right side of `+=` on a field (for now)");
                }
                let (old, t) = self.expr(&b.left)?;
                self.unify(at, t, tv)?;
                self.integer(at, t)?;
                let new = Expr::new(at, Kind::Arith(op, Box::new(old), Box::new(v), t));
                return Ok((self.assign(&b.left, new, t)?, Ty::Unit));
            }
            let x = self.assigned(&b.left)?;
            let t = self.locals[x].ty;
            let (v, tv) = self.expr(&b.right)?;
            self.unify(at, t, tv)?;
            self.integer(at, t)?;
            return Ok((Kind::Update(op, x, Box::new(v), t), Ty::Unit));
        }
        let Some(op) = binary_op(&b.op) else { return unsupported(at, "this operator (for now)") };
        let (l, tl) = self.expr(&b.left)?;
        let (r, tr) = self.expr(&b.right)?;
        Ok(match op {
            Op::Arith(op) => {
                self.unify(at, tl, tr)?;
                self.integer(at, tl)?;
                (Kind::Arith(op, Box::new(l), Box::new(r), tl), tl)
            }
            Op::Cmp(op) => {
                self.unify(at, tl, tr)?;
                if let Ty::Struct(_) = self.types.resolve(tl) {
                    return unsupported(at, "comparisons of structs (for now)");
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
        let syn::Expr::Range(r) = &*f.expr else {
            return unsupported(f.expr.span(), "this `for` (only on a range `a..b` or `a..=b`, for now)");
        };
        let (Some(a), Some(b)) = (&r.start, &r.end) else {
            return unsupported(r.span(), "a range without a start or an end");
        };
        let (start, ta) = self.expr(a)?;
        let (end, tb) = self.expr(b)?;
        self.unify(r.span(), ta, tb)?;
        self.integer(r.span(), ta)?;
        let (name, mutable) = pattern(&f.pat)?;
        if mutable {
            return unsupported(f.pat.span(), "`for mut` (for now)");
        }
        let scope = self.scope.len();
        let var = self.define(Local { name, mutable, ty: ta });
        let body = self.loop_body(&f.body)?;
        self.scope.truncate(scope);
        let inclusive = matches!(r.limits, syn::RangeLimits::Closed(_));
        let kind = Kind::For { var, start: Box::new(start), end: Box::new(end), inclusive, body };
        Ok((kind, Ty::Unit))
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
            let names = |x: &Ident| self.local(x).map(Term::Local);
            invariants.push(term(&e, &names, "a local here")?);
            rest = more;
        }
        let (body, t) = self.stmts(b.span(), rest)?;
        self.unify(b.span(), t, Ty::Unit)?;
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
            return unsupported(at, "this macro (only `panic!`, `unreachable!`, `todo!`, `unimplemented!` and `assert!`, for now)");
        };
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
                self.unify(at, t, Ty::Bool)?;
                (Kind::Assert(Box::new(c)), Ty::Unit)
            }
        })
    }

    /// The function of the crate that `p` names, if it names one.
    fn function(&self, p: &syn::ExprPath) -> Option<FnId> {
        if p.qself.is_some() {
            return None;
        }
        match self.krate.path(self.module, &p.path)? {
            Def::Fn(f) => Some(f),
            _ => None,
        }
    }

    /// A call of a function of the crate.
    fn call(&mut self, c: &syn::ExprCall) -> Result<(Kind, Ty)> {
        let f = match &*c.func {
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
            self.unify(a.span(), t, p.ty)?;
            args.push(v);
        }
        Ok((Kind::Call(f, args), sig.result))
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
                syn::Stmt::Local(l) => stmts.push(self.let_(l)?),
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

    fn let_(&mut self, l: &syn::Local) -> Result<Stmt> {
        let (pat, annotation) = match &l.pat {
            Pat::Type(p) => (&*p.pat, Some(type_of(self.krate, self.module, &p.ty)?)),
            p => (p, None),
        };
        let (name, mutable) = pattern(pat)?;
        let Some(init) = &l.init else {
            return unsupported(l.span(), "`let` without a value (for now)");
        };
        if let Some((_, d)) = &init.diverge {
            return unsupported(d.span(), "`let ... else`");
        }
        let (value, ty) = self.expr(&init.expr)?;
        if let Some(a) = annotation {
            self.unify(l.span(), ty, a)?;
        }
        let local = self.define(Local { name, mutable, ty });
        Ok(Stmt::Let { span: l.span(), local, value })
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
    let signatures = (0..c.functions.len())
        .map(|f| signature(c, c.functions[f].module, c.functions[f].item).map_err(in_file(f)))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let main = c.functions.iter().position(|f| f.module == 0 && f.item.sig.ident == "main");
    let mut lowered = Vec::new();
    for (id, sig) in signatures.iter().enumerate() {
        lowered.push(function(c, id, sig, main, &signatures, &structs).map_err(in_file(id))?);
    }
    let bases = c.sources.iter().map(|s| s.base).collect();
    Ok(File { conversion_check: false, functions: lowered, structs, main, bases })
}

/// The function `id` of the crate `c`, whose signature is `sig`.
fn function(
    c: &Crate,
    id: FnId,
    sig: &Signature,
    main: Option<FnId>,
    signatures: &[Signature],
    structs: &[Vec<(String, Ty)>],
) -> Result<Function> {
    let def = &c.functions[id];
    let f = def.item;
    let mut l = Lower {
        krate: c,
        module: def.module,
        signatures,
        structs,
        result: sig.result,
        types: Types::default(),
        locals: sig.params.clone(),
        scope: (0..sig.params.len()).collect(),
        calls: BTreeSet::new(),
        main,
    };
    let (body, t) = l.block(&f.block)?;
    l.unify(f.block.span(), t, sig.result)?;
    Ok(Function {
        name: def.name.clone(),
        file: c.modules[def.module].file,
        span: f.span(),
        name_span: f.sig.ident.span(),
        params: sig.params.len(),
        locals: l.locals,
        body,
        types: l.types,
        contract: contract(&f.attrs, c, def.module, &f.sig.ident, &sig.params)?,
        result: sig.result,
        calls: l.calls.into_iter().collect(),
    })
}
