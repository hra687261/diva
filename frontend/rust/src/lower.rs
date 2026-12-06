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
use crate::modules::{Crate, Def, ModId};
use crate::types::{IntTy, Ty, Types};

const TYPES: &str = "this type (only integers, `bool` and `()`)";

/// The type named by `ty`.
fn type_of(ty: &syn::Type) -> Result<Ty> {
    match ty {
        syn::Type::Tuple(t) if t.elems.is_empty() => Ok(Ty::Unit),
        syn::Type::Paren(p) => type_of(&p.elem),
        syn::Type::Path(p) if p.qself.is_none() => match p.path.get_ident() {
            Some(id) if id == "bool" => Ok(Ty::Bool),
            Some(id) => match IntTy::named(&id.to_string()) {
                Some(t) => Ok(Ty::Int(t)),
                None => unsupported(ty.span(), TYPES),
            },
            None => unsupported(ty.span(), TYPES),
        },
        _ => unsupported(ty.span(), TYPES),
    }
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

/// `e` is `std::process::exit`.
fn is_exit(e: &syn::Expr) -> bool {
    let syn::Expr::Path(p) = e else { return false };
    let path = ["std", "process", "exit"];
    p.qself.is_none()
        && p.path.leading_colon.is_none()
        && p.path.segments.len() == path.len()
        && p.path.segments.iter().zip(path).all(|(s, x)| s.ident == x)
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
fn signature(f: &syn::ItemFn) -> Result<Signature> {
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
                params.push(Local { name, mutable, ty: type_of(&p.ty)? });
            }
            syn::FnArg::Receiver(r) => return unsupported(r.span(), "`self` (for now)"),
        }
    }
    let result = match &sig.output {
        syn::ReturnType::Default => Ty::Unit,
        syn::ReturnType::Type(_, t) => type_of(t)?,
    };
    Ok(Signature { params, result })
}

/// The lowering of one function.
struct Lower<'a> {
    krate: &'a Crate<'a>,
    /// The module of the function: names are resolved there.
    module: ModId,
    signatures: &'a [Signature],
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
            _ => unsupported(e.span(), "this left side of `=` (only a `mut` local)"),
        }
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
                _ => return unsupported(at, "this literal (only integers and booleans)"),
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
                            return unsupported(at, "`!` on integers (for now)");
                        }
                        (if_else(a, boolean(at, false), boolean(at, true)), Ty::Bool)
                    }
                    _ => return unsupported(at, "`*` (for now)"),
                }
            }
            syn::Expr::Binary(b) => self.binary(b)?,
            syn::Expr::Assign(a) => {
                let x = self.assigned(&a.left)?;
                let (v, t) = self.expr(&a.right)?;
                self.unify(at, self.locals[x].ty, t)?;
                (Kind::Assign(x, Box::new(v)), Ty::Unit)
            }
            syn::Expr::Call(c) if is_exit(&c.func) => {
                let Some(a) = c.args.first() else { return unsupported(at, "this call") };
                let (v, t) = self.expr(a)?;
                self.unify(a.span(), t, Ty::Int(IntTy::I32))?;
                (Kind::Exit(Box::new(v)), self.types.fresh())
            }
            syn::Expr::Call(c) => self.call(c)?,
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
            syn::Expr::Cast(_) => return unsupported(at, "casts with `as` (for now)"),
            syn::Expr::Macro(m) => self.macro_call(&m.mac)?,
            _ => return unsupported(at, "this expression (for now)"),
        };
        Ok((Expr::new(at, kind), ty))
    }

    fn binary(&mut self, b: &syn::ExprBinary) -> Result<(Kind, Ty)> {
        let at = b.span();
        if let Some(op) = update_op(&b.op) {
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
            Pat::Type(p) => (&*p.pat, Some(type_of(&p.ty)?)),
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
    let signatures = (0..c.functions.len())
        .map(|f| signature(c.functions[f].item).map_err(in_file(f)))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let main = c.functions.iter().position(|f| f.module == 0 && f.item.sig.ident == "main");
    let mut lowered = Vec::new();
    for (id, sig) in signatures.iter().enumerate() {
        lowered.push(function(c, id, sig, main, &signatures).map_err(in_file(id))?);
    }
    Ok(File { functions: lowered, main, bases: c.sources.iter().map(|s| s.base).collect() })
}

/// The function `id` of the crate `c`, whose signature is `sig`.
fn function(c: &Crate, id: FnId, sig: &Signature, main: Option<FnId>, signatures: &[Signature]) -> Result<Function> {
    let def = &c.functions[id];
    let f = def.item;
    let mut l = Lower {
        krate: c,
        module: def.module,
        signatures,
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
