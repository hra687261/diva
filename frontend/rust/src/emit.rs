//! The second pass: from the program of `ir` to the S-expressions that
//! `Diva/Frontend/Sexp.lean` reads.
//!
//! - A `mut` local is a ref: reading it is `deref`, and `x = e` is `assign`.
//! - An integer operation is followed by the check that its result fits (`overflow`), so
//!   an overflow is a runtime error, as in a debug build.
//! - `return e` is supported where its value is the result of the function. The code after
//!   a statement that may return is a function `%kN`, called where the statement ends
//!   without returning.
//! - The body of `main` is the program, after the functions, as for C. So `prove` proves
//!   that it doesn't fail. `std::process::exit(e)` may be where it ends `main`: the value of
//!   the program is then `e`.
//! - The functions come after the functions that they call. A function that calls itself
//!   is a `letrec`.

use proc_macro2::Span;

use crate::ir::{
    Arith, Block, Clause, Cmp, Contract, Expr, File, FnId, Function, Kind, Local, LocalId, Result,
    Stmt, Term, unsupported,
};
use crate::sexp::{At, Sexp};
use crate::types::Ty;

fn bytes(span: Span) -> At {
    let r = span.byte_range();
    (r.start, r.end)
}

/// `(KIND START STOP args...)`
fn node(kind: &'static str, at: At, args: Vec<Sexp>) -> Sexp {
    Sexp::Node { kind, at, args }
}

fn var(at: At, x: &str) -> Sexp {
    node("var", at, vec![Sexp::str(x)])
}

fn unit(at: At) -> Sexp {
    node("unit", at, vec![])
}

fn bool_(at: At, b: bool) -> Sexp {
    node("bool", at, vec![Sexp::atom(b)])
}

fn letin(at: At, x: &str, a: Sexp, b: Sexp) -> Sexp {
    node("letin", at, vec![Sexp::str(x), a, b])
}

/// `a; b`
fn seq(at: At, a: Sexp, b: Sexp) -> Sexp {
    letin(at, "_", a, b)
}

fn lam(at: At, x: &str, b: Sexp) -> Sexp {
    node("lam", at, vec![Sexp::str(x), b])
}

fn ite(at: At, c: Sexp, t: Sexp, e: Sexp) -> Sexp {
    node("ite", at, vec![c, t, e])
}

fn app(at: At, f: Sexp, a: Sexp) -> Sexp {
    node("app", at, vec![f, a])
}

fn binop(at: At, op: &'static str, a: Sexp, b: Sexp) -> Sexp {
    node("binop", at, vec![Sexp::atom(op), a, b])
}

fn arith_name(op: Arith) -> &'static str {
    match op {
        Arith::Add => "add",
        Arith::Sub => "sub",
        Arith::Mul => "mul",
        Arith::Div => "div",
        Arith::Rem => "mod",
    }
}

fn cmp_name(op: Cmp) -> &'static str {
    match op {
        Cmp::Eq => "eq",
        Cmp::Ne => "ne",
        Cmp::Lt => "lt",
        Cmp::Le => "le",
        Cmp::Gt => "gt",
        Cmp::Ge => "ge",
    }
}

/// The code of one function.
struct Emit<'a> {
    file: &'a File,
    f: &'a Function,
    /// The number of new names `%...` used so far.
    fresh: usize,
    /// `f` is `main`, where `std::process::exit` may be.
    main: bool,
    /// The join points `%k` used so far.
    joins: Vec<String>,
}

impl<'a> Emit<'a> {
    fn new_name(&mut self, prefix: char) -> String {
        self.fresh += 1;
        format!("%{prefix}{}", self.fresh)
    }

    fn name(&self, x: LocalId) -> &'a str {
        &self.f.locals[x].name
    }

    /// The value of the local `x`.
    fn read(&self, at: At, x: LocalId) -> Sexp {
        let v = var(at, self.name(x));
        if self.f.locals[x].mutable { node("deref", at, vec![v]) } else { v }
    }

    /// `a op b`, then the check that its result fits in the integer type `t`.
    fn arith(&mut self, at: At, op: Arith, t: Ty, a: Sexp, b: Sexp) -> Sexp {
        let t = self.f.types.int(t).expect("`lower` gives an integer type to each operation");
        let overflow = |e| {
            let mut args = vec![Sexp::atom(t.bits)];
            if !t.signed {
                args.push(Sexp::atom("unsigned"));
            }
            args.push(e);
            node("overflow", at, args)
        };
        if !matches!(op, Arith::Rem) || !t.signed {
            return overflow(binop(at, arith_name(op), a, b));
        }
        // `a % b` fails when `a / b` does: for `MIN % -1`, as in Rust
        let (x, y) = (self.new_name('a'), self.new_name('b'));
        let check = overflow(binop(at, "div", var(at, &x), var(at, &y)));
        let rem = binop(at, "mod", var(at, &x), var(at, &y));
        letin(at, &x, a, letin(at, &y, b, seq(at, check, rem)))
    }

    /// The code of `e`. With `tail`, the value of `e` is the result of the function, so
    /// `return` may be in it.
    fn expr(&mut self, e: &Expr, tail: bool) -> Result<Sexp> {
        let at = bytes(e.span);
        Ok(match &e.kind {
            Kind::Int(n) => node("int", at, vec![Sexp::atom(n)]),
            Kind::Bool(b) => bool_(at, *b),
            Kind::Unit => unit(at),
            Kind::Local(x) => self.read(at, *x),
            Kind::Arith(op, a, b, t) => {
                let a = self.expr(a, false)?;
                let b = self.expr(b, false)?;
                self.arith(at, *op, *t, a, b)
            }
            Kind::Cmp(op, a, b) => binop(at, cmp_name(*op), self.expr(a, false)?, self.expr(b, false)?),
            Kind::Assign(x, v) => node("assign", at, vec![var(at, self.name(*x)), self.expr(v, false)?]),
            Kind::Update(op, x, v, t) => {
                // `x += v`: `v` first, then `x := !x + v`
                let v = self.expr(v, false)?;
                let tmp = self.new_name('t');
                let new = self.arith(at, *op, *t, self.read(at, *x), var(at, &tmp));
                letin(at, &tmp, v, node("assign", at, vec![var(at, self.name(*x)), new]))
            }
            Kind::Call(f, args) => {
                let mut code = var(at, &self.file.functions[*f].name);
                if args.is_empty() {
                    code = app(at, code, unit(at));
                }
                for a in args {
                    code = app(at, code, self.expr(a, false)?);
                }
                code
            }
            Kind::Assert(c) => node("assert", at, vec![self.expr(c, false)?]),
            // the value of the program, as `return n` in the `main` of C
            Kind::Exit(v) if tail && self.main => self.expr(v, false)?,
            Kind::Exit(_) => {
                return unsupported(e.span, "`std::process::exit` here (only where it ends `main`)");
            }
            Kind::If(c, t, f) => {
                let c = self.expr(c, false)?;
                let t = self.block(t, tail, None)?;
                let f = match f {
                    Some(f) => self.expr(f, tail)?,
                    None => unit(at),
                };
                ite(at, c, t, f)
            }
            Kind::Block(b) => self.block(b, tail, None)?,
            Kind::Return(v) => {
                if !tail {
                    return unsupported(
                        e.span,
                        "`return` here (only where its value is the result of the function)",
                    );
                }
                match v {
                    Some(v) => self.expr(v, false)?,
                    None => unit(at),
                }
            }
        })
    }

    /// The code of `b`. With `then`, the value of `b` is dropped, then comes `then`.
    fn block(&mut self, b: &Block, tail: bool, then: Option<Sexp>) -> Result<Sexp> {
        self.stmts(b, 0, tail, then)
    }

    /// The code of the statements of `b` from the `i`-th one, then the value of `b`, then
    /// `then`.
    fn stmts(&mut self, b: &Block, i: usize, tail: bool, then: Option<Sexp>) -> Result<Sexp> {
        let Some(s) = b.stmts.get(i) else {
            return match (&b.value, then) {
                (Some(v), None) => self.expr(v, tail),
                (Some(v), Some(after)) => self.statement(v, tail, after),
                (None, Some(after)) => Ok(after),
                (None, None) => Ok(unit(bytes(b.span))),
            };
        };
        match s {
            Stmt::Let { span, local, value } => {
                let at = bytes(*span);
                let v = self.expr(value, false)?;
                let v = if self.f.locals[*local].mutable { node("ref", at, vec![v]) } else { v };
                let body = self.stmts(b, i + 1, tail, then)?;
                Ok(letin(at, self.name(*local), v, body))
            }
            // the statements after a `return` or an `exit` never run
            Stmt::Expr(e) if matches!(e.kind, Kind::Return(_) | Kind::Exit(_)) => self.expr(e, tail),
            Stmt::Expr(e) => {
                let after = self.stmts(b, i + 1, tail, then)?;
                self.statement(e, tail, after)
            }
        }
    }

    /// The code of the statement `e`, then `after`.
    fn statement(&mut self, e: &Expr, tail: bool, after: Sexp) -> Result<Sexp> {
        let at = bytes(e.span);
        if !(tail && e.returns) {
            return Ok(seq(at, self.expr(e, false)?, after));
        }
        // `after` is the function `%k`, called where `e` ends without returning. `after`
        // stays out of the scopes of `e`.
        let k = self.new_name('k');
        self.joins.push(k.clone());
        let call = app(at, var(at, &k), unit(at));
        let code = self.returning(e, call)?;
        Ok(letin(at, &k, lam(at, "_", after), code))
    }

    /// The code of `e`, which may return, then `then` where `e` doesn't return.
    fn returning(&mut self, e: &Expr, then: Sexp) -> Result<Sexp> {
        let at = bytes(e.span);
        match &e.kind {
            Kind::Return(_) | Kind::Exit(_) => self.expr(e, true),
            Kind::Block(b) => self.block(b, true, Some(then)),
            Kind::If(c, t, f) => {
                let c = self.expr(c, false)?;
                let t = self.block(t, true, Some(then.clone()))?;
                let f = match f {
                    Some(f) => self.returning(f, then)?,
                    None => then,
                };
                Ok(ite(at, c, t, f))
            }
            _ => unsupported(e.span, "`return` here (only in a block or an `if` that is a statement)"),
        }
    }
}

/// The name of the result in a contract. It can't be a name of the program.
const RESULT: &str = "%result";

fn term(t: &Term) -> Sexp {
    let list = |kind: &str, args: Vec<Sexp>| {
        let mut xs = vec![Sexp::atom(kind)];
        xs.extend(args);
        Sexp::List(xs)
    };
    match t {
        Term::Int(n) => list("int", vec![Sexp::atom(n)]),
        Term::Bool(b) => list("bool", vec![Sexp::atom(b)]),
        Term::Var(x) => list("var", vec![Sexp::str(x)]),
        Term::Result => list("var", vec![Sexp::str(RESULT)]),
        Term::Arith(op, a, b) => list("binop", vec![Sexp::atom(arith_name(*op)), term(a), term(b)]),
        Term::Cmp(op, a, b) => list("binop", vec![Sexp::atom(cmp_name(*op)), term(a), term(b)]),
        Term::And(a, b) => list("and", vec![term(a), term(b)]),
        Term::Or(a, b) => list("or", vec![term(a), term(b)]),
        Term::Not(a) => list("not", vec![term(a)]),
    }
}

/// `(contract "%result" (requires START STOP TERM) ... (ensures START STOP TERM) ...)`
fn contract(c: &Contract) -> Sexp {
    let clause = |kind: &str, c: &Clause| {
        let at = bytes(c.span);
        Sexp::List(vec![Sexp::atom(kind), Sexp::atom(at.0), Sexp::atom(at.1), term(&c.term)])
    };
    let mut xs = vec![Sexp::atom("contract"), Sexp::str(RESULT)];
    xs.extend(c.requires.iter().map(|c| clause("requires", c)));
    xs.extend(c.ensures.iter().map(|c| clause("ensures", c)));
    Sexp::List(xs)
}

/// The type `t`, for `prove`: an integer type is a machine type.
fn machine_type(t: Ty) -> Sexp {
    match t {
        Ty::Int(t) if t.signed => Sexp::List(vec![Sexp::atom("machine"), Sexp::atom(t.bits)]),
        Ty::Int(t) => Sexp::List(vec![Sexp::atom("machine"), Sexp::atom(t.bits), Sexp::atom("unsigned")]),
        Ty::Bool => Sexp::atom("bool"),
        Ty::Unit | Ty::Var(_) => Sexp::atom("unit"),
    }
}

/// `(joins "k" ...)`: the join points of an item, which `check` and `prove` handle as
/// those of C.
fn joins_field(joins: &[String]) -> Sexp {
    let mut xs = vec![Sexp::atom("joins")];
    xs.extend(joins.iter().map(|k| Sexp::str(k)));
    Sexp::List(xs)
}

/// `(info (params TYPE ...) (result TYPE) (joins "k" ...))`. A function without parameters
/// takes `()`.
fn info(f: &Function, joins: &[String]) -> Sexp {
    let mut params = vec![Sexp::atom("params")];
    params.extend(f.locals[..f.params].iter().map(|p| machine_type(p.ty)));
    if f.params == 0 {
        params.push(Sexp::atom("unit"));
    }
    let result = Sexp::List(vec![Sexp::atom("result"), machine_type(f.result)]);
    Sexp::List(vec![Sexp::atom("info"), Sexp::List(params), result, joins_field(joins)])
}

/// The type `t` of a parameter, for its type hint.
fn type_sexp(t: Ty) -> Sexp {
    match t {
        Ty::Int(t) => Sexp::List(vec![Sexp::atom("range"), Sexp::atom(t.min()), Sexp::atom(t.max())]),
        Ty::Bool => Sexp::atom("bool"),
        Ty::Unit | Ty::Var(_) => Sexp::atom("unit"),
    }
}

/// The item of the function `id`, with its contract and its `info`, and the types of its
/// parameters: `(START STOP "x" TYPE)`, where `START STOP` are the bytes of `fun x` (of the
/// body, for the first parameter of a `letrec`).
fn function(file: &File, id: FnId) -> Result<(Sexp, Vec<Sexp>)> {
    let f = &file.functions[id];
    let mut emit = Emit { file, f, fresh: 0, main: false, joins: Vec::new() };
    let mut code = emit.block(&f.body, true, None)?;
    let at = bytes(f.span);
    let params = &f.locals[..f.params];
    // a `mut` parameter is a ref
    for p in params.iter().rev().filter(|p| p.mutable) {
        code = letin(at, &p.name, node("ref", at, vec![var(at, &p.name)]), code);
    }
    let hint = |at: At, p: &Local| {
        let x = Sexp::str(&p.name);
        Sexp::List(vec![Sexp::atom(at.0), Sexp::atom(at.1), x, type_sexp(p.ty)])
    };
    let mut hints = Vec::new();
    for p in params.iter().skip(1).rev() {
        code = lam(at, &p.name, code);
        hints.push(hint(at, p));
    }
    // a function without parameters takes `()`
    let first = params.first().map_or("_", |p| p.name.as_str());
    let mut item = if f.calls.contains(&id) {
        let Sexp::Node { at: body, .. } = code else { unreachable!("the code of a body is a node") };
        hints.extend(params.first().map(|p| hint(body, p)));
        vec![Sexp::atom("letrec"), Sexp::str(&f.name), Sexp::str(first), code]
    } else {
        hints.extend(params.first().map(|p| hint(at, p)));
        vec![Sexp::atom("let"), Sexp::str(&f.name), lam(at, first, code)]
    };
    item.extend(f.contract.as_ref().map(contract));
    item.push(info(f, &emit.joins));
    Ok((Sexp::List(item), hints))
}

/// The functions of `file`, each one after the functions that it calls. Functions that
/// call each other are rejected.
fn callees_first(file: &File) -> Result<Vec<FnId>> {
    #[derive(Clone, Copy)]
    enum Mark {
        New,
        Visiting,
        Done,
    }
    fn visit(file: &File, f: FnId, marks: &mut [Mark], order: &mut Vec<FnId>) -> Result<()> {
        match marks[f] {
            Mark::Done => return Ok(()),
            Mark::Visiting => {
                let span = file.functions[f].name_span;
                return unsupported(span, "functions that call each other (for now)");
            }
            Mark::New => {}
        }
        marks[f] = Mark::Visiting;
        for &g in file.functions[f].calls.iter().filter(|&&g| g != f) {
            visit(file, g, marks, order)?;
        }
        marks[f] = Mark::Done;
        order.push(f);
        Ok(())
    }
    let mut marks = vec![Mark::New; file.functions.len()];
    let mut order = Vec::new();
    for f in 0..file.functions.len() {
        visit(file, f, &mut marks, &mut order)?;
    }
    Ok(order)
}

/// The program of `file`: `(program ITEM ...)`.
pub fn program(file: &File) -> Result<Sexp> {
    let mut items = vec![Sexp::atom("program")];
    let mut hints = vec![Sexp::atom("types")];
    for f in callees_first(file)?.into_iter().filter(|f| Some(*f) != file.main) {
        let (item, h) = function(file, f)?;
        items.push(item);
        hints.extend(h);
    }
    items.push(Sexp::List(hints));
    if let Some(m) = file.main {
        let f = &file.functions[m];
        if f.contract.is_some() {
            return unsupported(f.name_span, "a contract on `main`");
        }
        let mut emit = Emit { file, f, fresh: 0, main: true, joins: Vec::new() };
        let body = emit.block(&f.body, true, None)?;
        let info = Sexp::List(vec![Sexp::atom("info"), joins_field(&emit.joins)]);
        items.push(Sexp::List(vec![Sexp::atom("expr"), body, info]));
    }
    Ok(Sexp::List(items))
}
