//! The second pass: from `ir` to the S-expressions that `Diva/Frontend/Sexp.lean` reads,
//! written as the C frontend writes them:
//!
//! - `x = e` is `let x = e in ...`.
//! - The code after a statement that changes locals or jumps is a join point `%join`.
//! - A loop is a `let rec %loop`. `break` calls the code after it, `continue` calls `%loop`.
//! - A `match` tests its arms in order, with `ctorCase` for the variants of an enum.
//! - Each integer operation is followed by its `overflow` check.
//! - The body of `main` is the program, after the functions. Each function comes after
//!   the functions that it calls.

use std::collections::HashMap;

use proc_macro2::Span;

use crate::ir::{
    Arith, Arm, Block, Clause, Cmp, Contract, Ctor, Expr, File, FileError, FnId, Function, Kind, LocalId, Loop,
    Pattern, Result, Stmt, Term, holds_array, unsupported,
};
use crate::sexp::{At, Sexp};
use crate::types::{IntTy, Ty};

/// The bytes of `span` in its file.
fn bytes(span: Span) -> At {
    let r = span.byte_range();
    (r.start, r.end)
}

/// `(KIND START STOP args...)`
fn node(kind: &'static str, at: At, args: Vec<Sexp>) -> Sexp {
    Sexp::Node { kind, at, args }
}

/// `(KIND args...)`
fn list(kind: &str, args: impl IntoIterator<Item = Sexp>) -> Sexp {
    Sexp::List(std::iter::once(Sexp::atom(kind)).chain(args).collect())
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

fn int(at: At, n: impl ToString) -> Sexp {
    node("int", at, vec![Sexp::atom(n)])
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

/// `f a b` for the arguments `args`.
fn apps(at: At, f: Sexp, args: impl IntoIterator<Item = Sexp>) -> Sexp {
    args.into_iter().fold(f, |f, a| app(at, f, a))
}

/// `f x y` for the names `xs`, or `f ()` without names.
fn call(at: At, f: &str, xs: &[String]) -> Sexp {
    if xs.is_empty() {
        return app(at, var(at, f), unit(at));
    }
    apps(at, var(at, f), xs.iter().map(|x| var(at, x)))
}

/// `fun x -> fun y -> b` for the names `xs`, or `fun _ -> b` without names.
fn lams(at: At, xs: &[String], b: Sexp) -> Sexp {
    if xs.is_empty() {
        return lam(at, "_", b);
    }
    xs.iter().rev().fold(b, |b, x| lam(at, x, b))
}

/// `let rec f x y = b in e` for the names `xs`, or `let rec f _ = b in e` without names.
fn letrec(at: At, f: &str, xs: &[String], b: Sexp, e: Sexp) -> Sexp {
    let (x, ys) = match xs.split_first() {
        Some((x, ys)) => (x.as_str(), ys),
        None => ("_", &[][..]),
    };
    let b = ys.iter().rev().fold(b, |b, y| lam(at, y, b));
    node("letrec", at, vec![Sexp::str(f), Sexp::str(x), b, e])
}

fn binop(at: At, op: &'static str, a: Sexp, b: Sexp) -> Sexp {
    node("binop", at, vec![Sexp::atom(op), a, b])
}

/// The value of `e`, if it is an integer literal.
fn literal(e: &Expr) -> Option<u128> {
    match &e.kind {
        Kind::Int(v) => v.parse().ok(),
        _ => None,
    }
}

fn arith_name(op: Arith) -> &'static str {
    match op {
        Arith::Add => "add",
        Arith::Sub => "sub",
        Arith::Mul => "mul",
        Arith::Div => "div",
        Arith::Rem => "mod",
        Arith::BitAnd => "band",
        Arith::BitOr => "bor",
        Arith::BitXor => "bxor",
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

/// The name of the result in a contract. It can't be a name of the program.
const RESULT: &str = "%result";

/// The codes of the `char`s, from `0` to `char::MAX`.
fn char_range() -> Sexp {
    list("range", [Sexp::atom(0), Sexp::atom(u32::from(char::MAX))])
}

/// `usize`, the type of an index.
fn usize() -> Sexp {
    list("machine", [Sexp::atom(64), Sexp::atom("unsigned")])
}

/// The type `t`, for type hints and `prove`: an integer type is a machine type, a struct or
/// a tuple is the record of the types of its parts, and an enum is the variant type of its
/// variants.
fn type_sexp(file: &File, t: &Ty) -> Sexp {
    match t {
        Ty::Int(t) if t.signed => list("machine", [Sexp::atom(t.bits)]),
        Ty::Int(t) => list("machine", [Sexp::atom(t.bits), Sexp::atom("unsigned")]),
        Ty::Bool => Sexp::atom("bool"),
        Ty::Char => char_range(),
        Ty::Struct(s) => list("record", file.structs[*s].iter().map(|(_, t)| type_sexp(file, &t))),
        Ty::Tuple(ts) => list("record", ts.iter().map(|t| type_sexp(file, t))),
        Ty::Enum(e, args) => variant_type(file, *e, args, type_sexp),
        Ty::Array(t, n) => list("array", [type_sexp(file, t), Sexp::atom(n)]),
        // `(array, offset, length)` and `(array, length)`. The type doesn't say that they are
        // within the length of the array.
        Ty::Slice(t) => list("record", [list("array", [type_sexp(file, t)]), usize(), usize()]),
        Ty::Vec(t) => list("record", [list("array", [type_sexp(file, t)]), usize()]),
        Ty::Unit => Sexp::atom("unit"),
        Ty::Param(_) | Ty::Var(_) => Sexp::atom("any"),
    }
}

/// The type of the enum `e` with the type arguments `args`: `(variant ("C") ("D" T))`, with
/// the type `each(t)` of each field. A variant with several fields holds their record.
fn variant_type(file: &File, e: usize, args: &[Ty], each: fn(&File, &Ty) -> Sexp) -> Sexp {
    let variants = file.enums[e].variants.iter().map(|v| {
        let mut tys: Vec<Sexp> = v.fields.iter().map(|(_, t)| each(file, &t.subst(args))).collect();
        let arg = match tys.len() {
            0 => None,
            1 => tys.pop(),
            _ => Some(list("record", tys)),
        };
        Sexp::List(std::iter::once(Sexp::str(&v.ctor)).chain(arg).collect())
    });
    list("variant", variants)
}

/// The variant `c` with the values `fields`, each with the index of its field: `C ()`
/// without fields, `C v` with one, and `C {v1; v2}` with several.
fn ctor(file: &File, at: At, c: Ctor, fields: Vec<(usize, Sexp)>) -> Sexp {
    let mut fields = fields;
    let v = match fields.len() {
        0 => unit(at),
        1 => fields.pop().expect("one field").1,
        _ => struct_value(at, fields),
    };
    node("ctor", at, vec![Sexp::str(&file.enums[c.enum_].variants[c.variant].ctor), v])
}

/// The struct with the values `fields`, each with its index: the record of the values in
/// the order of the indices. `Point { y: 2, x: 1 }` is `{1; 2}`.
fn struct_value(at: At, fields: Vec<(usize, Sexp)>) -> Sexp {
    let mut fields = fields;
    fields.sort_by_key(|(i, _)| *i);
    node("record", at, fields.into_iter().map(|(_, v)| v).collect())
}

/// The field `i` of the struct `v`.
fn field(at: At, v: Sexp, i: usize) -> Sexp {
    node("field", at, vec![Sexp::atom(i), v])
}

/// The struct `s`, with the field `i` set to `v`.
fn set_field(at: At, s: Sexp, i: usize, v: Sexp) -> Sexp {
    node("setField", at, vec![Sexp::atom(i), s, v])
}

/// What comes after the code of an expression. Its code is small, so it may be copied in
/// each branch.
#[derive(Clone)]
enum Next {
    /// The value of the expression is the result of the function.
    Return,
    /// The value is dropped, then this code runs: `()`, or a call of a join point or a loop.
    Then(Sexp),
    /// The value is named `x`, then this code runs.
    Let(String, Sexp),
}

impl Next {
    /// The code after an expression whose value is `()`.
    fn code(self, at: At) -> Sexp {
        match self {
            Next::Return => unit(at),
            Next::Then(c) => c,
            Next::Let(x, c) => letin(at, &x, unit(at), c),
        }
    }

    /// The code after an expression whose value is `v`.
    fn give(self, at: At, v: Sexp) -> Sexp {
        match self {
            Next::Return => v,
            Next::Then(c) => seq(at, v, c),
            Next::Let(x, c) => letin(at, &x, v, c),
        }
    }
}

/// `e` branches: the code after it would be copied in each branch, so it gets a join point.
fn branches(e: &Expr) -> bool {
    if !e.effects {
        return false;
    }
    match &e.kind {
        Kind::If(..) | Kind::Match(..) | Kind::While(..) | Kind::For { .. } => true,
        Kind::Copy(e, _) => branches(e),
        // the code after a block follows its value, or its last statement
        Kind::Block(b) => match (&b.value, b.stmts.last()) {
            (Some(v), _) => branches(v),
            (None, Some(Stmt::Expr(s))) => branches(s),
            _ => false,
        },
        _ => false,
    }
}

/// Where `break` and `continue` go in the innermost loop.
struct Jumps {
    brk: Sexp,
    cont: Sexp,
}

/// The code of one function, and what it records for `info`.
struct Emit<'a> {
    file: &'a File,
    f: &'a Function,
    /// `f` is `main`, where `std::process::exit` may be.
    main: bool,
    /// The byte where the file of `f` starts, in the text of all the files.
    base: usize,
    /// The name of each local in the code (`fresh`).
    names: Vec<String>,
    /// How many times `fresh` gave each name.
    used: HashMap<String, usize>,
    /// The `break` and `continue` of the loops around the code.
    jumps: Vec<Jumps>,
    joins: Vec<String>,
    /// The name of each function `%loop`, with the types of its parameters.
    loops: Vec<(String, Vec<Ty>)>,
    invariants: Vec<(String, Vec<Sexp>)>,
    /// Where the code of the body of each loop without `invariant!` starts.
    bare_loops: Vec<usize>,
}

impl<'a> Emit<'a> {
    fn new(file: &'a File, f: &'a Function, main: bool) -> Emit<'a> {
        let mut e = Emit {
            file,
            f,
            main,
            base: file.bases[f.file],
            names: Vec::new(),
            used: HashMap::new(),
            jumps: Vec::new(),
            joins: Vec::new(),
            loops: Vec::new(),
            invariants: Vec::new(),
            bare_loops: Vec::new(),
        };
        for l in &f.locals {
            let x = if l.name == "_" { "_".to_string() } else { e.fresh(&l.name) };
            e.names.push(x);
        }
        e
    }

    /// The bytes of `span` in the text of all the files.
    fn at(&self, span: Span) -> At {
        let (start, stop) = bytes(span);
        (self.base + start, self.base + stop)
    }

    /// The name `x` the first time, then `x%2`, `x%3`, ...: `Resolve.display` shows each
    /// one as `x`.
    fn fresh(&mut self, x: &str) -> String {
        let n = self.used.entry(x.to_string()).or_insert(0);
        *n += 1;
        if *n == 1 { x.to_string() } else { format!("{x}%{n}") }
    }

    fn name(&self, x: LocalId) -> String {
        self.names[x].clone()
    }

    fn names(&self, xs: impl IntoIterator<Item = LocalId>) -> Vec<String> {
        xs.into_iter().map(|x| self.name(x)).collect()
    }

    /// `t` with its variables replaced: an integer literal that nothing else gives a type is
    /// an `i32`.
    fn resolved(&self, t: &Ty) -> Ty {
        self.f.types.deep(t)
    }

    /// `a op b`, then the check that its result fits in the integer type `t`.
    fn arith(&mut self, at: At, op: Arith, t: &Ty, a: Sexp, b: Sexp) -> Sexp {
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
        let (x, y) = (self.fresh("%a"), self.fresh("%b"));
        let check = overflow(binop(at, "div", var(at, &x), var(at, &y)));
        let rem = binop(at, "mod", var(at, &x), var(at, &y));
        letin(at, &x, a, letin(at, &y, b, seq(at, check, rem)))
    }

    /// `v as to`, where `v` has the type `from`. A `bool` gives `0` or `1`. An integer that
    /// doesn't fit in `to` wraps modulo `2^bits`, as in Rust. With `--conversion-check`, it
    /// fails instead.
    fn cast(&mut self, at: At, span: Span, from: &Ty, to: IntTy, v: Sexp) -> Result<Sexp> {
        let from = match self.resolved(from) {
            Ty::Bool => return Ok(ite(at, v, int(at, 1), int(at, 0))),
            Ty::Int(from) => from,
            // a `char` is its code, which fits in a `u32`
            Ty::Char => IntTy { bits: 32, signed: false },
            _ => return unsupported(span, "casts of a value that isn't an integer or a `bool` (for now)"),
        };
        // every value of `from` fits in `to`
        if to.min() <= from.min() && from.max() <= to.max() {
            return Ok(v);
        }
        if self.file.conversion_check {
            let mut args = vec![Sexp::atom(to.bits)];
            if !to.signed {
                args.push(Sexp::atom("unsigned"));
            }
            args.push(v);
            return Ok(node("overflow", at, args));
        }
        // which of the steps of `wrap` the values of `from` need
        let in_range = from.min() >= 0 && (to.bits == 128 || from.max() < 1u128 << to.bits);
        let above = to.bits >= 127 || from.min() >= -(1i128 << to.bits);
        Ok(self.wrap(at, to, v, in_range, above))
    }

    /// `a op b` modulo `2^bits`, as a value of `t`: `a.wrapping_add(b)`, ... `op` is `+`,
    /// `-` or `*`. A sum or a difference of two values of `t` is at least `-2^bits`.
    fn wrapping(&mut self, at: At, op: Arith, t: IntTy, a: Sexp, b: Sexp) -> Sexp {
        let above = !matches!(op, Arith::Mul);
        self.wrap(at, t, binop(at, arith_name(op), a, b), false, above)
    }

    /// `v` fits in the integer type `t`: `min <= v && v <= max`.
    fn fits(&mut self, at: At, t: &Ty, v: Sexp) -> Sexp {
        let t = self.f.types.int(t).expect("`lower` gives an integer type to `checked_*`");
        let x = self.fresh("%v");
        let lo = binop(at, "le", node("int", at, vec![Sexp::atom(t.min())]), var(at, &x));
        let hi = binop(at, "le", var(at, &x), node("int", at, vec![Sexp::atom(t.max())]));
        letin(at, &x, v, ite(at, lo, hi, bool_(at, false)))
    }

    /// `!a` on the integer type `t`: `-1 - a`, or `max - a` if `t` is unsigned. It never
    /// overflows.
    fn bit_not(&mut self, at: At, t: &Ty, a: Sexp) -> Sexp {
        let t = self.f.types.int(t).expect("`lower` gives an integer type to `!` on integers");
        let all = if t.signed { "-1".to_string() } else { t.max().to_string() };
        binop(at, "sub", node("int", at, vec![Sexp::atom(&all)]), a)
    }

    /// `a << k` (`left`) or `a >> k` on the integer type `t`. As in Rust, `k` must be from
    /// `0` to the number of bits of `t` minus 1: else it panics, so it fails. The bits
    /// shifted out of `a << k` are lost. `a >> k` rounds down. `lit`: `k`, if it is a literal.
    fn shift(&mut self, at: At, left: bool, t: &Ty, a: Sexp, k: Sexp, lit: Option<u128>) -> Sexp {
        let t = self.f.types.int(t).expect("`lower` gives an integer type to a shift");
        let op = |s: &mut Self, k| {
            if left {
                s.wrap(at, t, binop(at, "shl", a, k), false, false)
            } else {
                binop(at, "shr", a, k)
            }
        };
        match lit {
            Some(n) if n < t.bits as u128 => op(self, k),
            Some(_) => seq(at, node("assert", at, vec![bool_(at, false)]), int(at, 0)),
            None => {
                // a negative `k` fails in the core
                let x = self.fresh("%k");
                let below = binop(at, "lt", var(at, &x), node("int", at, vec![Sexp::atom(t.bits)]));
                let r = op(self, var(at, &x));
                letin(at, &x, k, seq(at, node("assert", at, vec![below]), r))
            }
        }
    }

    /// A value of type `t` holds an array. With `vecs`, a `Vec` counts too.
    fn holds(&self, t: &Ty, vecs: bool) -> bool {
        holds_array(t, &self.file.structs, &self.file.enums, vecs)
    }

    /// `e`, of type `t`, holds only new arrays: it is a copy, or a literal whose parts are new
    /// or hold no array. A copy of it would change nothing.
    fn new_value(&self, e: &Expr, t: &Ty) -> bool {
        if !self.holds(t, false) {
            return true;
        }
        let file = self.file;
        match (&e.kind, t) {
            (Kind::Copy(..) | Kind::Clone(..) | Kind::Repeat(..), _) => true,
            (Kind::Array(es), Ty::Array(u, _)) => es.iter().all(|e| self.new_value(e, u)),
            (Kind::Struct(fs), Ty::Struct(s)) => fs.iter().all(|(i, e)| self.new_value(e, &file.structs[*s][*i].1)),
            (Kind::Struct(fs), Ty::Tuple(ts)) => fs.iter().all(|(i, e)| self.new_value(e, &ts[*i])),
            (Kind::Ctor(c, fs), Ty::Enum(_, args)) => {
                let fields = &file.enums[c.enum_].variants[c.variant].fields;
                fs.iter().all(|(i, e)| self.new_value(e, &fields[*i].1.subst(args)))
            }
            _ => false,
        }
    }

    /// The copy of the value `v` of type `t`: each array in it is a new array, with copies of
    /// the elements. With `vecs`, each `Vec` too, as `clone` does. Else a `Vec` is moved.
    fn copy(&mut self, at: At, t: &Ty, v: Sexp, vecs: bool) -> Sexp {
        if !self.holds(t, vecs) {
            return v;
        }
        let c = self.fresh("%c");
        let cv = || var(at, &c);
        let file = self.file;
        let code = match t {
            Ty::Array(u, n) => {
                let first = if *n == 0 { unit(at) } else { node("get", at, vec![cv(), int(at, 0)]) };
                self.copy_array(at, u, cv(), int(at, n), first, vecs)
            }
            // the elements of a `Vec` up to its length, then that length
            Ty::Vec(u) => {
                let z = self.zero(at, u);
                let a = self.copy_array(at, u, field(at, cv(), 0), field(at, cv(), 1), z, vecs);
                struct_value(at, vec![(0, a), (1, field(at, cv(), 1))])
            }
            Ty::Struct(s) => {
                let fields = file.structs[*s].iter().enumerate();
                struct_value(at, fields.map(|(i, (_, u))| (i, self.copy(at, u, field(at, cv(), i), vecs))).collect())
            }
            Ty::Tuple(ts) => {
                struct_value(at, ts.iter().enumerate().map(|(i, u)| (i, self.copy(at, u, field(at, cv(), i), vecs))).collect())
            }
            // a test of each variant that holds an array. The others stay as they are.
            Ty::Enum(e, args) => {
                let mut code = cv();
                for v in file.enums[*e].variants.iter().rev() {
                    let tys: Vec<Ty> = v.fields.iter().map(|(_, u)| u.subst(args)).collect();
                    if !tys.iter().any(|u| self.holds(u, vecs)) {
                        continue;
                    }
                    let p = self.fresh("%p");
                    let inner = match tys.as_slice() {
                        [u] => self.copy(at, u, var(at, &p), vecs),
                        _ => struct_value(at, tys.iter().enumerate().map(|(i, u)| (i, self.copy(at, u, field(at, var(at, &p), i), vecs))).collect()),
                    };
                    let new = node("ctor", at, vec![Sexp::str(&v.ctor), inner]);
                    code = node("ctorCase", at, vec![cv(), Sexp::str(&v.ctor), Sexp::str(&p), new, code]);
                }
                code
            }
            _ => unreachable!("only these types hold arrays"),
        };
        letin(at, &c, v, code)
    }

    /// A copy of the array `a`, of length `n`, whose elements have the type `u` (`copy`). `a`
    /// is a name or a field of one. The copy starts with `first` in each cell.
    fn copy_array(&mut self, at: At, u: &Ty, a: Sexp, n: Sexp, first: Sexp, vecs: bool) -> Sexp {
        let (b, j) = (self.fresh("%b"), self.fresh("%j"));
        let elem = self.copy(at, u, node("get", at, vec![a, var(at, &j)]), vecs);
        let set = node("set", at, vec![var(at, &b), var(at, &j), elem]);
        let fill = self.times(at, n.clone(), &j, set, var(at, &b));
        letin(at, &b, node("alloc", at, vec![n, first]), fill)
    }

    /// The code of `body` for each `j` from `0` to `n - 1`, then of `after`. `n` goes to a local
    /// `%l`, so that the analysis narrows `j` by `j < %l`.
    fn times(&mut self, at: At, n: Sexp, j: &str, body: Sexp, after: Sexp) -> Sexp {
        let (l, lp) = (self.fresh("%l"), self.fresh("%each"));
        let next = app(at, var(at, &lp), binop(at, "add", var(at, j), int(at, 1)));
        let step = ite(at, binop(at, "lt", var(at, j), var(at, &l)), seq(at, body, next), unit(at));
        let start = seq(at, app(at, var(at, &lp), int(at, 0)), after);
        letin(at, &l, n, node("letrec", at, vec![Sexp::str(&lp), Sexp::str(j), step, start]))
    }

    fn array(&mut self, at: At, vs: Vec<Sexp>) -> Sexp {
        let n = vs.len();
        let mut vs = vs.into_iter();
        let Some(first) = vs.next() else { return node("alloc", at, vec![int(at, 0), unit(at)]) };
        let a = self.fresh("%a");
        let mut sets = Vec::new();
        for (i, v) in vs.enumerate() {
            sets.push(node("set", at, vec![var(at, &a), int(at, i + 1), v]));
        }
        let code = sets.into_iter().rev().fold(var(at, &a), |code, s| seq(at, s, code));
        letin(at, &a, node("alloc", at, vec![int(at, n), first]), code)
    }


    /// `[v; n]`, with elements of type `t`: if they hold an array or a `Vec`, each one is its
    /// own copy, as `vec![v; n]` clones `v`.
    fn repeat(&mut self, at: At, v: Sexp, n: Sexp, t: &Ty) -> Sexp {
        if !self.holds(t, true) {
            return node("alloc", at, vec![n, v]);
        }
        let (x, a, j) = (self.fresh("%v"), self.fresh("%a"), self.fresh("%j"));
        let elem = self.copy(at, t, var(at, &x), true);
        let fill = self.times(at, node("len", at, vec![var(at, &a)]), &j, node("set", at, vec![var(at, &a), var(at, &j), elem]), var(at, &a));
        letin(at, &x, v, letin(at, &a, node("alloc", at, vec![n, var(at, &x)]), fill))
    }

    /// Any value of type `t` (`Kind::Zero`).
    fn zero(&mut self, at: At, t: &Ty) -> Sexp {
        let file = self.file;
        match t {
            Ty::Int(_) | Ty::Char => int(at, 0),
            Ty::Bool => bool_(at, false),
            Ty::Struct(s) => struct_value(at, file.structs[*s].iter().enumerate().map(|(i, (_, u))| (i, self.zero(at, u))).collect()),
            Ty::Tuple(ts) => struct_value(at, ts.iter().enumerate().map(|(i, u)| (i, self.zero(at, u))).collect()),
            Ty::Array(u, n) => {
                let z = self.zero(at, u);
                self.repeat(at, z, int(at, n), u)
            }
            Ty::Slice(u) | Ty::Vec(u) => {
                let z = self.zero(at, u);
                let mut parts = vec![(0, node("alloc", at, vec![int(at, 0), z])), (1, int(at, 0))];
                if let Ty::Slice(_) = t {
                    parts.push((2, int(at, 0)));
                }
                struct_value(at, parts)
            }
            // the first variant
            Ty::Enum(e, args) => {
                let v = &file.enums[*e].variants[0];
                let fields = v.fields.iter().enumerate().map(|(i, (_, u))| (i, self.zero(at, &u.subst(args)))).collect();
                ctor(file, at, Ctor { enum_: *e, variant: 0 }, fields)
            }
            Ty::Unit | Ty::Param(_) | Ty::Var(_) => unit(at),
        }
    }

    /// `Kind::Push`: `v` is `{array; length}`. When the array is full, the new one has the
    /// length `2n + 1`, the `n` elements of the old one, then `x`.
    fn push(&mut self, at: At, v: Sexp, x: Sexp) -> Sexp {
        let (w, y, c, n) = (self.fresh("%v"), self.fresh("%x"), self.fresh("%c"), self.fresh("%n"));
        let (b, j, l) = (self.fresh("%b"), self.fresh("%j"), self.fresh("%l"));
        let (cv, nv, lv) = (|| var(at, &c), || var(at, &n), || var(at, &l));
        let set = node("set", at, vec![cv(), nv(), var(at, &y)]);
        let size = binop(at, "add", binop(at, "add", lv(), lv()), int(at, 1));
        let copy = node("set", at, vec![var(at, &b), var(at, &j), node("get", at, vec![cv(), var(at, &j)])]);
        let fill = self.times(at, lv(), &j, copy, var(at, &b));
        let grow = letin(at, &l, node("len", at, vec![cv()]), letin(at, &b, node("alloc", at, vec![size, var(at, &y)]), fill));
        let array = ite(at, binop(at, "lt", nv(), node("len", at, vec![cv()])), seq(at, set, cv()), grow);
        let new = struct_value(at, vec![(0, array), (1, binop(at, "add", nv(), int(at, 1)))]);
        let parts = letin(at, &c, field(at, var(at, &w), 0), letin(at, &n, field(at, var(at, &w), 1), new));
        letin(at, &w, v, letin(at, &y, x, parts))
    }

    /// `a[i] = v`, then `a[i] op= v` with `op`. `v` comes first, as in Rust: then `a`, `i`
    /// and the bounds check.
    fn set_index(&mut self, at: At, op: Option<(Arith, &Ty)>, a: Sexp, i: Sexp, v: Sexp) -> Sexp {
        let (x, y, k) = (self.fresh("%v"), self.fresh("%a"), self.fresh("%i"));
        let new = match op {
            Some((op, t)) => {
                let old = node("get", at, vec![var(at, &y), var(at, &k)]);
                self.arith(at, op, t, old, var(at, &x))
            }
            None => var(at, &x),
        };
        let set = node("set", at, vec![var(at, &y), var(at, &k), new]);
        letin(at, &x, v, letin(at, &y, a, letin(at, &k, i, set)))
    }

    /// `v` modulo `2^bits`, as a value of `to`. `in_range`: `v` is already from `0` to
    /// `2^bits - 1`. `above`: `v` is at least `-2^bits`.
    fn wrap(&mut self, at: At, to: IntTy, v: Sexp, in_range: bool, above: bool) -> Sexp {
        // `m` is `2^bits`, and `u` is `v` modulo `m`, from `0` to `m - 1`
        let m = if to.bits == 128 { "340282366920938463463374607431768211456".to_string() } else { (1u128 << to.bits).to_string() };
        let m = || node("int", at, vec![Sexp::atom(&m)]);
        let u = if in_range {
            v
        } else {
            // `mod` has the sign of `v`, so `(v mod m) + m` is from `1` to `2m - 1`. Without
            // the first `mod` when `v` is at least `-m`.
            let v = if above { v } else { binop(at, "mod", v, m()) };
            binop(at, "mod", binop(at, "add", v, m()), m())
        };
        if !to.signed {
            return u;
        }
        // `let %c = u in if %c <= max then %c else %c - m`
        let c = self.fresh("%c");
        let max = node("int", at, vec![Sexp::atom(to.max())]);
        let small = binop(at, "le", var(at, &c), max);
        let big = binop(at, "sub", var(at, &c), m());
        letin(at, &c, u, ite(at, small, var(at, &c), big))
    }

    /// The code of `e`, which has no assignment, no jump and no loop: its value.
    fn direct(&mut self, e: &Expr) -> Result<Sexp> {
        if e.effects {
            return unsupported(e.span, "an assignment, a jump or a loop inside this expression (for now)");
        }
        let at = self.at(e.span);
        Ok(match &e.kind {
            Kind::Int(n) => node("int", at, vec![Sexp::atom(n)]),
            Kind::Bool(b) => bool_(at, *b),
            Kind::Unit => unit(at),
            Kind::Local(x) => var(at, &self.name(*x)),
            Kind::Arith(op, a, b, t) => {
                let (a, b) = (self.direct(a)?, self.direct(b)?);
                self.arith(at, *op, t, a, b)
            }
            Kind::Cmp(op, a, b) => binop(at, cmp_name(*op), self.direct(a)?, self.direct(b)?),
            Kind::Call(f, args) => {
                let f = var(at, &self.file.functions[*f].name);
                if args.is_empty() {
                    app(at, f, unit(at))
                } else {
                    let args = args.iter().map(|a| self.direct(a)).collect::<Result<Vec<_>>>()?;
                    apps(at, f, args)
                }
            }
            Kind::Struct(fields) => {
                let vs = fields.iter().map(|(i, e)| Ok((*i, self.direct(e)?))).collect::<Result<Vec<_>>>()?;
                struct_value(at, vs)
            }
            Kind::Ctor(c, fields) => {
                let vs = fields.iter().map(|(i, e)| Ok((*i, self.direct(e)?))).collect::<Result<Vec<_>>>()?;
                ctor(self.file, at, *c, vs)
            }
            Kind::Match(s, arms) => {
                let v = self.direct(s)?;
                self.match_on(at, s, v, arms, &mut |me, e| me.direct(e))?
            }
            Kind::Field(e, i) => field(at, self.direct(e)?, *i),
            Kind::Array(es) => {
                let vs = es.iter().map(|e| self.direct(e)).collect::<Result<Vec<_>>>()?;
                self.array(at, vs)
            }
            Kind::Repeat(v, n, t) => {
                let (v, n, t) = (self.direct(v)?, self.direct(n)?, self.resolved(t));
                self.repeat(at, v, n, &t)
            }
            Kind::Zero(t) => {
                let t = self.resolved(t);
                self.zero(at, &t)
            }
            Kind::Push(v, x) => {
                let (v, x) = (self.direct(v)?, self.direct(x)?);
                self.push(at, v, x)
            }
            Kind::Clone(v, t) => {
                let (v, t) = (self.direct(v)?, self.resolved(t));
                self.copy(at, &t, v, true)
            }
            Kind::Index(a, i) => node("get", at, vec![self.direct(a)?, self.direct(i)?]),
            Kind::Len(a) => node("len", at, vec![self.direct(a)?]),
            Kind::Copy(v, t) => {
                let t = self.resolved(t);
                let code = self.direct(v)?;
                if self.new_value(v, &t) { code } else { self.copy(at, &t, code, false) }
            }
            Kind::SetField(s, i, v) => set_field(at, self.direct(s)?, *i, self.direct(v)?),
            Kind::Cast(c, from, to) => {
                let v = self.direct(c)?;
                self.cast(at, e.span, from, *to, v)?
            }
            Kind::Exact(op, a, b) => {
                let (a, b) = (self.direct(a)?, self.direct(b)?);
                binop(at, arith_name(*op), a, b)
            }
            Kind::Fits(a, t) => {
                let a = self.direct(a)?;
                self.fits(at, t, a)
            }
            Kind::Wrapping(op, a, b, t) => {
                let (a, b) = (self.direct(a)?, self.direct(b)?);
                self.wrapping(at, *op, *t, a, b)
            }
            Kind::BitNot(a, t) => {
                let a = self.direct(a)?;
                self.bit_not(at, t, a)
            }
            Kind::Shift { left, e, k, t } => {
                let (a, lit) = (self.direct(e)?, literal(k));
                let k = self.direct(k)?;
                self.shift(at, *left, t, a, k, lit)
            }
            Kind::Assert(c) => node("assert", at, vec![self.direct(c)?]),
            Kind::If(c, t, f) => {
                let c = self.direct(c)?;
                let t = self.direct_block(t)?;
                let f = match f {
                    Some(f) => self.direct(f)?,
                    None => unit(at),
                };
                ite(at, c, t, f)
            }
            Kind::Block(b) => self.direct_block(b)?,
            _ => unreachable!("an expression without effects"),
        })
    }

    /// The code of `match s { arms }`, where `v` is the code of the value of `s`. `body`
    /// gives the code of the body of an arm. A local `s` is tested as it is, else its value
    /// gets a name.
    fn match_on<B>(&mut self, at: At, s: &Expr, v: Sexp, arms: &[Arm], body: &mut B) -> Result<Sexp>
    where
        B: FnMut(&mut Self, &Expr) -> Result<Sexp>,
    {
        if let Kind::Local(y) = &s.kind {
            let y = self.name(*y);
            return self.arms(at, &y, arms, body);
        }
        let x = self.fresh("%m");
        let code = self.arms(at, &x, arms, body)?;
        Ok(letin(at, &x, v, code))
    }

    /// The code of `arms` on the local `x`: the first arm that matches runs. Code reached from
    /// several places (the next arms, or the body after `|`) is a join point `%join`.
    fn arms<B>(&mut self, at: At, x: &str, arms: &[Arm], body: &mut B) -> Result<Sexp>
    where
        B: FnMut(&mut Self, &Expr) -> Result<Sexp>,
    {
        let Some((arm, rest)) = arms.split_first() else {
            return Ok(node("assert", at, vec![bool_(at, false)]));
        };
        let mut defs = Vec::new();
        let mut fail = self.arms(at, x, rest, body)?;
        if !rest.is_empty() && arm.pat.tests() + usize::from(arm.guard.is_some()) > 1 {
            let k = self.fresh("%join");
            self.joins.push(k.clone());
            defs.push((k.clone(), std::mem::replace(&mut fail, call(at, &k, &[]))));
        }
        let mut success = body(self, &arm.body)?;
        if let Some(g) = &arm.guard {
            success = ite(at, self.direct(g)?, success, fail.clone());
        }
        let mut names = Vec::new();
        arm.pat.names(&mut |y| names.push(y));
        if arm.pat.matches() > 1 && names.is_empty() {
            let k = self.fresh("%join");
            self.joins.push(k.clone());
            defs.push((k.clone(), std::mem::replace(&mut success, call(at, &k, &[]))));
        }
        let mut code = self.test(at, x, &arm.pat, success, &fail)?;
        for (k, def) in defs.into_iter().rev() {
            code = letin(at, &k, lams(at, &[], def), code);
        }
        Ok(code)
    }

    /// The test of the pattern `p` on the value of the local `x`: `success` if it matches,
    /// with the names of `p` defined, else `fail`.
    fn test(&mut self, at: At, x: &str, p: &Pattern, success: Sexp, fail: &Sexp) -> Result<Sexp> {
        Ok(match p {
            Pattern::Any => success,
            Pattern::Bind(y) => letin(at, &self.name(*y), var(at, x), success),
            Pattern::Lit(e) => ite(at, binop(at, "eq", var(at, x), self.direct(e)?), success, fail.clone()),
            Pattern::Or(ps) => {
                let mut code = fail.clone();
                for q in ps.iter().rev() {
                    code = self.test(at, x, q, success.clone(), &code)?;
                }
                code
            }
            Pattern::Ctor(c, ps) => {
                let name = self.file.enums[c.enum_].variants[c.variant].ctor.clone();
                // the name of the value of the field, or of the record of the fields: the
                // name of the pattern if it is a name
                let named = |me: &Self, q: &Pattern| match q {
                    Pattern::Bind(y) => Some(me.name(*y)),
                    _ => None,
                };
                let (y, inner) = match ps.as_slice() {
                    [] => ("_".to_string(), success),
                    [Pattern::Any] => ("_".to_string(), success),
                    [q] => match named(self, q) {
                        Some(y) => (y, success),
                        None => {
                            let y = self.fresh("%p");
                            let inner = self.test(at, &y, q, success, fail)?;
                            (y, inner)
                        }
                    },
                    _ => {
                        let y = self.fresh("%p");
                        let inner = self.parts(at, &y, ps, success, fail)?;
                        (y, inner)
                    }
                };
                node("ctorCase", at, vec![var(at, x), Sexp::str(&name), Sexp::str(&y), inner, fail.clone()])
            }
            Pattern::Tuple(ps) => self.parts(at, x, ps, success, fail)?,
        })
    }

    /// The tests of the patterns `ps` on the fields of the record `x`: the fields of a
    /// variant, or the components of a tuple. A field gets a name, unless its pattern is
    /// `_`: the name of its pattern, if it is a name, else a new name `%p`.
    fn parts(&mut self, at: At, x: &str, ps: &[Pattern], success: Sexp, fail: &Sexp) -> Result<Sexp> {
        let names: Vec<Option<(String, bool)>> = ps
            .iter()
            .map(|q| match q {
                Pattern::Any => None,
                Pattern::Bind(y) => Some((self.name(*y), true)),
                _ => Some((self.fresh("%p"), false)),
            })
            .collect();
        let mut code = success;
        for (i, (q, f)) in ps.iter().zip(&names).enumerate().rev() {
            let Some((f, bound)) = f else { continue };
            if !bound {
                code = self.test(at, f, q, code, fail)?;
            }
            code = letin(at, f, field(at, var(at, x), i), code);
        }
        Ok(code)
    }

    /// The code of the block `b`, which has no assignment, no jump and no loop.
    fn direct_block(&mut self, b: &Block) -> Result<Sexp> {
        let mut code = match &b.value {
            Some(v) => self.direct(v)?,
            None => unit(self.at(b.span)),
        };
        for s in b.stmts.iter().rev() {
            code = match s {
                Stmt::Let { span, local, value } => {
                    letin(self.at(*span), &self.name(*local), self.direct(value)?, code)
                }
                Stmt::Expr(e) => seq(self.at(e.span), self.direct(e)?, code),
            };
        }
        Ok(code)
    }

    /// The code of `e`, then `next` with its value.
    fn exec(&mut self, e: &Expr, next: Next) -> Result<Sexp> {
        let at = self.at(e.span);
        if !e.effects {
            let v = self.direct(e)?;
            return Ok(next.give(at, v));
        }
        Ok(match &e.kind {
            Kind::Assign(x, v) => {
                let x = self.name(*x);
                self.operands(at, &[v], |_, v| Ok(letin(at, &x, v[0].clone(), next.code(at))))?
            }
            Kind::Update(op, x, v, t) => {
                // `x += v`: `x` is read after `v`, as in Rust
                let x = self.name(*x);
                self.operands(at, &[v], |s, v| {
                    let new = s.arith(at, *op, t, var(at, &x), v[0].clone());
                    Ok(letin(at, &x, new, next.code(at)))
                })?
            }
            Kind::Arith(op, a, b, t) => self.operands(at, &[a, b], |s, v| {
                let r = s.arith(at, *op, t, v[0].clone(), v[1].clone());
                Ok(next.give(at, r))
            })?,
            Kind::Cmp(op, a, b) => self.operands(at, &[a, b], |_, v| {
                Ok(next.give(at, binop(at, cmp_name(*op), v[0].clone(), v[1].clone())))
            })?,
            Kind::Call(f, args) => {
                let f = var(at, &self.file.functions[*f].name);
                let args: Vec<&Expr> = args.iter().collect();
                self.operands(at, &args, |_, v| Ok(next.give(at, apps(at, f, v))))?
            }
            Kind::Assert(c) => self.operands(at, &[c], |_, v| Ok(next.give(at, node("assert", at, v))))?,
            Kind::Struct(fields) => {
                let es: Vec<&Expr> = fields.iter().map(|(_, e)| e).collect();
                let indices: Vec<usize> = fields.iter().map(|(i, _)| *i).collect();
                self.operands(at, &es, |_, v| Ok(next.give(at, struct_value(at, indices.into_iter().zip(v).collect()))))?
            }
            Kind::Ctor(c, fields) => {
                let es: Vec<&Expr> = fields.iter().map(|(_, e)| e).collect();
                let indices: Vec<usize> = fields.iter().map(|(i, _)| *i).collect();
                self.operands(at, &es, |s, v| Ok(next.give(at, ctor(s.file, at, *c, indices.into_iter().zip(v).collect()))))?
            }
            Kind::Match(m, arms) => self.operands(at, &[m], |s, v| {
                s.match_on(at, m, v[0].clone(), arms, &mut |s, e| s.exec(e, next.clone()))
            })?,
            Kind::Field(e, i) => self.operands(at, &[e], |_, v| Ok(next.give(at, field(at, v[0].clone(), *i))))?,
            Kind::Array(es) => {
                let es: Vec<&Expr> = es.iter().collect();
                self.operands(at, &es, |s, v| {
                    let r = s.array(at, v);
                    Ok(next.give(at, r))
                })?
            }
            Kind::Repeat(v, n, t) => {
                let t = self.resolved(t);
                self.operands(at, &[v, n], |s, v| {
                    let r = s.repeat(at, v[0].clone(), v[1].clone(), &t);
                    Ok(next.give(at, r))
                })?
            }
            Kind::Zero(t) => {
                let t = self.resolved(t);
                let r = self.zero(at, &t);
                next.give(at, r)
            }
            Kind::Push(a, x) => self.operands(at, &[a, x], |s, v| {
                let r = s.push(at, v[0].clone(), v[1].clone());
                Ok(next.give(at, r))
            })?,
            Kind::Clone(v, t) => {
                let t = self.resolved(t);
                self.operands(at, &[v], |s, w| {
                    let r = s.copy(at, &t, w[0].clone(), true);
                    Ok(next.give(at, r))
                })?
            }
            Kind::Index(a, i) => {
                self.operands(at, &[a, i], |_, v| Ok(next.give(at, node("get", at, v))))?
            }
            Kind::Len(a) => self.operands(at, &[a], |_, v| Ok(next.give(at, node("len", at, v))))?,
            Kind::SetIndex(a, i, v) => self.operands(at, &[v, a, i], |s, w| {
                let r = s.set_index(at, None, w[1].clone(), w[2].clone(), w[0].clone());
                Ok(next.give(at, r))
            })?,
            Kind::UpdateIndex(op, a, i, v, t) => self.operands(at, &[v, a, i], |s, w| {
                let r = s.set_index(at, Some((*op, t)), w[1].clone(), w[2].clone(), w[0].clone());
                Ok(next.give(at, r))
            })?,
            Kind::Copy(v, t) => {
                let t = self.resolved(t);
                if self.new_value(v, &t) {
                    return self.exec(v, next);
                }
                self.operands(at, &[v], |s, w| {
                    let r = s.copy(at, &t, w[0].clone(), false);
                    Ok(next.give(at, r))
                })?
            }
            // `v` is computed first, as in Rust
            Kind::SetField(s, i, v) => {
                self.operands(at, &[v, s], |_, w| Ok(next.give(at, set_field(at, w[1].clone(), *i, w[0].clone()))))?
            }
            Kind::Cast(c, from, to) => self.operands(at, &[c], |s, v| {
                let r = s.cast(at, e.span, from, *to, v[0].clone())?;
                Ok(next.give(at, r))
            })?,
            Kind::Exact(op, a, b) => self.operands(at, &[a, b], |_, v| {
                Ok(next.give(at, binop(at, arith_name(*op), v[0].clone(), v[1].clone())))
            })?,
            Kind::Fits(a, t) => self.operands(at, &[a], |s, v| {
                let r = s.fits(at, t, v[0].clone());
                Ok(next.give(at, r))
            })?,
            Kind::Wrapping(op, a, b, t) => self.operands(at, &[a, b], |s, v| {
                let r = s.wrapping(at, *op, *t, v[0].clone(), v[1].clone());
                Ok(next.give(at, r))
            })?,
            Kind::BitNot(a, t) => self.operands(at, &[a], |s, v| {
                let r = s.bit_not(at, t, v[0].clone());
                Ok(next.give(at, r))
            })?,
            Kind::Shift { left, e: a, k, t } => self.operands(at, &[a, k], |s, v| {
                let r = s.shift(at, *left, t, v[0].clone(), v[1].clone(), literal(k));
                Ok(next.give(at, r))
            })?,
            Kind::Return(v) => match v {
                Some(v) => self.operands(at, &[v], |_, v| Ok(v[0].clone()))?,
                None => unit(at),
            },
            Kind::Exit(v) if self.main => self.operands(at, &[v], |_, v| Ok(v[0].clone()))?,
            Kind::Exit(_) => return unsupported(e.span, "`std::process::exit` outside `main` (for now)"),
            Kind::Break => self.jumps.last().expect("`break` is in a loop").brk.clone(),
            Kind::Continue => self.jumps.last().expect("`continue` is in a loop").cont.clone(),
            Kind::Block(b) => self.block(b, next)?,
            Kind::If(c, t, f) => self.operands(at, &[c], |s, c| {
                let t = s.block(t, next.clone())?;
                let f = match f {
                    Some(f) => s.exec(f, next)?,
                    None => next.code(at),
                };
                Ok(ite(at, c[0].clone(), t, f))
            })?,
            Kind::While(c, l) => self.while_loop(e, c.as_deref(), l, next)?,
            Kind::For { var, start, end, inclusive, body, each } => {
                let range = Range { start, end, inclusive: *inclusive };
                self.for_loop(e, *var, range, body, each.as_ref(), next)?
            }
            _ => unreachable!("an expression with effects"),
        })
    }

    /// The code of the operands `es`, from left to right, then the code that `k` builds
    /// from their values. Without effects in `es`, the values are the operands themselves.
    fn operands<K>(&mut self, at: At, es: &[&Expr], k: K) -> Result<Sexp>
    where
        K: FnOnce(&mut Self, Vec<Sexp>) -> Result<Sexp>,
    {
        if es.iter().all(|e| !e.effects) {
            let vs = es.iter().map(|e| self.direct(e)).collect::<Result<Vec<_>>>()?;
            return k(self, vs);
        }
        let xs: Vec<String> = es.iter().map(|_| self.fresh("%v")).collect();
        let mut code = k(self, xs.iter().map(|x| var(at, x)).collect())?;
        for (e, x) in es.iter().zip(&xs).rev() {
            code = self.bind(e, x, code)?;
        }
        Ok(code)
    }

    /// The code of `e`, then `rest`, with the value of `e` named `x`. If `e` branches,
    /// `rest` is a join point: a function of `x` and of the locals that `e` changes.
    fn bind(&mut self, e: &Expr, x: &str, rest: Sexp) -> Result<Sexp> {
        if !branches(e) {
            return self.exec(e, Next::Let(x.to_string(), rest));
        }
        let at = self.at(e.span);
        let k = self.fresh("%join");
        self.joins.push(k.clone());
        let mut xs = self.names(e.assigned.iter().copied());
        xs.push(x.to_string());
        let code = self.exec(e, Next::Let(x.to_string(), call(at, &k, &xs)))?;
        Ok(letin(at, &k, lams(at, &xs, rest), code))
    }

    /// The code of the block `b`, then `next` with its value.
    fn block(&mut self, b: &Block, next: Next) -> Result<Sexp> {
        self.stmts(b, 0, next)
    }

    /// The code of the statements of `b` from the `i`-th one, then the value of `b`, then
    /// `next`.
    fn stmts(&mut self, b: &Block, i: usize, next: Next) -> Result<Sexp> {
        let Some(s) = b.stmts.get(i) else {
            return match &b.value {
                Some(v) => self.exec(v, next),
                None => Ok(next.code(self.at(b.span))),
            };
        };
        match s {
            Stmt::Let { span, local, value } => {
                let rest = self.stmts(b, i + 1, next)?;
                if value.effects {
                    return self.bind(value, &self.name(*local), rest);
                }
                Ok(letin(self.at(*span), &self.name(*local), self.direct(value)?, rest))
            }
            // the last statement: its value is dropped, and the block gives `()`
            Stmt::Expr(e) if i + 1 == b.stmts.len() && b.value.is_none() => {
                self.exec(e, Next::Then(next.code(self.at(b.span))))
            }
            Stmt::Expr(e) => {
                // the code after a jump is translated too, so that what DIVA doesn't
                // support there is rejected
                let rest = self.stmts(b, i + 1, next)?;
                if !branches(e) {
                    // `rest` is used at most once
                    return self.exec(e, Next::Then(rest));
                }
                // `rest` is the join point, a function of the locals that `e` changes
                let at = self.at(e.span);
                let k = self.fresh("%join");
                self.joins.push(k.clone());
                let xs = self.names(e.assigned.iter().copied());
                let code = self.exec(e, Next::Then(call(at, &k, &xs)))?;
                Ok(letin(at, &k, lams(at, &xs, rest), code))
            }
        }
    }

    /// The byte where the code of the body `b` of a loop starts: its first statement, or its
    /// value, or its `}` if it is empty. `spec` puts the invariants there.
    fn body_start(&self, b: &Block) -> usize {
        let first = b.stmts.first().map(Stmt::span).or(b.value.as_ref().map(|v| v.span));
        match first {
            Some(span) => self.at(span).0,
            None => self.at(b.span).1 - 1,
        }
    }

    /// Records the loop `%loop` named `ln`, whose parameters are the locals `params`: the
    /// types of its parameters, and its invariants, or where `spec` puts them.
    fn record_loop(&mut self, ln: &str, l: &Loop, params: &[LocalId]) {
        let tys = if params.is_empty() {
            vec![Ty::Unit]
        } else {
            params.iter().map(|x| self.resolved(&self.f.locals[*x].ty)).collect()
        };
        self.loops.push((ln.to_string(), tys));
        if l.invariants.is_empty() {
            self.bare_loops.push(self.body_start(&l.body));
        } else {
            let ts = l.invariants.iter().map(|t| self.term(t)).collect();
            self.invariants.push((ln.to_string(), ts));
        }
    }

    /// `let rec %loop x y = if c then [body; %loop x y] else exit in %loop x y`, where `x`
    /// and `y` are the locals that the loop `e` changes, and `exit` is `next`. Without `c`,
    /// the condition holds.
    fn while_loop(&mut self, e: &Expr, c: Option<&Expr>, l: &Loop, next: Next) -> Result<Sexp> {
        let at = self.at(e.span);
        let params: Vec<LocalId> = e.assigned.iter().copied().collect();
        let xs = self.names(params.iter().copied());
        let ln = self.fresh("%loop");
        self.record_loop(&ln, l, &params);
        let again = call(at, &ln, &xs);
        let exit = next.code(at);
        let c = match c {
            Some(c) => self.direct(c)?,
            None => bool_(at, true),
        };
        self.jumps.push(Jumps { brk: exit.clone(), cont: again.clone() });
        let body = self.block(&l.body, Next::Then(again.clone()));
        self.jumps.pop();
        Ok(letrec(at, &ln, &xs, ite(at, c, body?, exit), again))
    }

    /// `for i in a..b { body }` is `let rec %loop i x = if i < b then [body; %loop (i + 1) x]
    /// else exit in %loop a x`, where `x` are the locals that the loop changes. `a..=b` stops
    /// after `i = b`, so `i + 1` never overflows. `each`: a local defined at the start of
    /// each iteration.
    fn for_loop(&mut self, e: &Expr, i: LocalId, r: Range, l: &Loop, each: Option<&(LocalId, Box<Expr>)>, next: Next) -> Result<Sexp> {
        let at = self.at(e.span);
        let (a, b) = (self.direct(r.start)?, self.direct(r.end)?);
        let (s, t) = (self.fresh("%start"), self.fresh("%end"));
        let mut params = vec![i];
        params.extend(e.assigned.iter().copied());
        let xs = self.names(params.iter().copied());
        let ln = self.fresh("%loop");
        self.record_loop(&ln, l, &params);
        let exit = next.code(at);
        let x = &xs[0];
        let others = || xs[1..].iter().map(|y| var(at, y));
        let plus1 = binop(at, "add", var(at, x), int(at, 1));
        let mut step = apps(at, var(at, &ln), std::iter::once(plus1).chain(others()));
        if r.inclusive {
            step = ite(at, binop(at, "eq", var(at, x), var(at, &t)), exit.clone(), step);
        }
        let test = binop(at, if r.inclusive { "le" } else { "lt" }, var(at, x), var(at, &t));
        self.jumps.push(Jumps { brk: exit.clone(), cont: step.clone() });
        let body = self.block(&l.body, Next::Then(step));
        self.jumps.pop();
        let body = match each {
            Some((y, v)) => letin(at, &self.name(*y), self.direct(v)?, body?),
            None => body?,
        };
        let first = apps(at, var(at, &ln), std::iter::once(var(at, &s)).chain(others()));
        let code = letrec(at, &ln, &xs, ite(at, test, body, exit), first);
        Ok(letin(at, &s, a, letin(at, &t, b, code)))
    }

    fn term(&self, t: &Term) -> Sexp {
        match t {
            Term::Int(n) => list("int", [Sexp::atom(n)]),
            Term::Bool(b) => list("bool", [Sexp::atom(b)]),
            Term::Local(x) => list("var", [Sexp::str(&self.name(*x))]),
            Term::Result => list("var", [Sexp::str(RESULT)]),
            Term::Arith(op, a, b) => list("binop", [Sexp::atom(arith_name(*op)), self.term(a), self.term(b)]),
            Term::Cmp(op, a, b) => list("binop", [Sexp::atom(cmp_name(*op)), self.term(a), self.term(b)]),
            Term::And(a, b) => list("and", [self.term(a), self.term(b)]),
            Term::Or(a, b) => list("or", [self.term(a), self.term(b)]),
            Term::Not(a) => list("not", [self.term(a)]),
            Term::Field(a, i) => list("field", [Sexp::atom(i), self.term(a)]),
            Term::Old(a) => list("old", [self.term(a)]),
            Term::Get(a, o, i, n) => list("get", [self.term(a), self.term(o), self.term(i), self.term(n)]),
            Term::Alen(a) => list("alen", [self.term(a)]),
            Term::SameArray(a, b) => list("same", [self.term(a), self.term(b)]),
        }
    }

    /// `(contract "%result" (requires TERM) ... (requires START STOP TERM) ... (ensures START
    /// STOP TERM) ...)`, where the first `requires` are the facts of the types.
    fn contract(&self, c: &Contract) -> Sexp {
        let clause = |kind: &str, c: &Clause| {
            let at = self.at(c.span);
            list(kind, [Sexp::atom(at.0), Sexp::atom(at.1), self.term(&c.term)])
        };
        let facts = c.facts.iter().map(|t| list("requires", [self.term(t)]));
        let requires = c.requires.iter().map(|c| clause("requires", c));
        let ensures = c.ensures.iter().map(|c| clause("ensures", c));
        list("contract", std::iter::once(Sexp::str(RESULT)).chain(facts).chain(requires).chain(ensures))
    }

    /// `(info FIELD ...)`: the join points and the loops, and for a function, the types of
    /// its parameters and of its result, the arrays of its caller that it may write, and
    /// what the types of its parameters say. A function without parameters takes `()`.
    fn info(&self, function: bool) -> Sexp {
        let mut fields = Vec::new();
        if function {
            let f = self.f;
            let params: Vec<Sexp> = if f.params == 0 {
                vec![Sexp::atom("unit")]
            } else {
                f.locals[..f.params].iter().map(|p| type_sexp(self.file, &p.ty)).collect()
            };
            fields.push(list("params", params));
            fields.push(list("result", [type_sexp(self.file, &f.result)]));
            if let Some(ws) = &f.writes {
                fields.push(list("writes", ws.iter().map(|t| self.term(t))));
            }
            if !f.facts.is_empty() {
                fields.push(list("facts", f.facts.iter().map(|t| self.term(t))));
            }
        }
        fields.push(list("joins", self.joins.iter().map(|k| Sexp::str(k))));
        let loops = self.loops.iter().map(|(ln, tys)| {
            Sexp::List(std::iter::once(Sexp::str(ln)).chain(tys.iter().map(|t| type_sexp(self.file, &*t))).collect())
        });
        fields.push(list("loops", loops));
        let invariants = self.invariants.iter().map(|(ln, ts)| {
            Sexp::List(std::iter::once(Sexp::str(ln)).chain(ts.iter().cloned()).collect())
        });
        fields.push(list("invariants", invariants));
        fields.push(list("bareLoops", self.bare_loops.iter().map(Sexp::atom)));
        list("info", fields)
    }
}

/// The range of a `for`: `start..end`, or `start..=end` if `inclusive`.
struct Range<'e> {
    start: &'e Expr,
    end: &'e Expr,
    inclusive: bool,
}

/// The item of the function `id`, with its contract and its `info`, and the types of its
/// parameters: `(START STOP "x" TYPE)`, where `START STOP` are the bytes of `fun x` (of the
/// body, for the first parameter of a `letrec`).
fn function(file: &File, id: FnId, binding: Binding) -> Result<(Sexp, Vec<Sexp>)> {
    let f = &file.functions[id];
    let mut emit = Emit::new(file, f, false);
    let mut code = emit.block(&f.body, Next::Return)?;
    let at = emit.at(f.span);
    let names = emit.names(0..f.params);
    let hint = |at: At, i: usize| {
        let ty = type_sexp(file, &f.locals[i].ty);
        Sexp::List(vec![Sexp::atom(at.0), Sexp::atom(at.1), Sexp::str(&names[i]), ty])
    };
    let mut hints = Vec::new();
    for i in (1..f.params).rev() {
        code = lam(at, &names[i], code);
        hints.push(hint(at, i));
    }
    // a function without parameters takes `()`
    let first = names.first().map_or("_", |x| x.as_str());
    hints.extend((f.params > 0).then(|| hint(at, 0)));
    let mut item = if binding != Binding::Let {
        // the code gets the bytes of the whole function, as in C: `spec` puts a contract
        // before them, and the type of the first parameter is keyed by them
        if let Sexp::Node { at: body, .. } = &mut code {
            *body = at;
        }
        let head = if binding == Binding::LetAnd { "letand" } else { "letrec" };
        vec![Sexp::atom(head), Sexp::str(&f.name), Sexp::str(first), code]
    } else {
        vec![Sexp::atom("let"), Sexp::str(&f.name), lam(at, first, code)]
    };
    item.extend(f.contract.as_ref().map(|c| emit.contract(c)));
    item.push(emit.info(true));
    Ok((Sexp::List(item), hints))
}

/// The groups of mutually recursive functions of `file`, each group after the groups whose
/// functions it calls. A function that is in no such group is alone in its group. The
/// functions of a group are in the order of the file.
fn groups(file: &File) -> Vec<Vec<FnId>> {
    /// Tarjan's algorithm: the groups are the strongly connected components of the calls.
    struct Tarjan<'a> {
        file: &'a File,
        /// When each function was first visited, in visit order.
        index: Vec<Option<usize>>,
        /// The smallest `index` that each function reaches through functions of `stack`.
        low: Vec<usize>,
        /// The visited functions whose group isn't known yet.
        stack: Vec<FnId>,
        groups: Vec<Vec<FnId>>,
    }
    impl Tarjan<'_> {
        fn visit(&mut self, f: FnId) {
            let n = self.index.iter().flatten().count();
            self.index[f] = Some(n);
            self.low[f] = n;
            self.stack.push(f);
            let file = self.file;
            for &g in &file.functions[f].calls {
                match self.index[g] {
                    None => {
                        self.visit(g);
                        self.low[f] = self.low[f].min(self.low[g]);
                    }
                    Some(i) if self.stack.contains(&g) => self.low[f] = self.low[f].min(i),
                    Some(_) => {}
                }
            }
            // `f` is the first function of its group: the group is `f` and the functions
            // after it on the stack
            if self.low[f] == n {
                let at = self.stack.iter().position(|&g| g == f).unwrap();
                let mut group = self.stack.split_off(at);
                group.sort();
                self.groups.push(group);
            }
        }
    }
    let n = file.functions.len();
    let mut t = Tarjan { file, index: vec![None; n], low: vec![0; n], stack: Vec::new(), groups: Vec::new() };
    for f in 0..n {
        if t.index[f].is_none() {
            t.visit(f);
        }
    }
    t.groups
}

/// How a function is defined.
#[derive(Clone, Copy, PartialEq)]
enum Binding {
    /// `let f x = ...`
    Let,
    /// `let rec f x = ...`, also the last function of a group
    LetRec,
    /// `let rec f x = ... and ...`: the next functions are the rest of its group
    LetAnd,
}

/// The program of `file`: `(program ITEM ...)`.
pub fn program(file: &File) -> std::result::Result<Sexp, FileError> {
    let in_file = |f: FnId| move |error| FileError { file: file.functions[f].file, error };
    let mut items = vec![Sexp::atom("program")];
    let mut hints = Vec::new();
    for group in groups(file) {
        if let Some(m) = file.main.filter(|m| group.len() > 1 && group.contains(m)) {
            let span = file.functions[m].name_span;
            return unsupported(span, "`main` in mutually recursive functions").map_err(in_file(m));
        }
        for (k, &f) in group.iter().enumerate().filter(|(_, f)| Some(**f) != file.main) {
            let binding = if k + 1 < group.len() {
                Binding::LetAnd
            } else if group.len() > 1 || file.functions[f].calls.contains(&f) {
                Binding::LetRec
            } else {
                Binding::Let
            };
            let (item, h) = function(file, f, binding).map_err(in_file(f))?;
            items.push(item);
            hints.extend(h);
        }
    }
    items.push(list("types", hints));
    if let Some(m) = file.main {
        items.push(main(file, m).map_err(in_file(m))?);
    }
    Ok(Sexp::List(items))
}

/// The item `(expr BODY INFO)` of the function `main`, whose body is the program.
fn main(file: &File, m: FnId) -> Result<Sexp> {
    let f = &file.functions[m];
    if f.contract.is_some() {
        return unsupported(f.name_span, "a contract on `main`");
    }
    let mut emit = Emit::new(file, f, true);
    let body = emit.block(&f.body, Next::Return)?;
    Ok(list("expr", [body, emit.info(false)]))
}
