//! The program that `lower` gives and `emit` writes: the functions of the file, with each
//! name resolved to a local or a function, and the types of the integer operations.

use std::collections::BTreeSet;

use proc_macro2::Span;

use crate::modules::EnumId;
use crate::types::{IntTy, Ty, Types};

/// An error of the frontend, with its position.
pub struct Error {
    pub span: Span,
    pub msg: String,
}

pub type Result<T> = std::result::Result<T, Error>;

/// The error for the construct `what` at `span`, which DIVA doesn't support.
pub fn unsupported<T>(span: Span, what: &str) -> Result<T> {
    error(span, format!("DIVA doesn't support {what}"))
}

/// The error `msg` at `span`.
pub fn error<T>(span: Span, msg: String) -> Result<T> {
    Err(Error { span, msg })
}

/// An error in the file `file` of the crate: its index in `modules::load`.
pub struct FileError {
    pub file: usize,
    pub error: Error,
}

/// A local of a function: its index in `Function::locals`.
pub type LocalId = usize;

/// A function of the file: its index in `File::functions`.
pub type FnId = usize;

/// The variant `variant` of the enum `enum_` (`File::enums`).
#[derive(Clone, Copy)]
pub struct Ctor {
    pub enum_: EnumId,
    pub variant: usize,
}

#[derive(Clone, Copy)]
pub enum Arith {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    /// `&`, `|` and `^`: their result fits in the type of the operands.
    BitAnd,
    BitOr,
    BitXor,
}

#[derive(Clone, Copy)]
pub enum Cmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// An expression.
pub struct Expr {
    pub span: Span,
    pub kind: Kind,
    /// It has an assignment, a jump (`return`, `break`, `continue`, `std::process::exit`)
    /// or a loop in it.
    pub effects: bool,
    /// The locals that it assigns, without those that it defines.
    pub assigned: BTreeSet<LocalId>,
}

/// The kinds of expressions. `Ty` is the integer type of an operation, for its overflow
/// check.
pub enum Kind {
    Int(String),
    Bool(bool),
    Unit,
    Local(LocalId),
    Arith(Arith, Box<Expr>, Box<Expr>, Ty),
    Cmp(Cmp, Box<Expr>, Box<Expr>),
    /// `x = e`
    Assign(LocalId, Box<Expr>),
    /// `x += e`, and the other operators
    Update(Arith, LocalId, Box<Expr>, Ty),
    Call(FnId, Vec<Expr>),
    /// `S { a: e1, b: e2 }`: the fields in the order of the code, each with its index.
    Struct(Vec<(usize, Expr)>),
    /// `e.a`: the field `i` of the struct `e`.
    Field(Box<Expr>, usize),
    /// The struct `e`, with the field `i` set to `v`: `x.a = v` is `x = SetField(x, i, v)`.
    SetField(Box<Expr>, usize, Box<Expr>),
    /// `C(e1, e2)` or `C { a: e1, b: e2 }`: the fields in the order of the code, each with
    /// its index.
    Ctor(Ctor, Vec<(usize, Expr)>),
    /// `match e { p1 => e1, ... }`
    Match(Box<Expr>, Vec<Arm>),
    /// `[e1, e2, e3]`
    Array(Vec<Expr>),
    /// `[e; n]`, with elements of type `t`: `e` is computed once, then `n`, and each element
    /// gets its own copy (`Copy`).
    Repeat(Box<Expr>, Box<Expr>, Ty),
    /// Any value of type `t`: for the cells of a `Vec` after its length, which are never read.
    Zero(Ty),
    /// `Push(v, x)`: the `Vec` `v` after `v.push(x)`. When its array is full, `x` goes in a new
    /// array, twice as long.
    Push(Box<Expr>, Box<Expr>),
    /// `e.clone()` on a value of type `t`: a copy of its arrays and of its `Vec`s.
    Clone(Box<Expr>, Ty),
    /// `a.len()`
    Len(Box<Expr>),
    /// `a[i]`, which panics if `i` is out of bounds.
    Index(Box<Expr>, Box<Expr>),
    /// `a[i] = v`, which changes the array `a` in place. `v` is computed first, as in Rust.
    SetIndex(Box<Expr>, Box<Expr>, Box<Expr>),
    /// `a[i] += v`, and the other operators, as `SetIndex`.
    UpdateIndex(Arith, Box<Expr>, Box<Expr>, Box<Expr>, Ty),
    /// `e`, of type `t`, with a copy of each array that it holds, as Rust copies it. No copy
    /// if `e` is new: a literal whose parts are new or hold no array (`emit`).
    Copy(Box<Expr>, Ty),
    /// `a.wrapping_add(b)`, and the other operators: `a op b` modulo `2^bits`, without overflow.
    Wrapping(Arith, Box<Expr>, Box<Expr>, IntTy),
    /// `a op b`, without overflow check: for `a.checked_add(b)`, and the other operators.
    Exact(Arith, Box<Expr>, Box<Expr>),
    /// `e` fits in the integer type `t`: a `bool`.
    Fits(Box<Expr>, Ty),
    /// `!e` on the integer type `t`.
    BitNot(Box<Expr>, Ty),
    /// `e << k` (`left`) or `e >> k`, on the integer type `t`. `k` has its own integer type.
    Shift { left: bool, e: Box<Expr>, k: Box<Expr>, t: Ty },
    /// `e as t`: `e` has the type `from`, an integer type or `bool`, and `t` is an integer type.
    Cast(Box<Expr>, Ty, IntTy),
    /// `std::process::exit(e)`
    Exit(Box<Expr>),
    /// `assert!(e)`. `panic!()` is `assert!(false)`.
    Assert(Box<Expr>),
    If(Box<Expr>, Block, Option<Box<Expr>>),
    Block(Block),
    Return(Option<Box<Expr>>),
    /// `while c { ... }`. `loop { ... }` has no condition.
    While(Option<Box<Expr>>, Loop),
    /// `for x in start..end`, or `start..=end` if `inclusive`. `each`: a local defined at the
    /// start of each iteration, for `for y in a`, where `y` is `a[x]`.
    For { var: LocalId, start: Box<Expr>, end: Box<Expr>, inclusive: bool, body: Loop, each: Option<(LocalId, Box<Expr>)> },
    Break,
    Continue,
}

impl Kind {
    /// `return`, `std::process::exit`, `break` and `continue`: the code after them never runs.
    pub fn jumps(&self) -> bool {
        matches!(self, Kind::Return(_) | Kind::Exit(_) | Kind::Break | Kind::Continue)
    }
}

impl Expr {
    pub fn new(span: Span, kind: Kind) -> Expr {
        let mut effects = kind.jumps();
        let mut assigned = BTreeSet::new();
        let mut add = |e: &Expr| {
            effects |= e.effects;
            assigned.extend(&e.assigned);
        };
        match &kind {
            Kind::Int(_) | Kind::Bool(_) | Kind::Unit | Kind::Local(_) | Kind::Break | Kind::Continue | Kind::Zero(_) => {}
            Kind::Assign(_, a) | Kind::Update(_, _, a, _) | Kind::Exit(a) | Kind::Assert(a) => add(a),
            Kind::Arith(_, a, b, _) | Kind::Wrapping(_, a, b, _) | Kind::Exact(_, a, b) | Kind::Cmp(_, a, b) => {
                add(a);
                add(b);
            }
            Kind::Call(_, args) | Kind::Array(args) => args.iter().for_each(add),
            Kind::Copy(e, _) | Kind::Clone(e, _) | Kind::Len(e) => add(e),
            Kind::Repeat(a, i, _) | Kind::Push(a, i) | Kind::Index(a, i) => {
                add(a);
                add(i);
            }
            Kind::SetIndex(a, i, v) | Kind::UpdateIndex(_, a, i, v, _) => {
                add(a);
                add(i);
                add(v);
            }
            Kind::Struct(fields) | Kind::Ctor(_, fields) => fields.iter().for_each(|(_, e)| add(e)),
            Kind::Match(s, arms) => {
                add(s);
                for arm in arms {
                    arm.guard.iter().for_each(&mut add);
                    add(&arm.body);
                }
            }
            Kind::SetField(e, _, v) => {
                add(e);
                add(v);
            }
            Kind::Field(e, _) | Kind::Cast(e, _, _) | Kind::BitNot(e, _) | Kind::Fits(e, _) => add(e),
            Kind::Shift { e, k, .. } => {
                add(e);
                add(k);
            }
            Kind::If(c, t, f) => {
                add(c);
                add(&t.expr);
                f.iter().for_each(|f| add(f));
            }
            Kind::Block(b) => add(&b.expr),
            Kind::Return(v) => v.iter().for_each(|v| add(v)),
            Kind::While(c, l) => {
                c.iter().for_each(|c| add(c));
                add(&l.body.expr);
            }
            Kind::For { start, end, body, each, .. } => {
                add(start);
                add(end);
                add(&body.body.expr);
                each.iter().for_each(|(_, e)| add(e));
            }
        }
        match &kind {
            Kind::Assign(x, _) | Kind::Update(_, x, _, _) => {
                effects = true;
                assigned.insert(*x);
            }
            // the array changes, not the local that holds it
            Kind::While(..) | Kind::SetIndex(..) | Kind::UpdateIndex(..) => effects = true,
            Kind::For { var, each, .. } => {
                effects = true;
                assigned.remove(var);
                each.iter().for_each(|(y, _)| {
                    assigned.remove(y);
                });
            }
            // the names of the patterns aren't seen after the `match`
            Kind::Match(_, arms) => {
                for arm in arms {
                    arm.pat.names(&mut |x| {
                        assigned.remove(&x);
                    });
                }
            }
            _ => {}
        }
        Expr { span, kind, effects, assigned }
    }
}

/// An arm of a `match`: `pat if guard => body`.
pub struct Arm {
    pub pat: Pattern,
    pub guard: Option<Expr>,
    pub body: Expr,
}

/// A pattern of a `match`.
pub enum Pattern {
    /// `_`
    Any,
    /// A name, which gets the value.
    Bind(LocalId),
    /// A literal: an integer, a `bool` or a `char`.
    Lit(Expr),
    /// `C(p1, p2)` or `C { a: p1, b: p2 }`: the patterns of the fields, in their order.
    Ctor(Ctor, Vec<Pattern>),
    /// `(p1, p2)`: the patterns of the components of a tuple.
    Tuple(Vec<Pattern>),
    /// `p1 | p2`, without names.
    Or(Vec<Pattern>),
}

impl Pattern {
    /// Calls `f` on each name that the pattern defines.
    pub fn names(&self, f: &mut impl FnMut(LocalId)) {
        match self {
            Pattern::Bind(x) => f(*x),
            Pattern::Ctor(_, ps) | Pattern::Tuple(ps) | Pattern::Or(ps) => ps.iter().for_each(|p| p.names(f)),
            Pattern::Any | Pattern::Lit(_) => {}
        }
    }

    /// How many tests of the pattern may fail: the code for a value that doesn't match is
    /// used that many times.
    pub fn tests(&self) -> usize {
        match self {
            Pattern::Any | Pattern::Bind(_) => 0,
            Pattern::Lit(_) => 1,
            Pattern::Ctor(_, ps) => 1 + ps.iter().map(Pattern::tests).sum::<usize>(),
            Pattern::Tuple(ps) | Pattern::Or(ps) => ps.iter().map(Pattern::tests).sum(),
        }
    }

    /// How many ways the pattern may match: the code for a value that matches is used that
    /// many times.
    pub fn matches(&self) -> usize {
        match self {
            Pattern::Any | Pattern::Bind(_) | Pattern::Lit(_) => 1,
            Pattern::Ctor(_, ps) | Pattern::Tuple(ps) => ps.iter().map(Pattern::matches).product(),
            Pattern::Or(ps) => ps.iter().map(Pattern::matches).sum(),
        }
    }
}

/// A block: its statements, then its value, if it has one.
pub struct Block {
    pub span: Span,
    pub stmts: Vec<Stmt>,
    pub value: Option<Box<Expr>>,
    /// What the block does, as an expression `()`: its `effects` and `assigned`.
    pub expr: Box<Expr>,
}

impl Block {
    pub fn new(span: Span, stmts: Vec<Stmt>, value: Option<Box<Expr>>) -> Block {
        let mut summary = Expr::new(span, Kind::Unit);
        for e in stmts.iter().map(Stmt::expr).chain(value.as_deref()) {
            summary.effects |= e.effects;
            summary.assigned.extend(&e.assigned);
        }
        // the locals that the block defines aren't seen after it
        for s in &stmts {
            if let Stmt::Let { local, .. } = s {
                summary.assigned.remove(local);
            }
        }
        Block { span, stmts, value, expr: Box::new(summary) }
    }
}

pub enum Stmt {
    Let { span: Span, local: LocalId, value: Expr },
    Expr(Expr),
}

impl Stmt {
    pub fn span(&self) -> Span {
        match self {
            Stmt::Let { span, .. } => *span,
            Stmt::Expr(e) => e.span,
        }
    }

    /// The expression of the statement.
    pub fn expr(&self) -> &Expr {
        match self {
            Stmt::Let { value, .. } => value,
            Stmt::Expr(e) => e,
        }
    }
}

/// The body of a loop, with the conditions of its `invariant!(e);`, at its start.
pub struct Loop {
    pub invariants: Vec<Term>,
    pub body: Block,
}

/// A local of a function. A `mut` local may be assigned.
#[derive(Clone)]
pub struct Local {
    pub name: String,
    pub mutable: bool,
    pub ty: Ty,
}

pub struct Function {
    /// Its path from the root of the crate, such as `a::f`.
    pub name: String,
    /// The file where it is written.
    pub file: usize,
    /// The span of the whole function.
    pub span: Span,
    /// The span of its name.
    pub name_span: Span,
    /// The parameters are the first `params` locals.
    pub params: usize,
    pub locals: Vec<Local>,
    pub body: Block,
    /// The types found by `lower`.
    pub types: Types,
    pub contract: Option<Contract>,
    /// The type of its result.
    pub result: Ty,
    /// The functions that it calls.
    pub calls: Vec<FnId>,
    /// The arrays of its caller that it may write (`contract::writes`).
    pub writes: Option<Vec<Term>>,
    /// What the types of its parameters say (`contract::facts`).
    pub facts: Vec<Term>,
}

pub struct File {
    /// `--conversion-check`: a cast with `as` fails when its value doesn't fit in its type.
    pub conversion_check: bool,
    pub functions: Vec<Function>,
    /// The fields of each struct, in order, with their types.
    pub structs: Vec<Vec<(String, Ty)>>,
    pub enums: Vec<EnumInfo>,
    pub main: Option<FnId>,
    /// The byte where each file starts, in the text of all the files (`modules::Source`).
    pub bases: Vec<usize>,
}

/// A value of type `t` holds an array: `t` is one, or has one in a field, a component or a
/// variant. With `vecs`, a `Vec` counts too. A slice shares its array, so it holds none.
/// `structs` and `enums` are those of `File`.
pub fn holds_array(t: &Ty, structs: &[Vec<(String, Ty)>], enums: &[EnumInfo], vecs: bool) -> bool {
    match t {
        Ty::Array(..) => true,
        Ty::Vec(_) => vecs,
        Ty::Struct(s) => structs[*s].iter().any(|(_, t)| holds_array(t, structs, enums, vecs)),
        Ty::Tuple(ts) => ts.iter().any(|t| holds_array(t, structs, enums, vecs)),
        Ty::Enum(e, args) => enums[*e]
            .variants
            .iter()
            .any(|v| v.fields.iter().any(|(_, t)| holds_array(&t.subst(args), structs, enums, vecs))),
        _ => false,
    }
}

/// An enum: the number of its type parameters, and its variants.
pub struct EnumInfo {
    pub params: usize,
    pub variants: Vec<Variant>,
}

/// A variant of an enum: the name of its constructor, and its fields, in order, with their
/// types. The fields of `C(T, U)` have no names. The types use `Ty::Param` for the
/// parameters of the enum.
pub struct Variant {
    pub ctor: String,
    pub fields: Vec<(Option<String>, Ty)>,
}

/// A term of a contract or of a loop invariant. Its arithmetic is on integers without
/// bounds.
#[derive(Clone)]
pub enum Term {
    Int(String),
    Bool(bool),
    Local(LocalId),
    /// The result of the function, in an `ensures`.
    Result,
    Arith(Arith, Box<Term>, Box<Term>),
    Cmp(Cmp, Box<Term>, Box<Term>),
    And(Box<Term>, Box<Term>),
    Or(Box<Term>, Box<Term>),
    Not(Box<Term>),
    /// `t.a`: the field `i` of the struct `t`.
    Field(Box<Term>, usize),
    /// `old(t)`: the value of `t` before the call.
    Old(Box<Term>),
    /// `(get a off i len)`: the element `off + i` of the array `a`, where `0 <= i < len`.
    Get(Box<Term>, Box<Term>, Box<Term>, Box<Term>),
    /// The length of the array `a`.
    Alen(Box<Term>),
    /// `a` and `b` are the same array, in the `requires` that the frontend adds.
    SameArray(Box<Term>, Box<Term>),
}

pub struct Clause {
    pub span: Span,
    pub term: Term,
}

pub struct Contract {
    pub requires: Vec<Clause>,
    pub ensures: Vec<Clause>,
    /// The `requires` that the types of the parameters give, such as the bounds of a slice.
    pub facts: Vec<Term>,
}
