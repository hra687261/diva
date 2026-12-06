//! The program that `lower` gives and `emit` writes: the functions of the file, with each
//! name resolved to a local or a function, and the types of the integer operations.

use proc_macro2::Span;

use crate::types::{Ty, Types};

/// A construct that DIVA doesn't support, with its position.
pub struct Unsupported {
    pub span: Span,
    pub what: &'static str,
}

pub type Result<T> = std::result::Result<T, Unsupported>;

/// The error for the construct `what` at `span`.
pub fn unsupported<T>(span: Span, what: &'static str) -> Result<T> {
    Err(Unsupported { span, what })
}

/// A local of a function: its index in `Function::locals`.
pub type LocalId = usize;

/// A function of the file: its index in `File::functions`.
pub type FnId = usize;

#[derive(Clone, Copy)]
pub enum Arith {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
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

/// An expression. `returns`: it has a `return` or a `std::process::exit` in it.
pub struct Expr {
    pub span: Span,
    pub kind: Kind,
    pub returns: bool,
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
    /// `std::process::exit(e)`
    Exit(Box<Expr>),
    /// `assert!(e)`. `panic!()` is `assert!(false)`.
    Assert(Box<Expr>),
    If(Box<Expr>, Block, Option<Box<Expr>>),
    Block(Block),
    Return(Option<Box<Expr>>),
}

impl Expr {
    pub fn new(span: Span, kind: Kind) -> Expr {
        let returns = match &kind {
            Kind::Return(_) | Kind::Exit(_) => true,
            Kind::Int(_) | Kind::Bool(_) | Kind::Unit | Kind::Local(_) => false,
            Kind::Assign(_, a)
            | Kind::Update(_, _, a, _)
            | Kind::Assert(a) => a.returns,
            Kind::Arith(_, a, b, _) | Kind::Cmp(_, a, b) => a.returns || b.returns,
            Kind::Call(_, args) => args.iter().any(|a| a.returns),
            Kind::If(c, t, f) => c.returns || t.returns || f.as_ref().is_some_and(|f| f.returns),
            Kind::Block(b) => b.returns,
        };
        Expr { span, kind, returns }
    }
}

/// A block: its statements, then its value, if it has one.
pub struct Block {
    pub span: Span,
    pub stmts: Vec<Stmt>,
    pub value: Option<Box<Expr>>,
    pub returns: bool,
}

impl Block {
    pub fn new(span: Span, stmts: Vec<Stmt>, value: Option<Box<Expr>>) -> Block {
        let returns = stmts.iter().any(|s| s.expr().returns) || value.as_ref().is_some_and(|v| v.returns);
        Block { span, stmts, value, returns }
    }
}

pub enum Stmt {
    Let { span: Span, local: LocalId, value: Expr },
    Expr(Expr),
}

impl Stmt {
    /// The expression of the statement.
    pub fn expr(&self) -> &Expr {
        match self {
            Stmt::Let { value, .. } => value,
            Stmt::Expr(e) => e,
        }
    }
}

/// A local of a function. A `mut` local is a ref in DIVA.
#[derive(Clone)]
pub struct Local {
    pub name: String,
    pub mutable: bool,
    pub ty: Ty,
}

pub struct Function {
    pub name: String,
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
}

pub struct File {
    pub functions: Vec<Function>,
    pub main: Option<FnId>,
}

/// A term of a contract. Its arithmetic is on integers without bounds.
pub enum Term {
    Int(String),
    Bool(bool),
    /// A parameter of the function.
    Var(String),
    /// The result of the function, in an `ensures`.
    Result,
    Arith(Arith, Box<Term>, Box<Term>),
    Cmp(Cmp, Box<Term>, Box<Term>),
    And(Box<Term>, Box<Term>),
    Or(Box<Term>, Box<Term>),
    Not(Box<Term>),
}

pub struct Clause {
    pub span: Span,
    pub term: Term,
}

pub struct Contract {
    pub requires: Vec<Clause>,
    pub ensures: Vec<Clause>,
}
