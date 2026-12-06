//! S-expressions, in the format that `Diva/Frontend/Sexp.lean` reads.

use std::fmt;

/// The bytes of a part of the file: its start and its end.
pub type At = (usize, usize);

/// An S-expression: a word, a string in quotes, a list in parentheses, or an expression
/// of the program, `(KIND START STOP args...)`.
#[derive(Clone)]
pub enum Sexp {
    Atom(String),
    Str(String),
    List(Vec<Sexp>),
    Node { kind: &'static str, at: At, args: Vec<Sexp> },
}

impl Sexp {
    /// The word `a`.
    pub fn atom(a: impl ToString) -> Sexp {
        Sexp::Atom(a.to_string())
    }

    /// The string `s`, in quotes.
    pub fn str(s: &str) -> Sexp {
        Sexp::Str(s.to_string())
    }
}

/// Each S-expression of `xs`, after a space.
fn write_spaced(f: &mut fmt::Formatter, xs: &[Sexp]) -> fmt::Result {
    xs.iter().try_for_each(|x| write!(f, " {x}"))
}

impl fmt::Display for Sexp {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Sexp::Atom(a) => write!(f, "{a}"),
            Sexp::Str(s) => {
                write!(f, "\"")?;
                for c in s.chars() {
                    if c == '"' || c == '\\' {
                        write!(f, "\\")?;
                    }
                    write!(f, "{c}")?;
                }
                write!(f, "\"")
            }
            Sexp::List(xs) => match xs.split_first() {
                Some((x, rest)) => {
                    write!(f, "({x}")?;
                    write_spaced(f, rest)?;
                    write!(f, ")")
                }
                None => write!(f, "()"),
            },
            Sexp::Node { kind, at, args } => {
                write!(f, "({kind} {} {}", at.0, at.1)?;
                write_spaced(f, args)?;
                write!(f, ")")
            }
        }
    }
}
