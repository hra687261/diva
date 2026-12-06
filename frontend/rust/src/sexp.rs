//! S-expressions, in the format that `Diva/Frontend/Sexp.lean` reads.

use std::fmt;

/// An S-expression: a word, a string in quotes, or a list in parentheses.
#[derive(Clone)]
pub enum Sexp {
    Atom(String),
    Str(String),
    List(Vec<Sexp>),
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
            Sexp::List(xs) => {
                write!(f, "(")?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        write!(f, " ")?;
                    }
                    write!(f, "{x}")?;
                }
                write!(f, ")")
            }
        }
    }
}
