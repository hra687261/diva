//! The types of the Rust subset, and their inference by unification.
//!
//! rustc already checked the program. So the frontend only finds the types that rustc
//! found: the width and the sign of each integer operation, for the overflow checks.

/// An integer type: its number of bits, and whether it is signed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IntTy {
    pub bits: u32,
    pub signed: bool,
}

impl IntTy {
    /// `i32`, the type of an integer literal that nothing else gives a type, as in rustc.
    pub const I32: IntTy = IntTy { bits: 32, signed: true };

    /// The integer type named `name`, such as `u8`. `isize` and `usize` have 64 bits.
    pub fn named(name: &str) -> Option<IntTy> {
        let (signed, bits) = match name {
            "i8" => (true, 8),
            "i16" => (true, 16),
            "i32" => (true, 32),
            "i64" => (true, 64),
            "i128" => (true, 128),
            "isize" => (true, 64),
            "u8" => (false, 8),
            "u16" => (false, 16),
            "u32" => (false, 32),
            "u64" => (false, 64),
            "u128" => (false, 128),
            "usize" => (false, 64),
            _ => return None,
        };
        Some(IntTy { bits, signed })
    }

    /// The smallest integer of the type.
    pub fn min(self) -> i128 {
        if self.signed { i128::MIN >> (128 - self.bits) } else { 0 }
    }

    /// The largest integer of the type.
    pub fn max(self) -> u128 {
        u128::MAX >> (128 - self.bits + u32::from(self.signed))
    }
}

/// A type. `Var` is a type not known yet: a variable of the unification.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Ty {
    Int(IntTy),
    Bool,
    /// A `char`: its code, from `0` to `char::MAX` (`0x10FFFF`).
    Char,
    Unit,
    /// A struct of the crate (`modules::StructId`).
    Struct(usize),
    /// A tuple, with the types of its components: `(i32, bool)`. `()` is `Unit`.
    Tuple(Vec<Ty>),
    /// An enum (`ir::EnumId`), with the types of its parameters: `Option<i32>`.
    Enum(usize, Vec<Ty>),
    /// An array, with the type of its elements and its length: `[T; N]`.
    Array(Box<Ty>, u64),
    /// A slice `&[T]` or `&mut [T]`, with the type of its elements.
    Slice(Box<Ty>),
    /// A `Vec<T>`, with the type of its elements.
    Vec(Box<Ty>),
    /// The parameter `i` of a generic enum, in the types of its variants: `T` in `Some(T)`.
    Param(usize),
    Var(usize),
}

impl Ty {
    /// `self` with each parameter `Param(i)` replaced by `args[i]`.
    pub fn subst(&self, args: &[Ty]) -> Ty {
        match self {
            Ty::Param(i) => args[*i].clone(),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| t.subst(args)).collect()),
            Ty::Enum(e, ts) => Ty::Enum(*e, ts.iter().map(|t| t.subst(args)).collect()),
            Ty::Array(t, n) => Ty::Array(Box::new(t.subst(args)), *n),
            Ty::Slice(t) => Ty::Slice(Box::new(t.subst(args))),
            Ty::Vec(t) => Ty::Vec(Box::new(t.subst(args))),
            t => t.clone(),
        }
    }
}

/// `a` and `b` can.t be the same type.
pub struct Mismatch;

/// A variable of the unification: the type it stands for, once known, and whether it
/// must be an integer type (the type of an integer literal).
struct Variable {
    value: Option<Ty>,
    int: bool,
}

/// The variables of the unification of one function.
#[derive(Default)]
pub struct Types {
    vars: Vec<Variable>,
}

impl Types {
    /// A new variable.
    pub fn fresh(&mut self) -> Ty {
        self.vars.push(Variable { value: None, int: false });
        Ty::Var(self.vars.len() - 1)
    }

    /// A new variable that must be an integer type.
    pub fn fresh_int(&mut self) -> Ty {
        self.vars.push(Variable { value: None, int: true });
        Ty::Var(self.vars.len() - 1)
    }

    /// `t`, with its variable replaced by its type, if it is known. The types inside a tuple
    /// or an enum type stay as they are (see `deep`).
    pub fn resolve(&self, t: &Ty) -> Ty {
        match t {
            Ty::Var(v) => match &self.vars[*v].value {
                Some(u) => self.resolve(u),
                None => t.clone(),
            },
            _ => t.clone(),
        }
    }

    /// `t`, with all its variables replaced, also inside tuples, enum types and arrays. An
    /// integer literal that nothing else gives a type is an `i32`.
    pub fn deep(&self, t: &Ty) -> Ty {
        match self.resolve(t) {
            Ty::Var(v) if self.vars[v].int => Ty::Int(IntTy::I32),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| self.deep(t)).collect()),
            Ty::Enum(e, ts) => Ty::Enum(e, ts.iter().map(|t| self.deep(t)).collect()),
            Ty::Array(t, n) => Ty::Array(Box::new(self.deep(&t)), n),
            Ty::Slice(t) => Ty::Slice(Box::new(self.deep(&t))),
            Ty::Vec(t) => Ty::Vec(Box::new(self.deep(&t))),
            t => t,
        }
    }

    /// Make `a` and `b` the same type.
    pub fn unify(&mut self, a: &Ty, b: &Ty) -> Result<(), Mismatch> {
        let (a, b) = (self.resolve(a), self.resolve(b));
        match (&a, &b) {
            _ if a == b => Ok(()),
            (Ty::Var(v), Ty::Var(w)) => {
                self.vars[*w].int |= self.vars[*v].int;
                self.vars[*v].value = Some(b.clone());
                Ok(())
            }
            (Ty::Var(v), t) | (t, Ty::Var(v)) => {
                if self.vars[*v].int && !matches!(t, Ty::Int(_)) {
                    return Err(Mismatch);
                }
                self.vars[*v].value = Some(t.clone());
                Ok(())
            }
            (Ty::Tuple(ts), Ty::Tuple(us)) if ts.len() == us.len() => {
                ts.iter().zip(us).try_for_each(|(t, u)| self.unify(t, u))
            }
            (Ty::Enum(e, ts), Ty::Enum(f, us)) if e == f => {
                ts.iter().zip(us).try_for_each(|(t, u)| self.unify(t, u))
            }
            (Ty::Array(t, n), Ty::Array(u, m)) if n == m => self.unify(t, u),
            (Ty::Slice(t), Ty::Slice(u)) | (Ty::Vec(t), Ty::Vec(u)) => self.unify(t, u),
            _ => Err(Mismatch),
        }
    }

    /// The integer type of `t`, once the inference is done. An integer literal that nothing
    /// else gives a type is an `i32`. `None` if `t` isn't an integer type.
    pub fn int(&self, t: &Ty) -> Option<IntTy> {
        match self.deep(t) {
            Ty::Int(i) => Some(i),
            _ => None,
        }
    }
}
