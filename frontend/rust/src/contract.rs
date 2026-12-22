//! The contracts of the functions: the attributes `#[requires(e)]` and `#[ensures(|r| e)]`
//! of the crate `diva-contracts` (`frontend/rust/diva-contracts`).
//!
//! A module names them with `use diva_contracts::...;`, or with their full path, such as
//! `#[diva_contracts::requires(e)]`.

use proc_macro2::Ident;
use syn::spanned::Spanned;
use syn::{Lit, UnOp};

use crate::ir::{Arith, Clause, Contract, Local, Result, Term, error, unsupported};
use crate::lower::{Op, binary_op};
use crate::modules::{Crate, ModId};
use crate::types::Ty;

/// The attributes and macros of `diva-contracts`.
#[derive(Clone, Copy)]
pub enum ContractItem {
    Requires,
    Ensures,
    Invariant,
}

impl ContractItem {
    pub const ALL: [(&'static str, ContractItem); 3] = [
        ("requires", ContractItem::Requires),
        ("ensures", ContractItem::Ensures),
        ("invariant", ContractItem::Invariant),
    ];

    /// The item of `diva-contracts` named `x`.
    pub fn named(x: &Ident) -> Option<ContractItem> {
        ContractItem::ALL.iter().find(|(name, _)| x == name).map(|(_, c)| *c)
    }
}

/// The contract that the attributes `attrs` of the function `f` of the module `m` give, if
/// one does. `params` are the parameters of `f`, and `result` the type of its result.
/// `fields` are the fields of each struct (`File::structs`). Doc comments are skipped. The
/// other attributes are unsupported.
pub fn contract(
    attrs: &[syn::Attribute],
    krate: &Crate,
    m: ModId,
    f: &Ident,
    params: &[Local],
    result: Ty,
    fields: &[Vec<(String, Ty)>],
) -> Result<Option<Contract>> {
    let structs = Structs { krate, fields };
    let param = |x: &Ident| params.iter().position(|p| *x == p.name).map(|i| (Term::Local(i), params[i].ty.clone()));
    let mut c = Contract { requires: Vec::new(), ensures: Vec::new() };
    for a in attrs {
        if a.path().is_ident("doc") {
            continue;
        }
        match krate.contract_item(m, a.path()) {
            Some(ContractItem::Requires) => {
                let e = argument(a)?;
                let term = term(&e, &param, &structs, &format!("a parameter of `{f}`"))?;
                c.requires.push(Clause { span: e.span(), term });
            }
            Some(ContractItem::Ensures) => {
                let e = argument(a)?;
                // `|r| e`, where `r` is the result
                let syn::Expr::Closure(closure) = &e else {
                    return unsupported(e.span(), "this `ensures` (only `ensures(|r| e)`)");
                };
                let r = match closure.inputs.iter().collect::<Vec<_>>().as_slice() {
                    [syn::Pat::Ident(r)] => Some(&r.ident),
                    [syn::Pat::Wild(_)] => None,
                    _ => return unsupported(closure.inputs.span(), "these parameters (only `|r|` or `|_|`)"),
                };
                let names = |x: &Ident| if Some(x) == r { Some((Term::Result, result.clone())) } else { param(x) };
                let term = term(&closure.body, &names, &structs, &format!("a parameter of `{f}`, or its result"))?;
                c.ensures.push(Clause { span: closure.body.span(), term });
            }
            _ => return unsupported(a.span(), "this attribute (for now)"),
        }
    }
    let empty = c.requires.is_empty() && c.ensures.is_empty();
    Ok(if empty { None } else { Some(c) })
}

/// The expression `e` of the attribute `#[a(e)]`. A parse error is at the token where
/// parsing fails.
fn argument(a: &syn::Attribute) -> Result<syn::Expr> {
    a.parse_args().or_else(|e| error(e.span(), format!("the contract can't be read: {e}")))
}

/// The terms of the names in scope, with their types.
pub type Names<'a> = dyn Fn(&Ident) -> Option<(Term, Ty)> + 'a;

/// The structs of the crate, to read their fields in a term: the crate has their names, and
/// `fields` their fields in order, with their types (`File::structs`).
pub struct Structs<'a> {
    pub krate: &'a Crate<'a>,
    pub fields: &'a [Vec<(String, Ty)>],
}

/// The term of `e`, whose names are those of `names`. `scope` says what a name may be, for
/// the error on another name.
pub fn term(e: &syn::Expr, names: &Names, structs: &Structs, scope: &str) -> Result<Term> {
    let sub = |e: &syn::Expr| term(e, names, structs, scope).map(Box::new);
    Ok(match e {
        syn::Expr::Paren(p) => return term(&p.expr, names, structs, scope),
        syn::Expr::Group(g) => return term(&g.expr, names, structs, scope),
        syn::Expr::Lit(l) => match &l.lit {
            Lit::Int(i) => Term::Int(i.base10_digits().to_string()),
            Lit::Bool(b) => Term::Bool(b.value),
            _ => return unsupported(e.span(), "this literal (only integers and booleans)"),
        },
        syn::Expr::Path(_) | syn::Expr::Field(_) => place(e, names, structs, scope)?.0,
        // `old(e)`: the value of `e` before the call
        syn::Expr::Call(c) if c.args.len() == 1 && matches!(&*c.func, syn::Expr::Path(p) if p.path.is_ident("old")) => {
            Term::Old(sub(&c.args[0])?)
        }
        syn::Expr::Unary(u) => match u.op {
            UnOp::Neg(_) => Term::Arith(Arith::Sub, Box::new(Term::Int("0".to_string())), sub(&u.expr)?),
            UnOp::Not(_) => Term::Not(sub(&u.expr)?),
            _ => return unsupported(e.span(), "`*` in a contract (for now)"),
        },
        syn::Expr::Binary(b) => {
            let (l, r) = (sub(&b.left)?, sub(&b.right)?);
            match binary_op(&b.op) {
                Some(Op::Arith(op)) => Term::Arith(op, l, r),
                Some(Op::Cmp(op)) => Term::Cmp(op, l, r),
                Some(Op::And) => Term::And(l, r),
                Some(Op::Or) => Term::Or(l, r),
                None => return unsupported(e.span(), "this operator in a contract (for now)"),
            }
        }
        _ => return unsupported(e.span(), "this expression in a contract (for now)"),
    })
}

/// The name or the field `e` (`p.x.y`), and its type. Each field name becomes its index in
/// its struct.
fn place(e: &syn::Expr, names: &Names, structs: &Structs, scope: &str) -> Result<(Term, Ty)> {
    match e {
        syn::Expr::Paren(p) => place(&p.expr, names, structs, scope),
        syn::Expr::Group(g) => place(&g.expr, names, structs, scope),
        syn::Expr::Path(p) => match p.path.get_ident() {
            Some(x) if p.qself.is_none() => match names(x) {
                Some(t) => Ok(t),
                None => error(e.span(), format!("`{x}` isn't {scope}")),
            },
            _ => unsupported(e.span(), "this path in a contract"),
        },
        syn::Expr::Field(f) => {
            let (t, ty) = place(&f.base, names, structs, scope)?;
            let syn::Member::Named(x) = &f.member else {
                return unsupported(f.member.span(), "fields without names (for now)");
            };
            let Ty::Struct(s) = ty else {
                return error(f.base.span(), format!("this isn't a struct, so it has no field `{x}`"));
            };
            let fields = &structs.fields[s];
            match fields.iter().position(|(a, _)| x == a) {
                Some(i) => Ok((Term::Field(Box::new(t), i), fields[i].1.clone())),
                None => error(f.member.span(), format!("`{}` has no field `{x}`", structs.krate.structs[s].item.ident)),
            }
        }
        _ => unsupported(e.span(), "this expression in a contract (for now)"),
    }
}
