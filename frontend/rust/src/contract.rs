//! The contracts of the functions: the attributes `#[requires(e)]` and `#[ensures(|r| e)]`
//! of the crate `diva-contracts` (`frontend/rust/diva-contracts`).
//!
//! A file names them with `use diva_contracts::...;`, or with their full path, such as
//! `#[diva_contracts::requires(e)]`.

use std::collections::HashMap;

use proc_macro2::{Ident, Span};
use syn::spanned::Spanned;
use syn::{Lit, UnOp, UseTree};

use crate::ir::{Arith, Clause, Contract, Local, Result, Term, error, unsupported};
use crate::lower::{Op, binary_op};

/// The attributes and macros of `diva-contracts`.
#[derive(Clone, Copy)]
pub enum ContractItem {
    Requires,
    Ensures,
    Invariant,
}

impl ContractItem {
    const ALL: [(&'static str, ContractItem); 3] = [
        ("requires", ContractItem::Requires),
        ("ensures", ContractItem::Ensures),
        ("invariant", ContractItem::Invariant),
    ];

    /// The item of `diva-contracts` named `x`.
    fn named(x: &Ident) -> Option<ContractItem> {
        ContractItem::ALL.iter().find(|(name, _)| x == name).map(|(_, c)| *c)
    }
}

/// The names that the `use` items of the file give to the items of `diva-contracts`.
#[derive(Default)]
pub struct Imports(HashMap<Ident, ContractItem>);

impl Imports {
    /// Adds the names of `use diva_contracts::...;`. The other `use` items are unsupported.
    pub fn add(&mut self, u: &syn::ItemUse) -> Result<()> {
        match &u.tree {
            UseTree::Path(p) if u.leading_colon.is_none() && p.ident == "diva_contracts" => {
                self.tree(&p.tree)
            }
            _ => unsupported(u.span(), "this `use` (only `use diva_contracts::...`, for now)"),
        }
    }

    fn tree(&mut self, t: &UseTree) -> Result<()> {
        match t {
            UseTree::Name(n) => self.insert(&n.ident, &n.ident),
            UseTree::Rename(r) => self.insert(&r.ident, &r.rename),
            UseTree::Glob(_) => {
                for (name, c) in ContractItem::ALL {
                    self.0.insert(Ident::new(name, Span::call_site()), c);
                }
                Ok(())
            }
            UseTree::Group(g) => g.items.iter().try_for_each(|t| self.tree(t)),
            UseTree::Path(p) => unsupported(p.span(), "this path in `diva_contracts`"),
        }
    }

    /// `name` names the item `item` of `diva-contracts`.
    fn insert(&mut self, item: &Ident, name: &Ident) -> Result<()> {
        match ContractItem::named(item) {
            Some(c) => {
                self.0.insert(name.clone(), c);
                Ok(())
            }
            None => unsupported(item.span(), "this item of `diva_contracts`"),
        }
    }

    /// The item of `diva-contracts` that `path` names.
    pub fn resolve(&self, path: &syn::Path) -> Option<ContractItem> {
        if let Some(x) = path.get_ident() {
            return self.0.get(x).copied();
        }
        match (path.leading_colon, path.segments.len()) {
            (None, 2) if path.segments[0].ident == "diva_contracts" => {
                ContractItem::named(&path.segments[1].ident)
            }
            _ => None,
        }
    }
}

/// The contract that the attributes `attrs` of the function `f` give, if one does. `params` are
/// the parameters of `f`. Doc comments are skipped. The other attributes are
/// unsupported.
pub fn contract(attrs: &[syn::Attribute], imports: &Imports, f: &Ident, params: &[Local]) -> Result<Option<Contract>> {
    let param = |x: &Ident| params.iter().position(|p| *x == p.name).map(Term::Local);
    let mut c = Contract { requires: Vec::new(), ensures: Vec::new() };
    for a in attrs {
        if a.path().is_ident("doc") {
            continue;
        }
        match imports.resolve(a.path()) {
            Some(ContractItem::Requires) => {
                let e = argument(a)?;
                let term = term(&e, &param, &format!("a parameter of `{f}`"))?;
                c.requires.push(Clause { span: e.span(), term });
            }
            Some(ContractItem::Ensures) => {
                let e = argument(a)?;
                // `|r| e`, where `r` is the result
                let syn::Expr::Closure(closure) = &e else {
                    return unsupported(e.span(), "this `ensures` (only `ensures(|r| e)`)");
                };
                let result = match closure.inputs.iter().collect::<Vec<_>>().as_slice() {
                    [syn::Pat::Ident(r)] => Some(&r.ident),
                    [syn::Pat::Wild(_)] => None,
                    _ => return unsupported(closure.inputs.span(), "these parameters (only `|r|` or `|_|`)"),
                };
                let names = |x: &Ident| if Some(x) == result { Some(Term::Result) } else { param(x) };
                let term = term(&closure.body, &names, &format!("a parameter of `{f}`, or its result"))?;
                c.ensures.push(Clause { span: closure.body.span(), term });
            }
            _ => return unsupported(a.span(), "this attribute (for now)"),
        }
    }
    let empty = c.requires.is_empty() && c.ensures.is_empty();
    Ok(if empty { None } else { Some(c) })
}

/// The expression `e` of the attribute `#[a(e)]`.
fn argument(a: &syn::Attribute) -> Result<syn::Expr> {
    a.parse_args().or_else(|_| unsupported(a.span(), "this argument (only an expression)"))
}

/// The terms of the names in scope.
pub type Names<'a> = dyn Fn(&Ident) -> Option<Term> + 'a;

/// The term of `e`, whose names are those of `names`. `scope` says what a name may be, for
/// the error on another name.
pub fn term(e: &syn::Expr, names: &Names, scope: &str) -> Result<Term> {
    let sub = |e: &syn::Expr| term(e, names, scope).map(Box::new);
    Ok(match e {
        syn::Expr::Paren(p) => return term(&p.expr, names, scope),
        syn::Expr::Group(g) => return term(&g.expr, names, scope),
        syn::Expr::Lit(l) => match &l.lit {
            Lit::Int(i) => Term::Int(i.base10_digits().to_string()),
            Lit::Bool(b) => Term::Bool(b.value),
            _ => return unsupported(e.span(), "this literal (only integers and booleans)"),
        },
        syn::Expr::Path(p) => match p.path.get_ident() {
            Some(x) if p.qself.is_none() => match names(x) {
                Some(t) => t,
                None => return error(e.span(), format!("`{x}` isn't {scope}")),
            },
            _ => return unsupported(e.span(), "this path in a contract"),
        },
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
