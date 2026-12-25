//! The crate: its files, its modules, and what each name of a module refers to.
//!
//! The root file is the crate root (`main.rs` or `lib.rs`). `mod a;` in a file whose
//! modules are in the folder `d` is the file `d/a.rs` or `d/a/mod.rs`, and the modules of
//! `a` are in `d/a`. The modules of the root are in its folder. The files come in the
//! order of their `mod` items, depth first: the root, then the first module of the root,
//! then the modules of this module, and so on.
//!
//! Items marked `#[cfg(test)]` or `#[test]` are skipped.

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::fs;
use std::path::{Path, PathBuf};

use proc_macro2::Ident;
use syn::spanned::Spanned;
use syn::UseTree;

use crate::contract::ContractItem;
use crate::ir::{Error, FileError, FnId, Result, unsupported};

/// A file of the crate.
pub struct Source {
    pub path: String,
    pub text: String,
    pub ast: syn::File,
    /// The byte where the file starts in the text of all the files, joined in order, each
    /// one ending with a newline. DIVA reads the files this way.
    pub base: usize,
}

/// Why the files of the crate can't be read.
pub enum LoadError {
    /// A file can't be read.
    Io(String),
    /// An error at a place of the file `path`, whose text is `text`.
    At { path: String, text: String, error: Error },
}

/// The files of the crate whose root file is `root`. With `given`, the files of the
/// modules are those of `given`, in order: the files that a first call, without `given`,
/// gives after the root.
pub fn load(root: &str, given: Option<&[String]>) -> std::result::Result<Vec<Source>, LoadError> {
    let dir = Path::new(root).parent().map(Path::to_path_buf).unwrap_or_default();
    let mut loader = Loader { sources: Vec::new(), given: given.map(|g| g.iter()) };
    loader.file(root.to_string(), dir)?;
    Ok(loader.sources)
}

struct Loader<'g> {
    sources: Vec<Source>,
    given: Option<std::slice::Iter<'g, String>>,
}

impl Loader<'_> {
    /// Reads the file `path`, then the files of its modules, whose folder is `dir`.
    fn file(&mut self, path: String, dir: PathBuf) -> std::result::Result<(), LoadError> {
        let text = fs::read_to_string(&path).map_err(|e| LoadError::Io(format!("{path}: {e}")))?;
        let ast = match syn::parse_file(&text) {
            Ok(ast) => ast,
            Err(e) => {
                let error = Error { span: e.span(), msg: e.to_string() };
                return Err(LoadError::At { path, text, error });
            }
        };
        let mut mods = Vec::new();
        module_files(&ast.items, &dir, &mut mods);
        let base = self.sources.last().map_or(0, |s| s.base + with_newline(&s.text));
        self.sources.push(Source { path, text, ast, base });
        let index = self.sources.len() - 1;
        for (name, dir) in mods {
            let path = self.module_file(&name, &dir).map_err(|msg| {
                let s = &self.sources[index];
                let error = Error { span: name.span(), msg };
                LoadError::At { path: s.path.clone(), text: s.text.clone(), error }
            })?;
            self.file(path, dir.join(name.to_string()))?;
        }
        Ok(())
    }

    /// The file of `mod name;`, whose folder is `dir`, or why there is none.
    fn module_file(&mut self, name: &Ident, dir: &Path) -> std::result::Result<String, String> {
        if let Some(given) = &mut self.given {
            return given.next().cloned().ok_or_else(|| format!("no file is given for the module `{name}`"));
        }
        let file = dir.join(format!("{name}.rs"));
        let folder = dir.join(name.to_string()).join("mod.rs");
        [&file, &folder]
            .into_iter()
            .find(|p| p.is_file())
            .map(|p| p.to_string_lossy().into_owned())
            .ok_or_else(|| format!("no file `{}` or `{}` for the module `{name}`", file.display(), folder.display()))
    }
}

/// The size of `text` in the joined text: with a newline at its end if it has none and
/// isn't empty.
fn with_newline(text: &str) -> usize {
    text.len() + usize::from(!text.is_empty() && !text.ends_with('\n'))
}

/// The modules `mod a;` of `items`, in order, with the folder where their file is. The
/// modules of `mod b { ... }` are in `dir/b`.
fn module_files(items: &[syn::Item], dir: &Path, out: &mut Vec<(Ident, PathBuf)>) {
    for item in items {
        let syn::Item::Mod(m) = item else { continue };
        if is_test(&m.attrs) {
            continue;
        }
        match &m.content {
            None => out.push((m.ident.clone(), dir.to_path_buf())),
            Some((_, items)) => module_files(items, &dir.join(m.ident.to_string()), out),
        }
    }
}

/// The attributes `attrs` have `#[test]` or `#[cfg(test)]`: the item is skipped.
fn is_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("test")
            || (a.path().is_ident("cfg") && a.parse_args::<Ident>().is_ok_and(|x| x == "test"))
    })
}

/// A module: its index in `Crate::modules`. The root is `0`.
pub type ModId = usize;

/// What a name refers to.
#[derive(Clone, Copy)]
pub enum Def {
    Fn(FnId),
    Struct(StructId),
    Enum(EnumId),
    /// The variant `i` of an enum.
    Variant(EnumId, usize),
    Mod(ModId),
    /// The crate `diva_contracts`
    Contracts,
    /// An item of `diva_contracts`
    Contract(ContractItem),
    /// `Vec`
    Vec,
    /// A function of `Vec`
    VecFn(VecFn),
}

/// The functions of `Vec` that the frontend knows.
#[derive(Clone, Copy)]
pub enum VecFn {
    New,
    WithCapacity,
}

pub struct Module {
    pub parent: Option<ModId>,
    /// The file where the module is written.
    pub file: usize,
    /// The functions, the structs, the enums and the modules that it defines, and the names
    /// that it imports.
    pub names: HashMap<Ident, Def>,
}

/// A struct of the crate: its index in `Crate::structs`.
pub type StructId = usize;

/// A struct of the crate.
pub struct StructDef<'a> {
    pub module: ModId,
    pub item: &'a syn::ItemStruct,
}

/// An enum: its index in `Crate::enums`. `Option` and `Result` are the first two.
pub type EnumId = usize;
pub const OPTION: EnumId = 0;
pub const RESULT: EnumId = 1;

/// An enum.
pub struct EnumDef<'a> {
    /// Its module and its item, for an enum of the crate. `None` for `Option` and `Result`.
    pub item: Option<(ModId, &'a syn::ItemEnum)>,
    /// Its path from the root, such as `a::Shape`.
    pub name: String,
    /// The number of its type parameters.
    pub params: usize,
    /// The names of its variants.
    pub variants: Vec<String>,
}

impl EnumDef<'_> {
    /// `Option` (`Some(T)` or `None`) or `Result` (`Ok(T)` or `Err(E)`).
    fn std(name: &str, params: usize, variants: [&str; 2]) -> Self {
        EnumDef { item: None, name: name.to_string(), params, variants: variants.map(String::from).to_vec() }
    }
}

/// A function of the crate, or a function of an `impl` (a method, if it takes `self`).
pub struct FnDef<'a> {
    pub module: ModId,
    pub attrs: &'a [syn::Attribute],
    pub sig: &'a syn::Signature,
    pub block: &'a syn::Block,
    /// The span of the whole function.
    pub span: proc_macro2::Span,
    /// The type of its `impl`, if it is in one.
    pub owner: Option<Owner>,
    /// The path of the function from the root, such as `a::b::f`, or `a::S::f` in an `impl`.
    pub name: String,
    /// The function and its modules are `pub`: another crate may call it.
    pub public: bool,
}

/// The type of an `impl`: a struct or an enum of the crate.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Owner {
    Struct(StructId),
    Enum(EnumId),
}

impl Owner {
    fn def(self) -> Def {
        match self {
            Owner::Struct(s) => Def::Struct(s),
            Owner::Enum(e) => Def::Enum(e),
        }
    }
}

pub struct Crate<'a> {
    pub sources: &'a [Source],
    pub modules: Vec<Module>,
    pub functions: Vec<FnDef<'a>>,
    pub structs: Vec<StructDef<'a>>,
    pub enums: Vec<EnumDef<'a>>,
    /// The functions of the `impl`s, by their type and their name.
    pub methods: HashMap<(Owner, String), FnId>,
}

/// A name that `use` imports: `use path;`, `use path as name;` or `use path::*;`.
struct Import<'a> {
    module: ModId,
    path: Vec<&'a Ident>,
    leading_colon: bool,
    /// The name given to the item, or `None` for `*`.
    name: Option<&'a Ident>,
    span: proc_macro2::Span,
}

impl<'a> Crate<'a> {
    /// The modules and the functions of the files `sources`, from `load`, and the names
    /// that each module imports.
    pub fn new(sources: &'a [Source]) -> std::result::Result<Crate<'a>, FileError> {
        let enums = vec![EnumDef::std("Option", 1, ["Some", "None"]), EnumDef::std("Result", 2, ["Ok", "Err"])];
        let methods = HashMap::new();
        let crate_ = Crate { sources, modules: Vec::new(), functions: Vec::new(), structs: Vec::new(), enums, methods };
        let mut b = Builder { crate_, next: 0, imports: Vec::new(), impls: Vec::new() };
        b.file(0, None, String::new(), true)?;
        b.imports()?;
        b.impls()?;
        Ok(b.crate_)
    }

    /// What `path` refers to in the module `m`. With `leading_colon` (`::a::b`), the first
    /// name is a crate. `Self` is the type `this` of the `impl` around the code.
    fn resolve(&self, m: ModId, this: Option<Owner>, leading_colon: bool, path: &[&Ident]) -> Option<Def> {
        let (first, rest) = path.split_first()?;
        let mut d = if leading_colon {
            extern_crate(first)?
        } else if *first == "Self" {
            this?.def()
        } else if *first == "crate" {
            Def::Mod(0)
        } else if *first == "self" {
            Def::Mod(m)
        } else if *first == "super" {
            Def::Mod(self.modules[m].parent?)
        } else {
            match self.modules[m].names.get(*first) {
                Some(d) => *d,
                None => prelude(first).or_else(|| extern_crate(first))?,
            }
        };
        for x in rest {
            d = match d {
                Def::Mod(k) if *x == "super" => Def::Mod(self.modules[k].parent?),
                Def::Mod(k) => *self.modules[k].names.get(*x)?,
                Def::Contracts => Def::Contract(ContractItem::named(x)?),
                Def::Enum(e) => match self.enums[e].variants.iter().position(|v| *x == v) {
                    Some(i) => Def::Variant(e, i),
                    None => Def::Fn(*self.methods.get(&(Owner::Enum(e), x.to_string()))?),
                },
                Def::Struct(s) => Def::Fn(*self.methods.get(&(Owner::Struct(s), x.to_string()))?),
                Def::Vec if *x == "new" => Def::VecFn(VecFn::New),
                Def::Vec if *x == "with_capacity" => Def::VecFn(VecFn::WithCapacity),
                Def::Fn(_) | Def::Variant(..) | Def::Contract(_) | Def::Vec | Def::VecFn(_) => return None,
            };
        }
        Some(d)
    }

    /// What the path `p` refers to in the module `m`, where `Self` is `this`. A path with
    /// generic arguments refers to nothing.
    pub fn path(&self, m: ModId, this: Option<Owner>, p: &syn::Path) -> Option<Def> {
        if p.segments.iter().any(|s| !s.arguments.is_none()) {
            return None;
        }
        let names: Vec<&Ident> = p.segments.iter().map(|s| &s.ident).collect();
        self.resolve(m, this, p.leading_colon.is_some(), &names)
    }

    /// The item of `diva_contracts` that the path `p` refers to in the module `m`.
    pub fn contract_item(&self, m: ModId, p: &syn::Path) -> Option<ContractItem> {
        match self.path(m, None, p)? {
            Def::Contract(c) => Some(c),
            _ => None,
        }
    }
}

/// The building of a `Crate`.
struct Builder<'a> {
    crate_: Crate<'a>,
    /// The last file used so far by a `mod a;`.
    next: usize,
    /// The imports of the modules, read before the names that they refer to are known.
    imports: Vec<Import<'a>>,
    /// The `impl`s, with their module and their functions, read before the names of their
    /// types are known.
    impls: Vec<(ModId, &'a syn::ItemImpl, Vec<FnId>)>,
}

impl<'a> Builder<'a> {
    /// Adds the module of the file `file`, and its modules.
    fn file(&mut self, file: usize, parent: Option<ModId>, prefix: String, public: bool) -> std::result::Result<ModId, FileError> {
        let sources = self.crate_.sources;
        let ast = &sources[file].ast;
        if let Some(a) = ast.attrs.first() {
            return Err(error_in(file, a.span(), "attributes on a file"));
        }
        self.module(file, &ast.items, parent, prefix, public)
    }

    /// Adds the module whose items are `items`, in the file `file`, and its modules.
    fn module(
        &mut self,
        file: usize,
        items: &'a [syn::Item],
        parent: Option<ModId>,
        prefix: String,
        public: bool,
    ) -> std::result::Result<ModId, FileError> {
        let c = &mut self.crate_;
        let id = c.modules.len();
        c.modules.push(Module { parent, file, names: HashMap::new() });
        for item in items {
            match item {
                syn::Item::Fn(f) if is_test(&f.attrs) => {}
                syn::Item::Fn(f) => {
                    let c = &mut self.crate_;
                    let fid = c.functions.len();
                    let public = public && is_pub(&f.vis);
                    let name = format!("{prefix}{}", f.sig.ident);
                    let (attrs, sig, block, span, owner) = (&f.attrs[..], &f.sig, &*f.block, f.span(), None);
                    c.functions.push(FnDef { module: id, attrs, sig, block, span, owner, name, public });
                    c.modules[id].names.insert(f.sig.ident.clone(), Def::Fn(fid));
                }
                syn::Item::Struct(s) => {
                    let c = &mut self.crate_;
                    let sid = c.structs.len();
                    c.structs.push(StructDef { module: id, item: s });
                    c.modules[id].names.insert(s.ident.clone(), Def::Struct(sid));
                }
                syn::Item::Enum(e) => {
                    let c = &mut self.crate_;
                    let eid = c.enums.len();
                    let variants = e.variants.iter().map(|v| v.ident.to_string()).collect();
                    let (name, params) = (format!("{prefix}{}", e.ident), e.generics.params.len());
                    c.enums.push(EnumDef { item: Some((id, e)), name, params, variants });
                    c.modules[id].names.insert(e.ident.clone(), Def::Enum(eid));
                }
                syn::Item::Impl(i) => self.impl_(file, id, i, &prefix, public)?,
                syn::Item::Mod(m) if is_test(&m.attrs) => {}
                syn::Item::Mod(m) => {
                    if let Some(a) = m.attrs.first() {
                        return Err(error_in(file, a.span(), "attributes on a module"));
                    }
                    let prefix = format!("{prefix}{}::", m.ident);
                    let public = public && is_pub(&m.vis);
                    let child = match &m.content {
                        Some((_, items)) => self.module(file, items, Some(id), prefix, public)?,
                        None => {
                            self.next += 1;
                            self.file(self.next, Some(id), prefix, public)?
                        }
                    };
                    self.crate_.modules[id].names.insert(m.ident.clone(), Def::Mod(child));
                }
                syn::Item::Use(u) => {
                    let leading_colon = u.leading_colon.is_some();
                    flatten(id, &u.tree, leading_colon, &mut Vec::new(), &mut self.imports)
                        .map_err(|error| FileError { file, error })?;
                }
                _ => return Err(error_in(file, item.span(), "this item (for now, only functions, structs, enums, `impl`s, modules and `use`)")),
            }
        }
        Ok(id)
    }

    /// Adds the functions of the `impl` `i` of the module `m`, in the file `file`. Their
    /// names start with `prefix`, the path of `m`. Only `impl T`, without a trait or generics.
    fn impl_(&mut self, file: usize, m: ModId, i: &'a syn::ItemImpl, prefix: &str, public: bool) -> std::result::Result<(), FileError> {
        if let Some((t, _)) = &i.trait_ {
            return Err(error_in(file, t.span(), "an `impl` of a trait (for now)"));
        }
        if !i.generics.params.is_empty() || i.generics.where_clause.is_some() || i.unsafety.is_some() {
            return Err(error_in(file, i.generics.span(), "generic or `unsafe` `impl`s (for now)"));
        }
        let syn::Type::Path(ty) = &*i.self_ty else {
            return Err(error_in(file, i.self_ty.span(), "this type (only a struct or an enum of the crate)"));
        };
        let Some(last) = ty.path.segments.last() else {
            return Err(error_in(file, i.self_ty.span(), "this type (only a struct or an enum of the crate)"));
        };
        let mut fids = Vec::new();
        for item in &i.items {
            let syn::ImplItem::Fn(f) = item else {
                return Err(error_in(file, item.span(), "this item of an `impl` (only functions, for now)"));
            };
            let c = &mut self.crate_;
            fids.push(c.functions.len());
            let name = format!("{prefix}{}::{}", last.ident, f.sig.ident);
            let public = public && is_pub(&f.vis);
            let (attrs, sig, block, span) = (&f.attrs[..], &f.sig, &f.block, f.span());
            c.functions.push(FnDef { module: m, attrs, sig, block, span, owner: None, name, public });
        }
        self.impls.push((m, i, fids));
        Ok(())
    }

    /// Gives its type to each function of an `impl`, once the names of the types are known.
    fn impls(&mut self) -> std::result::Result<(), FileError> {
        let c = &mut self.crate_;
        for (m, i, fids) in &self.impls {
            let syn::Type::Path(ty) = &*i.self_ty else { unreachable!("checked by `impl_`") };
            let owner = match c.path(*m, None, &ty.path) {
                Some(Def::Struct(s)) => Owner::Struct(s),
                Some(Def::Enum(e)) => Owner::Enum(e),
                _ => {
                    let what = "this type (only a struct or an enum of the crate)";
                    return Err(error_in(c.modules[*m].file, i.self_ty.span(), what));
                }
            };
            for &f in fids {
                c.functions[f].owner = Some(owner);
                c.methods.insert((owner, c.functions[f].sig.ident.to_string()), f);
            }
        }
        Ok(())
    }

    /// Adds the names of the imports to their modules. An import may need the name of
    /// another one, so they are tried again until no import adds a name.
    fn imports(&mut self) -> std::result::Result<(), FileError> {
        let mut todo = std::mem::take(&mut self.imports);
        loop {
            let mut added = false;
            let mut left = Vec::new();
            for i in todo {
                let c = &mut self.crate_;
                match (c.resolve(i.module, None, i.leading_colon, &i.path), i.name) {
                    (Some(d), Some(x)) => {
                        c.modules[i.module].names.insert(x.clone(), d);
                        added = true;
                    }
                    // `use m::*;` copies the names of `m` known so far. `m` may get more
                    // names from its own imports, so the copy is done again.
                    (Some(d), None) => {
                        added |= self.glob(i.module, d);
                        left.push(i);
                    }
                    (None, _) => left.push(i),
                }
            }
            todo = left;
            if !added {
                break;
            }
        }
        let c = &self.crate_;
        match todo.iter().find(|i| c.resolve(i.module, None, i.leading_colon, &i.path).is_none()) {
            Some(i) => {
                let what = "this `use` (only the modules of the crate and `diva_contracts`)";
                Err(error_in(c.modules[i.module].file, i.span, what))
            }
            None => Ok(()),
        }
    }

    /// Adds the names of `d`, a module, an enum or `diva_contracts`, to the module `m`, except those
    /// that `m` already has. Gives whether a name was added.
    fn glob(&mut self, m: ModId, d: Def) -> bool {
        let c = &mut self.crate_;
        let names: Vec<(Ident, Def)> = match d {
            Def::Mod(k) => c.modules[k].names.iter().map(|(x, d)| (x.clone(), *d)).collect(),
            Def::Contracts => ContractItem::ALL
                .iter()
                .map(|(x, item)| (Ident::new(x, proc_macro2::Span::call_site()), Def::Contract(*item)))
                .collect(),
            Def::Enum(e) => (c.enums[e].variants.iter().enumerate())
                .map(|(i, v)| (Ident::new(v, proc_macro2::Span::call_site()), Def::Variant(e, i)))
                .collect(),
            Def::Fn(_) | Def::Struct(_) | Def::Variant(..) | Def::Contract(_) | Def::Vec | Def::VecFn(_) => Vec::new(),
        };
        let mut added = false;
        for (x, d) in names {
            if let Entry::Vacant(e) = c.modules[m].names.entry(x) {
                e.insert(d);
                added = true;
            }
        }
        added
    }
}

/// The names of the prelude of Rust that the frontend knows: `Option`, `Result`, their
/// variants and `Vec`.
fn prelude(x: &Ident) -> Option<Def> {
    Some(match x.to_string().as_str() {
        "Vec" => Def::Vec,
        "Option" => Def::Enum(OPTION),
        "Result" => Def::Enum(RESULT),
        "Some" => Def::Variant(OPTION, 0),
        "None" => Def::Variant(OPTION, 1),
        "Ok" => Def::Variant(RESULT, 0),
        "Err" => Def::Variant(RESULT, 1),
        _ => return None,
    })
}

/// The crate named `x`, other than the crate itself: only `diva_contracts`.
fn extern_crate(x: &Ident) -> Option<Def> {
    (*x == "diva_contracts").then_some(Def::Contracts)
}

fn is_pub(v: &syn::Visibility) -> bool {
    matches!(v, syn::Visibility::Public(_))
}

fn error_in(file: usize, span: proc_macro2::Span, what: &str) -> FileError {
    let msg = format!("DIVA doesn't support {what}");
    FileError { file, error: Error { span, msg } }
}

/// The imports of the `use` tree `t` of the module `m`, after the names `path`.
fn flatten<'a>(
    m: ModId,
    t: &'a UseTree,
    leading_colon: bool,
    path: &mut Vec<&'a Ident>,
    out: &mut Vec<Import<'a>>,
) -> Result<()> {
    let span = t.span();
    match t {
        UseTree::Path(p) => {
            path.push(&p.ident);
            flatten(m, &p.tree, leading_colon, path, out)?;
            path.pop();
        }
        // `use a::{self}` imports `a`
        UseTree::Name(n) if n.ident == "self" => match path.last() {
            Some(x) => out.push(Import { module: m, path: path.clone(), leading_colon, name: Some(x), span }),
            None => return unsupported(span, "`use self`"),
        },
        UseTree::Name(n) => {
            let mut full = path.clone();
            full.push(&n.ident);
            out.push(Import { module: m, path: full, leading_colon, name: Some(&n.ident), span });
        }
        UseTree::Rename(r) => {
            if r.rename == "_" {
                return unsupported(span, "`as _`");
            }
            let mut full = path.clone();
            full.push(&r.ident);
            out.push(Import { module: m, path: full, leading_colon, name: Some(&r.rename), span });
        }
        UseTree::Glob(_) => out.push(Import { module: m, path: path.clone(), leading_colon, name: None, span }),
        UseTree::Group(g) => {
            for t in &g.items {
                flatten(m, t, leading_colon, path, out)?;
            }
        }
    }
    Ok(())
}

