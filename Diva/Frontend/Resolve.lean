import Diva.Frontend.Parser

/-!
# Names (trusted)

The frontends give the names of the source as strings (`Src.Item`). `Resolve` gives each
symbol its own `Var`, with an `id` no other symbol has. It is the only pass that looks at
scopes.

- Each binder (`fun x`, `let`, `let rec f x`, `x :: xs`, `try ... with k`, `E x`, each
  top-level declaration, each `_`) gets a new `Var`.
- A name is the `Var` of the innermost binder of that name. An unbound name gets one new
  `Var` for all its uses: running it gives the error `unbound`.
- The names that the frontends add, `%r`, `%rem`, `%noReturn` and `%uninit`, become
  `Var.overflow`, `Var.rem`, `Var.noReturn` and `Var.uninit`.
- A constructor gets one `Var` for all its uses, in the code and in the types. The
  frontends reject two constructors with the same name.
- Allocation sites (`Array.make`, `ref`) are numbered 0, 1, 2, ... in source order.
- A contract may name the parameters, the globals defined before (`let x = ref v`), and in
  `ensures` the result. The header `r = f x y` names them. Any other name is an error.
- A C loop invariant may name what is in scope in the loop body.
- The parameter types from a frontend (`TypeHint`) are keyed by the `Var` of each parameter.
-/

namespace Diva

/-- The type of a parameter, as a frontend gives it: the span of its `fun`, its name in the
    source, and its type. For the first parameter of a `let rec`, the span of the body.
    `Resolve` gives the types by the `Var` of each parameter. -/
structure TypeHint where
  start : Nat
  stop : Nat
  name : String
  ty : Src.Ty
  deriving Inhabited, Repr

/-- The program after the frontend: its top-level items, with their positions. -/
structure Program where
  items : List (Item × Loc)
  /-- The types of the parameters that the frontend gives (`TypeHint`). -/
  types : List (Var × Ty) := []
  /-- The first id that no name of the program has. A pass that adds names, such as
      `withEntries`, gives them the ids from `next` on. -/
  next : Nat
  deriving Inhabited

/-- The program as one expression, with its positions (`Item.toExpr`). -/
def Program.lexpr (p : Program) : LExpr :=
  ⟨Item.toExpr (p.items.map (·.1)), Item.toLoc p.items⟩

/-- The join points of C in the program (`ItemInfo.joins`). -/
def Program.joins (p : Program) : List Var :=
  p.items.flatMap (·.1.info.joins)

namespace Resolve

/-- The `Var`s of the names that the frontends add: `%r`, `%rem`, `%noReturn` and
    `%uninit`. -/
def markers : List Var := [Var.overflow, Var.rem, Var.noReturn, Var.uninit]

/-- The name of `x` in the messages and the files that DIVA writes. A name that the C
    frontend gives to a local that hides another one, `x%2`, is `x`. A loop `%loop%2` is
    `%loop`. The result `\result` of a contract of C is `result`. -/
def display (x : String) : String :=
  let x := if x.startsWith "\\" then (x.drop 1).toString else x
  match x.splitOn "%" with
  | "" :: n :: _ => "%" ++ n
  | n :: _ => n
  | [] => x

/-- The names in scope, innermost first, with their `Var`s. -/
abbrev Scope := List (String × Var)

/-- What the resolution of an item knows besides the scope. -/
structure Ctx where
  /-- The types of the parameters that the frontend gives. -/
  types : List TypeHint := []
  /-- The invariants of the loops of the item, by the name of their function. -/
  invariants : Src.Invariants := []

/-- What the resolution records. -/
structure State where
  /-- The next id. -/
  next : Nat := Var.firstId
  /-- The next allocation site. -/
  site : Nat := 0
  /-- The types of the parameters found so far. -/
  types : Array (Var × Ty) := #[]
  /-- The names without binder, with their `Var`s. -/
  free : List (String × Var) := []
  /-- The binders of the current item, innermost first. -/
  binders : List (String × Var) := []
  /-- The constructors seen so far, with their `Var`s. -/
  ctors : List (String × Var) := []
  /-- The invariants of the loops of the current item. -/
  invariants : Array (Var × List Term) := #[]

/-- The resolution, which may stop on an error: at a span if known, with a message. -/
abbrev M := StateT State (Except (Option Span × SrcError.Kind))

/-- A new `Var` for the name `x` of the source. -/
def fresh (x : String) : M Var :=
  modifyGet fun s => (⟨s.next, display x⟩, { s with next := s.next + 1 })

/-- The `Var` of a new binder of the name `x`: a new `Var`, or the `Var` of a marker. -/
def bind (x : String) : M Var := do
  if let some v := markers.find? (·.name == x) then return v
  let v ← fresh x
  modify fun s => { s with binders := (x, v) :: s.binders }
  return v

/-- The `Var` that the name `x` refers to in the scope `sc`. -/
def ref (sc : Scope) (x : String) : M Var := do
  if let some v := sc.lookup x then return v
  if let some v := (← get).free.lookup x then return v
  let v ← fresh x
  modify fun s => { s with free := (x, v) :: s.free }
  return v

/-- The `Var` of the constructor `c`: the same `Var` for every use of `c`, in every item.
    A constructor has no scope: the frontends reject two constructors with the same name. -/
def ctor (c : String) : M Var := do
  if let some v := (← get).ctors.lookup c then return v
  let v ← fresh c
  modify fun s => { s with ctors := (c, v) :: s.ctors }
  return v

/-- Records the type of the parameter `x` of `Var` `v`, if the frontend gives it: a type
    hint with the span `sp` and the name `x`. -/
def hint (ctx : Ctx) (sp : Span) (x : String) (v : Var) : M Unit :=
  match ctx.types.find? fun t => t.start == sp.start && t.stop == sp.stop && t.name == x with
  | some t => do
    let ty ← t.ty.mapM ctor
    modify fun s => { s with types := s.types.push (v, ty) }
  | none => pure ()

/-- A new allocation site. -/
def site : M Nat := modifyGet fun s => (s.site, { s with site := s.site + 1 })

/-- The term `t`, whose names are in the scope `sc`. `unknown` gives the error for a name
    that isn't in `sc`. -/
def term (sc : Scope) (unknown : String → Option Span × SrcError.Kind) (t : Src.Term) : M Term :=
  t.mapM fun x => match sc.lookup x with
    | some v => pure v
    | none => throw (unknown x)

mutual

/-- The expression `e` in the scope `sc`. `l` has the positions of `e`. -/
partial def expr (ctx : Ctx) (sc : Scope) : Src.Expr → Loc → M Expr
  | .var x, _ => return .var (← ref sc x)
  | .lam x b, l => do
    let v ← bind x
    hint ctx l.span x v
    return .lam v (← expr ctx ((x, v) :: sc) b (l.kid 0))
  | .letin x a b, l => do
    let a ← expr ctx sc a (l.kid 0)
    let v ← bind x
    return .letin v a (← expr ctx ((x, v) :: sc) b (l.kid 1))
  | .letrec f x b e, l => do
    let fv ← bind f
    let sc' := (f, fv) :: sc
    let b ← recBody ctx sc' f fv x b (l.kid 0)
    return .letrec fv b.1 b.2 (← expr ctx sc' e (l.kid 1))
  | e@(.letand ..), l => do
    -- each function of the group is in the scope of every body, and of the code after
    -- the group
    let names := e.group.1.map (·.1)
    let vs ← names.mapM bind
    group ctx (names.zip vs ++ sc) vs e l
  | .matchList s n x xs c, l => do
    let s ← expr ctx sc s (l.kid 0)
    let n ← expr ctx sc n (l.kid 1)
    let xv ← bind x
    let xsv ← bind xs
    return .matchList s n xv xsv (← expr ctx ((xs, xsv) :: (x, xv) :: sc) c (l.kid 2))
  | .tryw a k h, l => do
    let a ← expr ctx sc a (l.kid 0)
    let kv ← bind k
    return .tryw a kv (← expr ctx ((k, kv) :: sc) h (l.kid 1))
  | .ctorCase s c x h m, l => do
    let s ← expr ctx sc s (l.kid 0)
    let xv ← bind x
    let h ← expr ctx ((x, xv) :: sc) h (l.kid 1)
    return .ctorCase s (← ctor c) xv h (← expr ctx sc m (l.kid 2))
  | .alloc _ n v, l => do
    let s ← site
    return .alloc s (← expr ctx sc n (l.kid 0)) (← expr ctx sc v (l.kid 1))
  | .ref _ v, l => do
    let s ← site
    return .ref s (← expr ctx sc v (l.kid 0))
  | .int n, _ => pure (.int n)
  | .bool b, _ => pure (.bool b)
  | .unit, _ => pure .unit
  | .nil, _ => pure .nil
  | .app f a, l => return .app (← expr ctx sc f (l.kid 0)) (← expr ctx sc a (l.kid 1))
  | .ite c t e, l =>
    return .ite (← expr ctx sc c (l.kid 0)) (← expr ctx sc t (l.kid 1)) (← expr ctx sc e (l.kid 2))
  | .binop op a b, l => return .binop op (← expr ctx sc a (l.kid 0)) (← expr ctx sc b (l.kid 1))
  | .cons a b, l => return .cons (← expr ctx sc a (l.kid 0)) (← expr ctx sc b (l.kid 1))
  | .assert c, l => return .assert (← expr ctx sc c (l.kid 0))
  | .get a i, l => return .get (← expr ctx sc a (l.kid 0)) (← expr ctx sc i (l.kid 1))
  | .set a i v, l =>
    return .set (← expr ctx sc a (l.kid 0)) (← expr ctx sc i (l.kid 1)) (← expr ctx sc v (l.kid 2))
  | .len a, l => return .len (← expr ctx sc a (l.kid 0))
  | .listLen a, l => return .listLen (← expr ctx sc a (l.kid 0))
  | .deref r, l => return .deref (← expr ctx sc r (l.kid 0))
  | .assign r v, l => return .assign (← expr ctx sc r (l.kid 0)) (← expr ctx sc v (l.kid 1))
  | .ctor c v, l => return .ctor (← ctor c) (← expr ctx sc v (l.kid 0))
  | .raise v, l => return .raise (← expr ctx sc v (l.kid 0))
  | .field e i, l => return .field (← expr ctx sc e (l.kid 0)) i
  | .setField e i v, l =>
    return .setField (← expr ctx sc e (l.kid 0)) i (← expr ctx sc v (l.kid 1))
  | .record fs, l => return .record (← fs.mapIdxM fun i f => expr ctx sc f (l.kid i))

/-- The chain `e` of a group of functions, in the scope `sc` that has them all. `vs` are
    the `Var`s of the functions of the chain, in order. `l` has the positions of `e`. -/
partial def group (ctx : Ctx) (sc : Scope) (vs : List Var) : Src.Expr → Loc → M Expr
  | .letand f x b r, l => do
    let fv :: vs := vs | throw (some l.span, .noName f)
    let b ← recBody ctx sc f fv x b (l.kid 0)
    return .letand fv b.1 b.2 (← group ctx sc vs r (l.kid 1))
  | .letrec f x b e, l => do
    let fv :: _ := vs | throw (some l.span, .noName f)
    let b ← recBody ctx sc f fv x b (l.kid 0)
    return .letrec fv b.1 b.2 (← expr ctx sc e (l.kid 1))
  | e, l => expr ctx sc e l

/-- The parameter `x` and the body `b` of the function `f` defined by `let rec f x = b`,
    whose `Var` is `fv`, in the scope `sc` (where `f` is). `l` has the positions of `b`.
    If `f` is a loop of C with invariants, they are resolved in the scope of the body of
    `f`, after all its parameters. -/
partial def recBody (ctx : Ctx) (sc : Scope) (f : String) (fv : Var) (x : String)
    (b : Src.Expr) (l : Loc) : M (Var × Expr) := do
  let xv ← bind x
  hint ctx l.span x xv
  let b ← lamsThen ctx ((x, xv) :: sc) b l fun sc => do
    if let some ts := ctx.invariants.lookup f then
      let unknown (y : String) : Option Span × SrcError.Kind :=
        (some l.span, .invariantName y)
      if ts.any (!·.oldVars.isEmpty) then throw (some l.span, .oldInInvariant)
      let ts ← ts.mapM (term sc unknown)
      modify fun s => { s with invariants := s.invariants.push (fv, ts) }
  return (xv, b)

/-- The `fun`s at the start of `e`, then `k` on the scope of their body, then the body. `l`
    has the positions of `e`. -/
partial def lamsThen (ctx : Ctx) (sc : Scope) (e : Src.Expr) (l : Loc)
    (k : Scope → M Unit) : M Expr :=
  match e with
  | .lam y b => do
    let v ← bind y
    hint ctx l.span y v
    return .lam v (← lamsThen ctx ((y, v) :: sc) b (l.kid 0) k)
  | e => do
    k sc
    expr ctx sc e l

end

/-- The contract `sp` of the function `f`, whose parameters in the code have the names
    `xs` in the source and the `Var`s `vs`. `sc` is the scope of the declaration of `f`,
    and `refs` are the global variables defined before it. `l` has the positions of the
    declaration: an error without a clause is there. -/
def contract (f : String) (xs : List String) (vs : List Var) (refs : Scope) (l : Loc)
    (sp : Src.Spec) : M Spec := do
  let here (msg : SrcError.Kind) : Option Span × SrcError.Kind := (some l.span, msg)
  -- the function `g` of the file `a.ml` of an OCaml program is `A.g`
  if let some g := sp.name then
    if g != f && !f.endsWith ("." ++ g) then throw (here (.contractOf f g))
  -- the names of the parameters in the contract: those of its header, if it has one
  let hs := if sp.params.isEmpty then xs else sp.params
  if hs.length != vs.length then
    throw (here (.contractArity f hs.length vs.length))
  if hs.eraseDups.length != hs.length then
    throw (here (.contractSameName f))
  if hs.contains sp.result then
    throw (here (.contractResult f sp.result))
  let result ← fresh sp.result
  -- the parameters hide the global variables of the same name
  let params := hs.zip vs ++ refs
  let at_ (c : Clause String) (msg : SrcError.Kind) : Option Span × SrcError.Kind :=
    (c.span.getD l.span, msg)
  let requires ← sp.requires.mapM fun c => do
    return { term := ← term params (fun y => at_ c <|
      if y == sp.result then .requiresResult y else .notParam y f) c.term, span := c.span }
  let ensures ← sp.ensures.mapM fun c => do
    if c.term.oldVars.contains sp.result then throw (at_ c (.oldResult sp.result))
    return { term := ← term ((sp.result, result) :: params) (fun y => at_ c (.notParamOrResult y f sp.result)) c.term, span := c.span }
  return { result, requires, ensures }

/-- What the frontend knows about an item, with the `Var`s of the item: its loops and
    join points are binders of the item, which the C frontend names each with a name of
    its own. -/
def itemInfo (info : Src.ItemInfo) : M ItemInfo := do
  let s ← get
  let get? (x : String) : Option Var := s.binders.lookup x
  return {
    invariants := s.invariants.toList
    params := ← info.params.mapM (·.mapM ctor)
    result := ← info.result.mapM (·.mapM ctor)
    loops := ← info.loops.filterMapM fun (x, tys) => do
      match get? x with
      | some v => return some (v, ← tys.mapM (·.mapM ctor))
      | none => return none
    joins := info.joins.filterMap get? }

/-- The top-level item `i`, with its positions `l`, in the scope `sc`. `refs` are the global
    variables defined before it. `grp` are the functions of the group of `i`, with their
    `Var`s, if `i` is in a group `let rec ... and ...`. Also gives the scope after it, and
    the global variables after it. -/
def item (types : List TypeHint) (sc refs grp : Scope) :
    Src.Item × Loc → M ((Item × Loc) × Scope × Scope)
  | (.expr e info, l) => do
    modify fun s => { s with binders := [], invariants := #[] }
    let e ← expr { types, invariants := info.invariants } sc e l
    return ((.expr e (← itemInfo info), l), sc, refs)
  | (.decl b sp info, l) => do
    modify fun s => { s with binders := [], invariants := #[] }
    let ctx : Ctx := { types, invariants := info.invariants }
    -- a function of a group has its `Var` already. Its body sees the whole group.
    let fnVar (f : String) : M Var := do
      match grp.lookup f with
      | some v => pure v
      | none => bind f
    -- the declaration, the names of its parameters in the source, and their `Var`s
    let (b', f, xs, vs) ← match b with
      | .val f e => do
        let e' ← expr ctx sc e l
        let fv ← bind f
        pure (Binding.val fv e', f, (splitLams e).1, (splitLams e').1)
      | .recFn f x e => do
        let fv ← fnVar f
        let (xv, e') ← recBody ctx (grp ++ (f, fv) :: sc) f fv x e l
        pure (Binding.recFn fv xv e', f, x :: (splitLams e).1, xv :: (splitLams e').1)
      | .recAnd f x e => do
        let fv ← fnVar f
        let (xv, e') ← recBody ctx (grp ++ (f, fv) :: sc) f fv x e l
        pure (Binding.recAnd fv xv e', f, x :: (splitLams e).1, xv :: (splitLams e').1)
    let spec ← sp.mapM (contract f xs vs refs l)
    let refs := match b, b' with
      | .val x (.ref ..), .val v _ => (x, v) :: refs
      | _, _ => refs
    -- the arrays that the function writes, and the facts of the types, name its parameters
    let param := term (xs.zip vs) fun y => (some l.span, .notParam y f)
    let writes ← info.writes.mapM (·.mapM param)
    let facts ← info.facts.mapM param
    return ((.decl b' spec { ← itemInfo info with writes, facts }, l), (f, b'.name) :: sc, refs)

/-- The names of the functions of the group that starts with the first of the items `is`:
    the `recAnd`s, then the `recFn` that ends the group. Empty if the first item doesn't
    start a group. -/
def groupNames : List (Src.Item × Loc) → List String
  | (.decl (.recAnd f _ _) _ _, _) :: is => f :: lastNames is
  | _ => []
where
  /-- The rest of the group: more `recAnd`s, then one `recFn`. -/
  lastNames : List (Src.Item × Loc) → List String
    | (.decl (.recAnd f _ _) _ _, _) :: is => f :: lastNames is
    | (.decl (.recFn f _ _) _ _, _) :: _ => [f]
    | _ => []

/-- The program of the items `is`, with the types `types` that the frontend gives. -/
def program (types : List TypeHint) (is : List (Src.Item × Loc)) :
    Except (Option Span × SrcError.Kind) Program := do
  let go : M (List (Item × Loc)) := do
    let mut out := #[]
    let mut sc : Scope := []
    let mut refs : Scope := []
    -- the functions of the current group `let rec ... and ...`, with their `Var`s
    let mut grp : Scope := []
    for (i, n) in is.zipIdx do
      if grp.isEmpty then
        let names := groupNames (is.drop n)
        grp ← names.mapM fun f => do return (f, ← bind f)
      let (i', sc', refs') ← item types sc refs grp i
      out := out.push i'
      sc := sc'
      refs := refs'
      -- a `recFn` ends the group
      if let (.decl (.recFn ..) _ _, _) := i then grp := []
    return out.toList
  let (items, s) ← go.run {}
  return { items, types := s.types.toList, next := s.next }

end Resolve

/-- The program of the items `is` that a reader reads, after the frontend (`Resolve`).
    `types` are the types of the parameters that the frontend gives. -/
def programOf (is : List (Src.Item × Loc)) (types : List TypeHint := []) :
    Except SrcError Program :=
  (Resolve.program types is).mapError fun (sp, kind) =>
    { pos := sp.map (·.start), stop := sp.map (·.stop), kind }

/-- The program that `r` reads in `s`, after the frontend (`programOf`). -/
def Reader.program (r : Reader) (s : String) (types : List TypeHint := []) :
    Except SrcError Program := do
  programOf (← r s) types

/-- The top-level items that `r` reads in `s`: as in the source, and after the frontend.
    The oracles compare the items of the source, and prove the items after the frontend. -/
def Reader.both (r : Reader) (s : String) : Except SrcError (List Src.Item × List Item) := do
  let is ← r s
  let p ← programOf is
  return (is.map (·.1), p.items.map (·.1))

/-- The program read by `r`, as one expression, with its positions. -/
def Reader.lexpr (r : Reader) (s : String) : Except SrcError LExpr :=
  (r.program s).map (·.lexpr)

/-- The program read by `r`, as one expression (see `Reader.lexpr`). -/
def Reader.expr (r : Reader) (s : String) : Except SrcError Expr :=
  (r.lexpr s).map (·.expr)

/-- The top-level items read by `r`, after the frontend. -/
def Reader.items (r : Reader) (s : String) : Except SrcError (List Item) :=
  (r.program s).map (·.items.map (·.1))

/-- `x`, with an error as a message: `line:col: msg` in `s`, a text without a file. -/
private def inText (s : String) (x : Except SrcError α) : Except String α :=
  x.mapError (SourceMap.ofText s).error

/-- Parse a complete program, with its positions. -/
def parseLoc (s : String) : Except String LExpr := inText s (parseItemsLoc.lexpr s)

/-- Parse a complete program. -/
def parse (s : String) : Except String Expr := inText s (parseItemsLoc.expr s)

/-- Parse a complete program into its top-level items, with their contracts. -/
def parseItems (s : String) : Except String (List Item) := inText s (parseItemsLoc.items s)

end Diva
