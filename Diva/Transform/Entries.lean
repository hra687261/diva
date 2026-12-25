import Diva.AbsInt.Aeval
import Diva.Frontend.Desugar
import Diva.Frontend.Resolve

/-!
# Entry points (trusted)

The analysis starts from the top-level code, which OCaml always runs. With `--entry f,g`,
`f` and `g` are also called after it (`withEntries`), with any arguments of their
parameters' types (`Ty.flat`), which trusts the frontend's types. Ref and array arguments
are new, not the program's own.
-/

namespace Diva.Ty

open AbsInt AbsDomain NumDomain

variable {A : Type} [NumDomain A]

/-- The integers from `lo` to `hi`. A join of `lo` and `hi` could leave out those between. -/
def rangeOf (lo hi : Int) : A := meet (assumeLe (const lo) top).2 (assumeLe top (const hi)).1

/-- The integers from `0`, such as the lengths of arrays. -/
def nonneg : A := (assumeLe (const 0) top).2

/-- The values of the type `t`. -/
partial def flat [Inhabited A] : Ty → Flat A
  -- a ref or an array given by other code: any value, because the analysis describes them
  -- by the place of the program that creates them (see `withEntries`)
  | .ref _ | .array .. => Flat.top
  | .int => Flat.ofInt AbsDomain.top
  | .range lo hi => Flat.ofInt (rangeOf lo hi)
  | .machine t => Flat.ofInt (rangeOf t.min t.max)
  | .bool => Flat.bools true true
  | .unit => Flat.unitV
  | .ctor => Flat.ctorV
  | .fn => Flat.fnV
  | .list t => { Flat.listV with elem := some t.flat }
  -- a record: each field gets the values of its type
  | .record ts => { Flat.bot with record := true, fields := some (ts.map flat) }
  | .variant cs =>
    { Flat.bot with
      ctors := cs.map (·.1)
      args := cs.map fun (c, t) => (c, (t.map flat).getD Flat.unitV) }
  | .any => Flat.top

end Diva.Ty

namespace Diva

/-- The first allocation site that `e` doesn't use: after those of its refs and arrays. -/
partial def Expr.sitesEnd (e : Expr α) : Nat :=
  let here := match e with
    | .ref s _ | .alloc s _ _ => s + 1
    | _ => 0
  e.kids.foldl (fun n k => max n k.sitesEnd) here

/-- The conditions of the `requires` of the function `a` (`fun x -> ... -> body`): the
    checks `let %requires = assert c in` at the start of its body (`Binding.withRequires`). -/
def requiresOf : Expr → List Expr
  | .lam _ b => requiresOf b
  | .letin x (.assert c) r => if x == Var.requires then c :: requiresOf r else []
  | _ => []

/-- The condition `c` of a `requires` or a fact, where the parameters are replaced by the
    arguments that `m` gives them. A field of a record written out is that field, and the
    length of a new array is its length. Such a condition binds no name (`Term.toExpr`). -/
def substIn (m : List (Var × Expr)) : Expr → Expr
  | .var x => (m.lookup x).getD (.var x)
  | .deref a => .deref (substIn m a)
  | .binop op a b => .binop op (substIn m a) (substIn m b)
  | .ite a b c => .ite (substIn m a) (substIn m b) (substIn m c)
  | .listLen a => .listLen (substIn m a)
  | .field a i => match substIn m a with
    | .record es => es[i]?.getD (.field (.record es) i)
    | a' => .field a' i
  | .len a => match substIn m a with
    | .alloc _ n _ => n
    | a' => .len a'
  | e => e

/-- `c` is made of names, integers and booleans, with operations and `if`s: it allocates
    nothing, so it can guard a call. -/
def isCond : Expr → Bool
  | .var _ | .int _ | .bool _ => true
  | .binop _ a b => isCond a && isCond b
  | .ite a b c => isCond a && isCond b && isCond c
  | .listLen a | .deref a => isCond a
  | _ => false

/-- The top-level functions of `e`, with their parameters and the conditions of their
    `requires`. `l` has the positions of `e`: the span of each function is that of its
    declaration. -/
def topFns : Expr → Loc → List (Var × List Var × Span × List Expr)
  | .letrec f x b r, l | .letand f x b r, l =>
    (f, x :: lamParams b, l.span, requiresOf b) :: topFns r (l.kid 1)
  | .letin f a r, l =>
    (if lamParams a |>.isEmpty then [] else [(f, lamParams a, l.span, requiresOf a)]) ++
      topFns r (l.kid 1)
  | _, _ => []

/-- `e` defines a function at its top level: by `let rec`, or by `let` as a function. -/
def definesFn : Expr → Bool
  | .letrec .. | .letand .. => true
  | .letin _ a r => !(lamParams a).isEmpty || definesFn r
  | _ => false

/-- `e` with `let _ = c in` right after its last top-level function. The code after that
    function may always fail, and then `c` would never run. `lc` has the positions of `c`,
    and `l` those of `e`. -/
def atEnd (c : Expr) (lc : Loc) : Expr → Loc → LExpr
  | .letrec f x b r, l =>
    let r' := atEnd c lc r (l.kid 1)
    ⟨.letrec f x b r'.expr, .node l.span [l.kid 0, r'.loc]⟩
  | .letand f x b r, l =>
    let r' := atEnd c lc r (l.kid 1)
    ⟨.letand f x b r'.expr, .node l.span [l.kid 0, r'.loc]⟩
  | .letin x a r, l =>
    if definesFn (.letin x a r) then
      let r' := atEnd c lc r (l.kid 1)
      ⟨.letin x a r'.expr, .node l.span [l.kid 0, r'.loc]⟩
    else ⟨.letin Var.wild c (.letin x a r), .node l.span [lc, l]⟩
  | r, l => ⟨.letin Var.wild c r, .node l.span [lc, l]⟩

/-- What `argOf` gives as it goes: the next id and the next site, the values of the free
    names, and the site of the arrays of each type of elements. -/
structure Args (A : Type) where
  next : Nat
  site : Nat
  σ : AbsInt.AEnv A := []
  arrays : List (Ty × Nat) := []

/-- The argument for a parameter `x` of type `t`: a free name, a new ref, a new array
    (length `x.len`, elements `x.elem`) or a record of arguments. Arrays with the same element
    type share a site, since the caller may pass the same array twice. -/
partial def argOf {A : Type} [AbsInt.NumDomain A] [Inhabited A] (x : String) :
    Ty → StateM (Args A) Expr
  | .ref t => do
    let s ← modifyGet fun st => (st.site, { st with site := st.site + 1 })
    return .ref s (← argOf x t)
  | .array t n => do
    let s ← match (← get).arrays.lookup t with
      | some s => pure s
      | none => modifyGet fun st =>
        (st.site, { st with site := st.site + 1, arrays := (t, st.site) :: st.arrays })
    let len ← match n with
      | some n => pure (.int n)
      | none => name s!"{x}.len" (AbsInt.Flat.ofInt Ty.nonneg)
    return .alloc s len (← argOf s!"{x}.elem" t)
  -- a record: each field is an argument, `x.0`, `x.1`, ...
  | .record ts => return .record (← ts.zipIdx.mapM fun (t, i) => argOf s!"{x}.{i}" t)
  | t => name x t.flat
where
  /-- A new free name `x` with the values `v`. -/
  name (x : String) (v : AbsInt.Flat A) : StateM (Args A) Expr :=
    modifyGet fun st => (.var ⟨st.next, x⟩,
      { st with next := st.next + 1, σ := st.σ ++ [(⟨st.next, x⟩, AbsInt.AVal.ofFlat v)] })

/-- Why `withEntries` fails: the program has no top-level function `name`. -/
inductive Entries.Error where
  | noFunction (name : String)
  deriving BEq

/-- The text of `e`. -/
def Entries.Error.msg : Entries.Error → String
  | .noFunction name => s!"no top-level function `{name}`"

/-- `e`, then a call of each function of `fs` on free names. `σ` gives these names the
    values of their parameter types `types` (a ref gets a new ref, `argOf`). The free names
    get ids from `next` on. Each call is made only if its arguments satisfy the `requires`
    and the facts of the types that `facts` gives each function (`if c then f a b else ()`),
    since callers promise them. `l` has the positions of `e`. -/
def withEntries {A : Type} [AbsInt.NumDomain A] [Inhabited A] (fs : List String)
    (types : List (Var × Ty)) (facts : List (Var × List Expr)) (next : Nat) (e : Expr) (l : Loc) :
    Except Entries.Error (LExpr × AbsInt.AEnv A) := do
  let fns := topFns e l
  let mut out : LExpr := ⟨e, l⟩
  let mut st : Args A := { next, site := e.sitesEnd }
  for name in fs do
    -- the last declaration of `name`: the one that the end of the program sees. `name`
    -- comes from the command line, so it is a name of the source.
    let some (f, xs, _, reqs) := (fns.filter (·.1.name == name)).getLast?
      | throw (.noFunction name)
    let mut call := Expr.var f
    let mut args : List (Var × Expr) := []
    for (x, i) in xs.zipIdx do
      let (arg, st') := (argOf s!"%{name}.{i}" ((types.lookup x).getD .any)).run st
      st := st'
      call := .app call arg
      args := (x, arg) :: args
    -- the `requires` and the facts, on the free names of the arguments
    let free := args.flatMap fun (_, a) => freeNames [] a
    let conds := (reqs ++ (facts.lookup f).getD []).map (substIn args) |>.filter fun c =>
      isCond c && (freeNames [] c).all free.contains
    let guarded := match conds with
      | [] => call
      | c :: cs => .ite (cs.foldl (fun g c => .ite g c (.bool false)) c) call .unit
    out := atEnd guarded (.leaf Span.entry) out.expr out.loc
  return (out, st.σ)

end Diva
