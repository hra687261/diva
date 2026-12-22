import Diva.AbsInt.Aeval
import Diva.Frontend.Desugar
import Diva.Frontend.Resolve

/-!
# Entry points (trusted)

The analysis starts from the top-level code, which OCaml always runs. With `--entry f,g`,
`f` and `g` are also called after it (`withEntries`), with any arguments of their
parameters' types (`Ty.flat`), which trusts the frontend's types.
-/

namespace Diva.Ty

open AbsInt AbsDomain NumDomain

variable {A : Type} [NumDomain A]

/-- The integers from `lo` to `hi`. A join of `lo` and `hi` could leave out those between. -/
def rangeOf (lo hi : Int) : A := meet (assumeLe (const lo) top).2 (assumeLe top (const hi)).1

/-- The values of the type `t`. -/
partial def flat [Inhabited A] : Ty → Flat A
  -- a ref given by other code: any value, because the analysis describes a ref by the
  -- place of the program that creates it (see `withEntries`)
  | .ref _ => Flat.top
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

/-- The condition `c` of a `requires`, where the names of `m` are replaced by the names that
    `m` gives them. Such a condition binds no name (`Term.toExpr`). -/
def renameIn (m : List (Var × Var)) : Expr → Expr
  | .var x => .var ((m.lookup x).getD x)
  | .deref a => .deref (renameIn m a)
  | .binop op a b => .binop op (renameIn m a) (renameIn m b)
  | .ite a b c => .ite (renameIn m a) (renameIn m b) (renameIn m c)
  | .listLen a => .listLen (renameIn m a)
  | e => e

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

/-- The argument for a parameter of type `t`: the free name `a`, with the values of `t`.
    For a ref, a new ref at the site `s` (and `s + 1`, ... for a ref of a ref) that holds
    the argument for the type of its contents: the analysis knows a ref by the site that
    creates it, and its contents by the hint of that site. Also gives the next free site. -/
def argOf {A : Type} [AbsInt.NumDomain A] [Inhabited A] (a : Var) :
    Ty → Nat → Expr × Nat × AbsInt.Flat A
  | .ref t, s =>
    let (c, s', v) := argOf a t (s + 1)
    (.ref s c, s', v)
  | t, s => (.var a, s, t.flat)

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
    (`if c then f a b else ()`), since callers promise them. `l` has the positions of `e`. -/
def withEntries {A : Type} [AbsInt.NumDomain A] [Inhabited A] (fs : List String)
    (types : List (Var × Ty)) (next : Nat) (e : Expr) (l : Loc) :
    Except Entries.Error (LExpr × AbsInt.AEnv A) := do
  let fns := topFns e l
  let mut out : LExpr := ⟨e, l⟩
  let mut σ : AbsInt.AEnv A := []
  let mut site := e.sitesEnd
  let mut next := next
  for name in fs do
    -- the last declaration of `name`: the one that the end of the program sees. `name`
    -- comes from the command line, so it is a name of the source.
    let some (f, xs, _, reqs) := (fns.filter (·.1.name == name)).getLast?
      | throw (.noFunction name)
    let mut call := Expr.var f
    -- the parameters whose argument is a name: the `requires` may name them
    let mut names : List (Var × Var) := []
    for (x, i) in xs.zipIdx do
      let a : Var := ⟨next, s!"%{name}.{i}"⟩
      next := next + 1
      let (arg, nextSite, v) := argOf (A := A) a ((types.lookup x).getD .any) site
      site := nextSite
      call := .app call arg
      if arg matches .var _ then names := (x, a) :: names
      σ := σ ++ [(a, AbsInt.AVal.ofFlat v)]
    -- the `requires` on these parameters, on the arguments
    let conds := (reqs.filter fun c => (freeNames [] c).all fun y => (names.lookup y).isSome)
      |>.map (renameIn names)
    let guarded := match conds with
      | [] => call
      | c :: cs => .ite (cs.foldl (fun g c => .ite g c (.bool false)) c) call .unit
    out := atEnd guarded (.leaf Span.entry) out.expr out.loc
  return (out, σ)

end Diva
