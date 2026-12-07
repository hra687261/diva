import Diva.AbsInt.Aeval
import Diva.Frontend.Desugar

/-!
# Entry points (untrusted)

The check starts from the top-level code, which OCaml always runs. With `--entry f,g`,
`f` and `g` are also called after it (`withEntries`), with any arguments of their
parameters' OCaml types (`Ty`), which trusts the OCaml type checker.
-/

namespace Diva

/-- The type of a parameter, as a frontend gives it: the span of its `fun`, its name in the
    source, and its type. For the first parameter of a `let rec`, the span of the body.
    `Resolve` gives the types by the `Var` of each parameter. -/
structure TypeHint where
  start : Nat
  stop : Nat
  name : String
  ty : Ty
  deriving Inhabited, Repr

namespace Ty

open AbsInt AbsDomain NumDomain

variable {A : Type} [NumDomain A]

/-- The values of the type `t`. -/
partial def flat [Inhabited A] : Ty → Flat A
  -- a ref given by other code: any value, because the analysis describes a ref by the
  -- place of the program that creates it (see `withEntries`)
  | .ref _ => Flat.top
  | .int => Flat.ofInt AbsDomain.top
  | .range lo hi => Flat.ofInt (AbsDomain.join (const lo) (const hi))
  | .machine t => Flat.ofInt (AbsDomain.join (const t.min) (const t.max))
  | .bool => Flat.bools true true
  | .unit => Flat.unitV
  | .ctor => Flat.ctorV
  | .fn => Flat.fnV
  | .list t => { Flat.listV with elem := some t.flat }
  | .tuple ts =>
    let ws := ts.map flat
    let tag := s!"%{ts.length}"
    let elem := ws.foldl Flat.join Flat.bot
    let comps : Flat A := { Flat.listV with
      items := some ws
      elem := some elem
      len := const ws.length }
    { Flat.bot with ctors := [tag], args := [(tag, comps)] }
  | .variant cs =>
    { Flat.bot with
      ctors := cs.map (·.1)
      args := cs.map fun (c, t) => (c, (t.map flat).getD Flat.unitV) }
  | .any => Flat.top

end Ty

/-- The first allocation site that `e` doesn't use: after those of its refs and arrays. -/
partial def ExprOf.sitesEnd (e : ExprOf α) : Nat :=
  let here := match e with
    | .ref s _ | .alloc s _ _ => s + 1
    | _ => 0
  e.kids.foldl (fun n k => max n k.sitesEnd) here

/-- The conditions of the `requires` of the function `a` (`fun x -> ... -> body`): the
    checks `let %requires = assert c in` at the start of its body (`BindingOf.withRequires`). -/
def requiresOf : Expr → List Expr
  | .lam _ b => requiresOf b
  | .letin x (.assert c) r => if x == Var.requires then c :: requiresOf r else []
  | _ => []

/-- The condition `c` of a `requires`, where the names of `m` are replaced by the names that
    `m` gives them. Such a condition binds no name (`TermOf.toExpr`). -/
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

/-- `e`, then a call of each function of `fs`, with free names as arguments. `σ` gives
    these names the values of the types `types` of the parameters (from `Resolve`). A
    parameter that is a ref gets a new ref (`argOf`). `l` has the positions of `e`. The
    free names get the ids from `next` on: no name of `e` has them.

    A contract says what the callers of the function promise. So the call is made only if
    the arguments satisfy the `requires` of the function: `if c then f a b else ()`. The
    analysis then knows `c` in the call. -/
def withEntries {A : Type} [AbsInt.NumDomain A] [Inhabited A] (fs : List String)
    (types : List (Var × Ty)) (next : Nat) (e : Expr) (l : Loc) :
    Except String (LExpr × AbsInt.AEnv A) := do
  let fns := topFns e l
  let mut out : LExpr := ⟨e, l⟩
  let mut σ : AbsInt.AEnv A := []
  let mut site := e.sitesEnd
  let mut next := next
  for name in fs do
    -- the last declaration of `name`: the one that the end of the program sees. `name`
    -- comes from the command line, so it is a name of the source.
    let some (f, xs, _, reqs) := (fns.filter (·.1.name == name)).getLast?
      | throw s!"no top-level function `{name}`"
    let mut call := ExprOf.var f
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
    out := atEnd guarded (.leaf Span.prelude) out.expr out.loc
  return (out, σ)

end Diva
