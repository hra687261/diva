import Diva.Verify.Prove
import Diva.AbsInt.Infer
import Diva.AbsInt.ItvUnion
import Diva.Transform.Entries

/-!
# Inferring contracts from the analysis (untrusted)

`diva prove --infer` gives each top-level function without a contract the contract
that the analysis infers for it (`diva hints`):
- `requires`: the interval of each parameter, such as `acc >= 0`;
- `ensures`: the interval of the result, for a recursive function, such as
  `result >= 0`. The analysis infers the result only for recursive functions.

`diva prove` then proves these contracts like the ones that the user writes. Nothing
here is trusted: a wrong contract is a proof that fails.
-/

namespace Diva.SpecOfHints

open AbsInt

/-- The terms that say that the integer `x` is in the interval `i`, such as
    `x >= 0`. `none` if `i` is empty. -/
def boundTerms (x : Var) : Itv → Option (List Term)
  | .bot => none
  | .range lo hi =>
    let low := match lo with | .fin n => [TermOf.binop .ge (.var x) (.int n)] | _ => []
    let high := match hi with | .fin n => [TermOf.binop .le (.var x) (.int n)] | _ => []
    some (low ++ high)

/-- The terms that say that `x` is in `a`, if `a` contains only integers. `none` if
    `a` may also be another kind of value (a boolean, a list, ...), or nothing. -/
def intTerms (x : Var) (a : Flat ItvUnion) : Option (List Term) :=
  if a.tt || a.ff || a.unit || a.list || a.fn || a.loc || a.ctor then none
  else boundTerms x a.int.hull

/-- The contract that the hints `H` give to the declaration `b`. `none` if `b` isn't a
    function, or if a parameter may be something other than an integer. -/
def contractOf (H : Hints ItvUnion) (b : Binding) : Option Spec := do
  let (f, x, rest) ← match b with
    | .recFn f x e => some (some f, x, (splitLams e).1)
    -- a function of a group: no hints yet
    | .recAnd .. => none
    | .val _ (.lam x e) => some (none, x, (splitLams e).1)
    | .val _ _ => none
  let requires ← (x :: rest).mapM fun p => intTerms p (H.param p)
  let ensures := match f with
    | some f => (intTerms Var.result (H.result f)).getD []
    | none => []
  let clause (term : Term) : Clause := { term }
  return { Spec.empty with requires := requires.flatten.map clause, ensures := ensures.map clause }

/-- `items`, where each function without a contract gets a contract, and the names of
    these functions. The contract comes from abstract interpretation:
    the intervals that `inferHints` (`diva hints`) infers for the parameters and the
    result become `requires` and `ensures`. `inference` holds the settings of `inferHints`. -/
def inferContracts (items : List Item) (inference : InferOptions := {}) : List Item × List Var :=
  let H := inferHints ([] : AEnv ItvUnion) (Item.toExpr items) (inference := inference)
  let pairs := items.map fun i =>
    match i with
    | .decl b none info =>
      match contractOf H b with
      | some sp => (ItemOf.decl b (some sp) info, [b.name])
      | none => (i, [])
    | _ => (i, [])
  (pairs.map (·.1), pairs.flatMap (·.2))

/-- A call of the function of the item `i` on each argument of the types of its
    parameters, and the values of these arguments. The arguments are free names
    `%f.0`, `%f.1`, ..., with the ids from `next` on, and their values are those of the
    types (`TyOf.flat`). Also gives the next free id. `none` if the types of the
    parameters aren't known. -/
def entryCall (next : Nat) (i : Item) : Option (Expr × AEnv ItvUnion × Nat) :=
  match i with
  | .decl b _ info =>
    if info.params.isEmpty then none
    else
      let args := info.params.zipIdx.map fun (ty, k) =>
        let a : Var := ⟨next + k, s!"%{b.name.name}.{k}"⟩
        match ty with
        | .unit => (ExprOf.unit, [])
        | ty => (ExprOf.var a, [(a, AVal.ofFlat (ty.flat : Flat ItvUnion))])
      some (args.foldl (fun f (a, _) => .app f a) (.var b.name), args.flatMap (·.2),
        next + info.params.length)
  | .expr .. => none

/-- `items`, where each loop without a `loop invariant` gets the intervals that
    `inferHints` infers for its locals. Each function is also called on all the values of
    its parameter types (`entryCall`), so the intervals hold for every call that satisfies
    the `requires`. `next` is the first id that no name of `items` has. -/
def inferInvariants (items : List Item) (next : Nat) (inference : InferOptions := {}) : List Item :=
  let (entries, _) := items.foldl (fun (acc, n) i => match entryCall n i with
    | some (c, σ, n') => (acc ++ [(c, σ)], n')
    | none => (acc, n)) (([] : List (Expr × AEnv ItvUnion)), next)
  let program := items ++ entries.map fun (c, _) => ItemOf.expr c {}
  let H := inferHints (entries.flatMap (·.2)) (Item.toExpr program) (inference := inference)
  items.map fun i =>
    let code := match i with
      | .decl (.val _ e) _ _ | .decl (.recFn _ _ e) _ _ | .decl (.recAnd _ _ e) _ _
      | .expr e _ => e
    -- the loops of `i` that have no invariant, with the intervals of their parameters
    let added := (Prove.cLoops (Prove.loopFns i) code).filterMap fun (ln, x, b) =>
      if (i.invariants.lookup ln).isSome then none
      else match (x :: (splitLams b).1).flatMap fun p => (intTerms p (H.param p)).getD [] with
        | ts@(_ :: _) => some (ln, ts)
        | [] => none
    match i with
    | .decl b sp info => .decl b sp { info with invariants := info.invariants ++ added }
    | .expr e info => .expr e { info with invariants := info.invariants ++ added }

end Diva.SpecOfHints
