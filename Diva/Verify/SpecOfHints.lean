import Diva.Verify.Prove
import Diva.AbsInt.Infer
import Diva.AbsInt.ItvDomain

/-!
# Inferring contracts from the analysis (untrusted)

`diva prove --infer` gives each top-level function without a contract the contract
that the analysis infers for it (`diva hints`):
- `requires`: the interval of each parameter, such as `acc >= 0`;
- `ensures`: the interval of the result, for a recursive function, such as
  `result >= 0`. The analysis infers the result only for recursive functions.

`diva prove` then proves these contracts like the ones that the user writes. Nothing
here is trusted: a wrong contract is a proof that fails.

The analysis keys its hints by the names that `resolve` gives (`acc#2`), and
`diva prove` uses the names of the source (`acc`). `topDecls` matches the two: the
top-level declarations are in the same order in both.
-/

namespace Diva.SpecOfHints

open AbsInt

/-- The terms that say that the integer `x` is in the interval `i`, such as
    `x >= 0`. `none` if `i` is empty. -/
def boundTerms (x : String) : Itv → Option (List Term)
  | .bot => none
  | .range lo hi =>
    let low := match lo with | .fin n => [Term.binop .ge (.var x) (.int n)] | _ => []
    let high := match hi with | .fin n => [Term.binop .le (.var x) (.int n)] | _ => []
    some (low ++ high)

/-- The terms that say that `x` is in `a`, if `a` contains only integers. `none` if
    `a` may also be another kind of value (a boolean, a list, ...), or nothing. -/
def intTerms (x : String) (a : Flat Itv) : Option (List Term) :=
  if a.tt || a.ff || a.unit || a.list || a.fn || a.loc || a.ctor then none
  else boundTerms x a.int

/-- The top-level declarations of the program `e` after `resolve`, in order. For a
    function: its name if it can call itself, and the names of its parameters. `none`
    for a declaration that isn't a function, and for `;; e`. -/
def topDecls : Expr → List (Option (Option String × List String))
  | .letrec f x b e₂ => some (some f, x :: (splitLams b).1) :: topDecls e₂
  | .letin _ (.lam x b) e₂ => some (none, x :: (splitLams b).1) :: topDecls e₂
  | .letin _ _ e₂ => none :: topDecls e₂
  | _ => []

/-- The contract that the hints `H` give to the declaration `b`. `f` and `xs` are the
    names of the recursive function and of the parameters after `resolve`. `none` if
    a parameter may be something other than an integer. -/
def contractOf (H : Hints Itv) (b : Binding) (f : Option String) (xs : List String) :
    Option Spec := do
  let (x, rest) ← match b with
    | .recFn _ x e => some (x, (splitLams e).1)
    | .val _ (.lam x e) => some (x, (splitLams e).1)
    | .val _ _ => none
  let params := x :: rest
  let requires ← (params.zip xs).mapM fun (p, p') => intTerms p (H.param p')
  let ensures := match f with
    | some f' => (intTerms "result" (H.result f')).getD []
    | none => []
  return { requires := requires.flatten, ensures }

/-- `items`, where each function without a contract gets a contract, and the names of
    these functions. The contract comes from abstract interpretation:
    the intervals that `inferHints` (`diva hints`) infers for the parameters and the
    result become `requires` and `ensures`. `depth` is that of `inferHints`. -/
def inferContracts (items : List Item) (depth : Nat := 5) : List Item × List String :=
  let e := (resolve [] (Item.toExpr items)).run' {}
  let H := inferHints ([] : AEnv Itv) e (depth := depth)
  let pairs := (items.zip (topDecls e)).map fun (i, d) =>
    match i, d with
    | .decl b none invs, some (f, xs) =>
      match contractOf H b f xs with
      | some sp => (Item.decl b (some sp) invs, [b.name])
      | none => (i, [])
    | _, _ => (i, [])
  -- the items after the last declaration (`;; e` at the end) are kept as they are
  (pairs.map (·.1) ++ items.drop pairs.length, pairs.flatMap (·.2))

/-- A call of the function of the item `i` on each argument of the types of its
    parameters, and the values of these arguments. The arguments are free names
    `%f.0`, `%f.1`, ..., and their values are those of the types (`Ty.flat`). `none` if
    the types of the parameters aren't known. -/
def entryCall (i : Item) : Option (Expr × AEnv Itv) :=
  match i with
  | .decl b _ info =>
    if info.params.isEmpty then none
    else
      let args := info.params.zipIdx.map fun (ty, k) =>
        let a := s!"%{b.name}.{k}"
        match ty with
        | .unit => (Expr.unit, [])
        | ty => (Expr.var a, [(a, AVal.ofFlat (ty.flat : Flat Itv))])
      some (args.foldl (fun f (a, _) => .app f a) (.var b.name), args.flatMap (·.2))
  | .expr .. => none

/-- `items`, where each loop without a `loop invariant` gets the intervals that
    `inferHints` infers for its locals. Each function is also called on all the values of
    its parameter types (`entryCall`), so the intervals hold for every call that satisfies
    the `requires`. -/
def inferInvariants (items : List Item) (depth : Nat := 5) : List Item :=
  let entries := items.filterMap entryCall
  let program := items ++ entries.map fun (c, _) => Item.expr c {}
  let e := (resolve [] (Item.toExpr program)).run' {}
  let H := inferHints (entries.flatMap (·.2)) e (depth := depth)
  -- the invariant of each loop: the intervals of its parameters, by its name in the source
  let found := (Prove.cLoops e).map fun (ln, x, b) =>
    let terms := (x :: (splitLams b).1).flatMap fun p =>
      ((intTerms (sourceName p) (H.param p)).getD [])
    (sourceName ln, terms)
  items.map fun i =>
    -- the loops of `i` that have no invariant
    let code := match i with
      | .decl (.val _ e) _ _ | .decl (.recFn _ _ e) _ _ | .expr e _ => e
    let added := (Prove.cLoops code).filterMap fun (ln, _, _) =>
      if (i.invariants.lookup ln).isSome then none
      else match found.lookup ln with
        | some ts@(_ :: _) => some (ln, ts)
        | _ => none
    match i with
    | .decl b sp info => .decl b sp { info with invariants := info.invariants ++ added }
    | .expr e info => .expr e { info with invariants := info.invariants ++ added }

end Diva.SpecOfHints
