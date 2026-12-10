import Diva.Frontend.Resolve

/-!
# Equivalence of two functions (trusted)

`diva equiv A B --fn f`: `f` gives the same results in the programs `A` and `B`, which may
be in two languages.

`product` adds three functions, with the parameters of `f` in `A`. `prove` proves their
contracts:
- `f_equiv`: its body runs the bodies of `f` in `A` and in `B`, and compares their results.
  Its contract: on the arguments that satisfy the `requires` of `A`, the comparison gives
  `true`. So neither body fails, and the results are equal.
- `f_requires_a_b` and `f_requires_b_a`: their body is `()`. Their contracts: the `requires`
  of `A` gives that of `B`, and back. So both accept the same arguments.

The `ensures` aren't needed: equal results say more.

On the arguments that satisfy the `requires` of `A`:
- Neither body fails. Two failures don't count as equal results.
- A body that never returns proves nothing (partial correctness).
- An overflow is a failure, at the bound of each side.
- `B` runs in the store that `A` leaves.

Trusted: the product. A wrong product gives a theorem about other functions.

`f` can't be recursive yet: `prove` would use its contract, not its body.
-/

namespace Diva.Equiv

/-- The last non-recursive function named `fn` in `items`. -/
def findFn (fn : String) (items : List Item) :
    Option (Var × List Var × Expr × Option Spec × ItemInfo) :=
  items.reverse.findSome? fun
    | .decl (.val f e) sp info =>
      let (xs, body) := splitLams e
      if f.name == fn && !xs.isEmpty then some (f, xs, body, sp, info) else none
    | _ => none

/-- The items given to `prove`, and the names of the three functions that `product` adds. -/
structure Product where
  items : List Item
  equiv : Var
  requires : List Var

/-- The functions of `p` with the three functions of the top of the file added. The first
    `nA` items of `p` are those of `A`, the rest those of `B`. -/
def product (fn : String) (nA : Nat) (p : Program) : Except String Product := do
  let items := p.items.map (·.1)
  let some (_, xs, bodyA, spA, infoA) := findFn fn (items.take nA)
    | throw s!"the first program has no function `{fn}` that isn't recursive"
  let some (_, ys, bodyB, spB, infoB) := findFn fn (items.drop nA)
    | throw s!"the second program has no function `{fn}` that isn't recursive"
  if xs.length != ys.length then
    throw s!"`{fn}` doesn't have the same number of parameters in the two programs: \
      {xs.length} in the first, {ys.length} in the second"
  -- the parameters of `B` become those of `A`
  let rename (y : Var) : Var := ((ys.zip xs).lookup y).getD y
  let bodyB := (ys.zip xs).foldr (fun (y, x) e => .letin y (.var x) e) bodyB
  let reqA := (spA.map (·.requires)).getD []
  let reqB := ((spB.map (·.requires)).getD []).map fun c =>
    { c with term := Id.run (c.term.mapM (pure ∘ rename)) }
  let kinds := (spA.map (·.kinds)).getD [] ++
    ((spB.map (·.kinds)).getD []).map fun (y, k) => (rename y, k)
  let fresh (i : Nat) (name : String) : Var := ⟨p.next + i, name⟩
  let r := fresh 0 "r"
  -- the loops and join points of both bodies are in `f_equiv`
  let info : ItemInfo := {
    infoA with
    result := none
    invariants := infoA.invariants ++ infoB.invariants
    loops := infoA.loops ++ infoB.loops
    joins := infoA.joins ++ infoB.joins
    bareLoops := [] }
  let equiv : Item := .decl (.val (fresh 1 s!"{fn}_equiv") (lams xs (.binop .eq bodyA bodyB)))
    (some { result := r, requires := reqA, ensures := [{ term := .var r }],
            kinds := (r, .bool) :: kinds }) info
  -- the clauses `src` give the clauses `dst`
  let implies (i : Nat) (name : String) (src dst : List Clause) : Item :=
    .decl (.val (fresh i name) (lams xs .unit))
      (some { result := r, requires := src, ensures := dst, kinds })
      { infoA with result := none, invariants := [], loops := [], joins := [], bareLoops := [] }
  let decls := items.filter fun | .decl .. => true | .expr .. => false
  return {
    items := decls ++ [equiv, implies 2 s!"{fn}_requires_a_b" reqA reqB,
      implies 3 s!"{fn}_requires_b_a" reqB reqA]
    equiv := fresh 1 s!"{fn}_equiv"
    requires := [fresh 2 s!"{fn}_requires_a_b", fresh 3 s!"{fn}_requires_b_a"] }

end Diva.Equiv
