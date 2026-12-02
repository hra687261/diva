import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the name of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun
  | "%loop" => some <| fun _ => {
      pre := fun
        | [arg₀] => ∃ (x : Int), arg₀ = .int x ∧ ((-2147483648) ≤ x) ∧ (x ≤ 2147483647)
        | _ => False
      post := fun _ res₀ => ∃ (result : Int), res₀ = .int result ∧ ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ (result ≤ 0) }
  | "%loop%2" => some <| fun _ => {
      pre := fun
        | [arg₀] => ∃ (x : Int), arg₀ = .int x ∧ ((-2147483648) ≤ x) ∧ (x ≤ 2147483647)
        | _ => False
      post := fun _ res₀ => ∃ (result : Int), res₀ = .int result ∧ ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ ((result ≤ 0) ∨ (result ≥ 1000)) }
  | _ => none

/-- `let halve x = ...`, with its contract. -/
def halve_fn : RecFun where
  name := "halve"
  f := none
  x := "x"
  body := (.letrec "%loop" "x" (.ite (.binop .gt (.var "x") (.int 0)) (.letin "x" (.letin "%r" (.binop .div (.var "x") (.int 2)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "%loop") (.var "x"))) (.letin "%call" .unit (.letin "x" (.var "x") (.var "x")))) (.app (.var "%loop") (.var "x")))
  ρ := []
  spec := {
    pre := fun
      | [arg₀] => ∃ (x : Int), arg₀ = .int x ∧ ((-2147483648) ≤ x) ∧ (x ≤ 2147483647)
      | _ => False
    post := fun
      | [arg₀], res₀ => ∃ (x : Int) (result : Int), arg₀ = .int x ∧ res₀ = .int result ∧
        ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ (result ≤ 0)
      | _, _ => False }

/-- The proof obligation of `halve`. If the proof fails, write one by hand. -/
theorem halve_body : halve_fn.BodyOk loopContracts [] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [halve_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- `halve` meets its contract: every call of `halve` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem halve_correct : halve_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := []) ⟨trivial, halve_body⟩

/-- `let grow x = ...`, with its contract. -/
def grow_fn : RecFun where
  name := "grow"
  f := none
  x := "x"
  body := (.letrec "%loop%2" "x" (.ite (.ite (.binop .gt (.var "x") (.int 0)) (.binop .lt (.var "x") (.int 1000)) (.bool false)) (.letin "x" (.letin "%r" (.binop .mul (.var "x") (.int 2)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "%loop%2") (.var "x"))) (.letin "%call" .unit (.letin "x" (.var "x") (.var "x")))) (.app (.var "%loop%2") (.var "x")))
  ρ := [("halve", halve_fn.clos)]
  spec := {
    pre := fun
      | [arg₀] => ∃ (x : Int), arg₀ = .int x ∧ ((-2147483648) ≤ x) ∧ (x ≤ 2147483647)
      | _ => False
    post := fun
      | [arg₀], res₀ => ∃ (x : Int) (result : Int), arg₀ = .int x ∧ res₀ = .int result ∧
        ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ ((result ≤ 0) ∨ (result ≥ 1000))
      | _, _ => False }

/-- The proof obligation of `grow`. If the proof fails, write one by hand. -/
theorem grow_body : grow_fn.BodyOk loopContracts [halve_fn] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [grow_fn, halve_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- `grow` meets its contract: every call of `grow` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem grow_correct : grow_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [halve_fn]) ⟨⟨trivial, halve_body⟩, grow_body⟩

/-- The proof obligation of the top-level expression `(let _ = (halve 37) in (grow 3))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [grow_fn, halve_fn] (.letin "_" (.app (.var "halve") (.int 37)) (.app (.var "grow") (.int 3))) (fun _ _ => True) [("grow", grow_fn.clos), ("halve", halve_fn.clos)] μ := by
  simp [grow_fn, halve_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let _ = (halve 37) in (grow 3))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin "_" (.app (.var "halve") (.int 37)) (.app (.var "grow") (.int 3))) (fun _ _ => True) [("grow", grow_fn.clos), ("halve", halve_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [grow_fn, halve_fn]) ⟨⟨trivial, halve_body⟩, grow_body⟩ (top1_wp μ)
