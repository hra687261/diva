import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let inv d = ...`, with its contract. -/
def inv_fn : RecFun where
  name := "inv"
  f := none
  x := "d"
  body := (.letin "%r" (.binop .div (.int 100) (.var "d")) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (d : Int), arg₀ = .int d ∧ (isSInt32 d) ∧ (d ≠ 0)
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (d : Int) (result : Int), arg₀ = .int d ∧ res₀ = .int result ∧ (isSInt32 result)
      | _, _, _, _ => False }

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv_body : inv_fn.BodyOk .none [] := by
  intro va μ ⟨d, hva, hpre⟩
  subst hva
  simp [inv_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv_correct : inv_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, inv_body⟩

/-- `let one z = ...`, with its contract. -/
def one_fn : RecFun where
  name := "one"
  f := none
  x := "z"
  body := (.letin "%r" (.binop .add (.var "z") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))
  ρ := [("inv", inv_fn.clos)]
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (z : Int), arg₀ = .int z ∧ (isSInt32 z) ∧ (¬ (z ≠ 0))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (z : Int) (result : Int), arg₀ = .int z ∧ res₀ = .int result ∧ (isSInt32 result) ∧ (result = 1)
      | _, _, _, _ => False }

/-- The proof obligation of `one`. If the proof fails, write one by hand. -/
theorem one_body : one_fn.BodyOk .none [inv_fn] := by
  intro va μ ⟨z, hva, hpre⟩
  subst hva
  simp [one_fn, inv_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `one` meets its contract: every call of `one` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem one_correct : one_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv_fn]) ⟨⟨trivial, inv_body⟩, one_body⟩

/-- The proof obligation of the top-level expression `(let %r = ((one 0) + (inv 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [one_fn, inv_fn] (.letin "%r" (.binop .add (.app (.var "one") (.int 0)) (.app (.var "inv") (.int 0))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (fun _ _ => True) [("one", one_fn.clos), ("inv", inv_fn.clos)] μ := by
  simp [one_fn, inv_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(let %r = ((one 0) + (inv 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin "%r" (.binop .add (.app (.var "one") (.int 0)) (.app (.var "inv") (.int 0))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (fun _ _ => True) [("one", one_fn.clos), ("inv", inv_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [one_fn, inv_fn]) ⟨⟨trivial, inv_body⟩, one_body⟩ (top1_wp μ)
