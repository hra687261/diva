import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let twice x = ...`, with its contract. -/
def twice_fn : RecFun where
  name := "twice"
  f := none
  x := "x"
  body := (.letin "%r" (.binop .mul (.var "x") (.int 2)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (x : Int), arg₀ = .int x ∧ (isSInt32 x) ∧ ((0 ≤ x) ∧ (x ≤ 1000))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (x : Int) (result : Int), arg₀ = .int x ∧ res₀ = .int result ∧ (isSInt32 result)
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice_body : twice_fn.BodyOk .none [] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [twice_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_correct : twice_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, twice_body⟩
