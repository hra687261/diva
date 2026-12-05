import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let share a = ...`, with its contract. -/
def share_fn : RecFun where
  name := "share"
  f := none
  x := "a"
  body := (.letin "%r" (.binop .div (.int 100) (.letin "%r" (.binop .add (.var "a") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (a : Int), arg₀ = .int a ∧ (isSInt32 a) ∧ ((0 ≤ a) ∧ (a ≤ 100))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (a : Int) (result : Int), arg₀ = .int a ∧ res₀ = .int result ∧ (isSInt32 result) ∧ ((0 ≤ result) ∧ (result ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `share`. If the proof fails, write one by hand. -/
theorem share_body : share_fn.BodyOk .none [] := by
  intro va μ ⟨a, hva, hpre⟩
  subst hva
  simp [share_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `share` meets its contract: every call of `share` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem share_correct : share_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, share_body⟩

/-- The proof obligation of the top-level expression `(share 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [share_fn] (.app (.var "share") (.int 3)) (fun _ _ => True) [("share", share_fn.clos)] μ := by
  simp [share_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(share 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var "share") (.int 3)) (fun _ _ => True) [("share", share_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [share_fn]) ⟨trivial, share_body⟩ (top1_wp μ)
