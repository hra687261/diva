import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let share a = ...`, with its contract. -/
def share₁₀_fn : RecFun where
  name := ⟨10, "share"⟩
  recursive := false
  x := ⟨7, "a"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 100) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "a"⟩) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₇ : Int), arg0 = .int a₇ ∧ (isSInt32 a₇) ∧ ((0 ≤ a₇) ∧ (a₇ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₇ : Int) (result₁₁ : Int), arg0 = .int a₇ ∧ res = .int result₁₁ ∧ (isSInt32 result₁₁) ∧ ((0 ≤ result₁₁) ∧ (result₁₁ ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `share`. If the proof fails, write one by hand. -/
theorem share₁₀_body : share₁₀_fn.BodyOk .none [share₁₀_fn] := by
  intro va μ ⟨a₇, hva, hpre⟩
  subst hva
  simp [share₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `share` meets its contract: every call of `share` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem share₁₀_correct : share₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [share₁₀_fn]) (.cons .nil share₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(share 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [share₁₀_fn] (.app (.var ⟨10, "share"⟩) (.int 3)) (fun _ _ => True) [(⟨10, "share"⟩, share₁₀_fn.clos)] μ := by
  simp [share₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(share 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨10, "share"⟩) (.int 3)) (fun _ _ => True) [(⟨10, "share"⟩, share₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [share₁₀_fn]) (.cons .nil share₁₀_body) (top1_wp μ)
