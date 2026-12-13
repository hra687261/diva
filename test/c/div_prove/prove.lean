import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let share a = ...`, with its contract. -/
def share₉_fn : RecFun where
  name := ⟨9, "share"⟩
  recursive := false
  x := ⟨6, "a"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 100) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "a"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₆ : Int), arg0 = .int a₆ ∧ (isSInt32 a₆) ∧ ((0 ≤ a₆) ∧ (a₆ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₆ : Int) (result₁₀ : Int), arg0 = .int a₆ ∧ res = .int result₁₀ ∧ (isSInt32 result₁₀) ∧ ((0 ≤ result₁₀) ∧ (result₁₀ ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `share`. If the proof fails, write one by hand. -/
theorem share₉_body : share₉_fn.BodyOk .none [share₉_fn] := by
  intro va μ ⟨a₆, hva, hpre⟩
  subst hva
  simp [share₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `share` meets its contract: every call of `share` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem share₉_correct : share₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [share₉_fn]) (.cons .nil share₉_body) (by simp)

/-- The proof obligation of the top-level expression `(share 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [share₉_fn] (.app (.var ⟨9, "share"⟩) (.int 3)) (fun _ _ => True) [(⟨9, "share"⟩, share₉_fn.clos)] μ := by
  simp [share₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(share 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨9, "share"⟩) (.int 3)) (fun _ _ => True) [(⟨9, "share"⟩, share₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [share₉_fn]) (.cons .nil share₉_body) (top1_wp μ)
