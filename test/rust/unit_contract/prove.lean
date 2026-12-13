import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let check_range a = ...`, with its contract. -/
def check_range₁₀_fn : RecFun where
  name := ⟨10, "check_range"⟩
  recursive := false
  x := ⟨6, "a"⟩
  body := (.letin ⟨8, "b"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨6, "a"⟩) (.int 1000)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨9, "_"⟩ (.assert (.binop .le (.var ⟨8, "b"⟩) (.int 100000))) .unit))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₆ : Int), arg0 = .int a₆ ∧ (isSInt32 a₆) ∧ ((0 ≤ a₆) ∧ (a₆ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, _, _ => ∃ (a₆ : Int), arg0 = .int a₆ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `check_range`. If the proof fails, write one by hand. -/
theorem check_range₁₀_body : check_range₁₀_fn.BodyOk .none [check_range₁₀_fn] := by
  intro va μ ⟨a₆, hva, hpre⟩
  subst hva
  simp [check_range₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `check_range` meets its contract: every call of `check_range` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem check_range₁₀_correct : check_range₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [check_range₁₀_fn]) (.cons .nil check_range₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (check_range 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [check_range₁₀_fn] (.letin ⟨12, "_"⟩ (.app (.var ⟨10, "check_range"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨10, "check_range"⟩, check_range₁₀_fn.clos)] μ := by
  simp [check_range₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (check_range 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨12, "_"⟩ (.app (.var ⟨10, "check_range"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨10, "check_range"⟩, check_range₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [check_range₁₀_fn]) (.cons .nil check_range₁₀_body) (top1_wp μ)
