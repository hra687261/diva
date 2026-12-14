import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let check_range a = ...`, with its contract. -/
def check_range₁₂_fn : RecFun where
  name := ⟨12, "check_range"⟩
  recursive := false
  x := ⟨8, "a"⟩
  body := (.letin ⟨10, "b"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨8, "a"⟩) (.int 1000)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨11, "_"⟩ (.assert (.binop .le (.var ⟨10, "b"⟩) (.int 100000))) .unit))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₈ : Int), arg0 = .int a₈ ∧ (isSInt32 a₈) ∧ ((0 ≤ a₈) ∧ (a₈ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, _, _ => ∃ (a₈ : Int), arg0 = .int a₈ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `check_range`. If the proof fails, write one by hand. -/
theorem check_range₁₂_body : check_range₁₂_fn.BodyOk .none [check_range₁₂_fn] := by
  intro va μ ⟨a₈, hva, hpre⟩
  subst hva
  simp [check_range₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `check_range` meets its contract: every call of `check_range` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem check_range₁₂_correct : check_range₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [check_range₁₂_fn]) (.cons .nil check_range₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (check_range 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [check_range₁₂_fn] (.letin ⟨14, "_"⟩ (.app (.var ⟨12, "check_range"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨12, "check_range"⟩, check_range₁₂_fn.clos)] μ := by
  simp [check_range₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (check_range 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨14, "_"⟩ (.app (.var ⟨12, "check_range"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨12, "check_range"⟩, check_range₁₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [check_range₁₂_fn]) (.cons .nil check_range₁₂_body) (top1_wp μ)
