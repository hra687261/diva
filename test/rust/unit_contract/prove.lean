import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let check_range a = ...`, with its contract. -/
def check_range₁₁_fn : RecFun where
  name := ⟨11, "check_range"⟩
  recursive := false
  x := ⟨7, "a"⟩
  body := (.letin ⟨9, "b"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨7, "a"⟩) (.int 1000)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨10, "_"⟩ (.assert (.binop .le (.var ⟨9, "b"⟩) (.int 100000))) .unit))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₇ : Int), arg0 = .int a₇ ∧ (isSInt32 a₇) ∧ ((0 ≤ a₇) ∧ (a₇ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, _, _ => ∃ (a₇ : Int), arg0 = .int a₇ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `check_range`. If the proof fails, write one by hand. -/
theorem check_range₁₁_body : check_range₁₁_fn.BodyOk .none [check_range₁₁_fn] := by
  intro va μ ⟨a₇, hva, hpre⟩
  subst hva
  simp [check_range₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `check_range` meets its contract: every call of `check_range` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem check_range₁₁_correct : check_range₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [check_range₁₁_fn]) (.cons .nil check_range₁₁_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (check_range 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [check_range₁₁_fn] (.letin ⟨13, "_"⟩ (.app (.var ⟨11, "check_range"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨11, "check_range"⟩, check_range₁₁_fn.clos)] μ := by
  simp [check_range₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (check_range 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨13, "_"⟩ (.app (.var ⟨11, "check_range"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨11, "check_range"⟩, check_range₁₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [check_range₁₁_fn]) (.cons .nil check_range₁₁_body) (top1_wp μ)
