import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let check_range a = ...`, with its contract. -/
def check_range₄_fn : RecFun where
  name := ⟨4, "check_range"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.letin ⟨2, "b"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨0, "a"⟩) (.int 1000)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨3, "_"⟩ (.assert (.binop .le (.var ⟨2, "b"⟩) (.int 100000))) .unit))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ (isSInt32 a₀) ∧ ((0 ≤ a₀) ∧ (a₀ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, _, _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `check_range`. If the proof fails, write one by hand. -/
theorem check_range₄_body : check_range₄_fn.BodyOk .none [check_range₄_fn] := by
  intro va μ ⟨a₀, hva, hpre⟩
  subst hva
  simp [check_range₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `check_range` meets its contract: every call of `check_range` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem check_range₄_correct : check_range₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [check_range₄_fn]) (.cons .nil check_range₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (check_range 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [check_range₄_fn] (.letin ⟨6, "_"⟩ (.app (.var ⟨4, "check_range"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨4, "check_range"⟩, check_range₄_fn.clos)] μ := by
  simp [check_range₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (check_range 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨6, "_"⟩ (.app (.var ⟨4, "check_range"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨4, "check_range"⟩, check_range₄_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [check_range₄_fn]) (.cons .nil check_range₄_body) (top1_wp μ)
