import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let fold x = ...`, with its contract. -/
def fold₁₀_fn : RecFun where
  name := ⟨10, "fold"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.ite (.binop .gt (.var ⟨8, "x"⟩) (.int 50)) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨8, "x"⟩) (.int 50)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨8, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (isSInt32 x₈) ∧ ((0 ≤ x₈) ∧ (x₈ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (result₁₁ : Int), arg0 = .int x₈ ∧ res = .int result₁₁ ∧ (isSInt32 result₁₁) ∧ ((¬ (x₈ > 50)) ∨ (result₁₁ = (x₈ - 50))) ∧ ((¬ (x₈ ≤ 50)) ∨ (result₁₁ = x₈))
      | _, _, _, _ => False }

/-- The proof obligation of `fold`. If the proof fails, write one by hand. -/
theorem fold₁₀_body : fold₁₀_fn.BodyOk .none [fold₁₀_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [fold₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `fold` meets its contract: every call of `fold` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem fold₁₀_correct : fold₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [fold₁₀_fn]) (.cons .nil fold₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(fold 70)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [fold₁₀_fn] (.app (.var ⟨10, "fold"⟩) (.int 70)) (fun _ _ => True) [(⟨10, "fold"⟩, fold₁₀_fn.clos)] μ := by
  simp [fold₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(fold 70)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨10, "fold"⟩) (.int 70)) (fun _ _ => True) [(⟨10, "fold"⟩, fold₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [fold₁₀_fn]) (.cons .nil fold₁₀_body) (top1_wp μ)
