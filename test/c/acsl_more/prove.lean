import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let fold x = ...`, with its contract. -/
def fold₈_fn : RecFun where
  name := ⟨8, "fold"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.ite (.binop .gt (.var ⟨6, "x"⟩) (.int 50)) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨6, "x"⟩) (.int 50)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨6, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ (isSInt32 x₆) ∧ ((0 ≤ x₆) ∧ (x₆ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (result₉ : Int), arg0 = .int x₆ ∧ res = .int result₉ ∧ (isSInt32 result₉) ∧ ((¬ (x₆ > 50)) ∨ (result₉ = (x₆ - 50))) ∧ ((¬ (x₆ ≤ 50)) ∨ (result₉ = x₆))
      | _, _, _, _ => False }

/-- The proof obligation of `fold`. If the proof fails, write one by hand. -/
theorem fold₈_body : fold₈_fn.BodyOk .none [fold₈_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [fold₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `fold` meets its contract: every call of `fold` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem fold₈_correct : fold₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [fold₈_fn]) (.cons .nil fold₈_body) (by simp)

/-- The proof obligation of the top-level expression `(fold 70)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [fold₈_fn] (.app (.var ⟨8, "fold"⟩) (.int 70)) (fun _ _ => True) [(⟨8, "fold"⟩, fold₈_fn.clos)] μ := by
  simp [fold₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(fold 70)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨8, "fold"⟩) (.int 70)) (fun _ _ => True) [(⟨8, "fold"⟩, fold₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [fold₈_fn]) (.cons .nil fold₈_body) (top1_wp μ)
