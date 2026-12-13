import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let inv x = ...`, with its contract. -/
def inv₇_fn : RecFun where
  name := ⟨7, "inv"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.binop .div (.int 100) (.var ⟨6, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ (x₆ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (r₈ : Int), arg0 = .int x₆ ∧ res = .int r₈ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₇_body : inv₇_fn.BodyOk .none [inv₇_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [inv₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₇_correct : inv₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₇_fn]) (.cons .nil inv₇_body) (by simp)

/-- The proof obligation of the top-level expression `(inv 0)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [inv₇_fn] (.app (.var ⟨7, "inv"⟩) (.int 0)) (fun _ _ => True) [(⟨7, "inv"⟩, inv₇_fn.clos)] μ := by
  simp [inv₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(inv 0)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨7, "inv"⟩) (.int 0)) (fun _ _ => True) [(⟨7, "inv"⟩, inv₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [inv₇_fn]) (.cons .nil inv₇_body) (top1_wp μ)
