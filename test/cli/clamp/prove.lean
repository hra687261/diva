import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clamp x = ...`, with its contract. -/
def clamp₇_fn : RecFun where
  name := ⟨7, "clamp"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.ite (.binop .lt (.var ⟨6, "x"⟩) (.int 0)) (.int 0) (.ite (.binop .gt (.var ⟨6, "x"⟩) (.int 100)) (.int 100) (.var ⟨6, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (r₈ : Int), arg0 = .int x₆ ∧ res = .int r₈ ∧ ((r₈ ≥ 0) ∧ (r₈ ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₇_body : clamp₇_fn.BodyOk .none [clamp₇_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [clamp₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₇_correct : clamp₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₇_fn]) (.cons .nil clamp₇_body) (by simp)

/-- The proof obligation of the top-level expression `(clamp 150)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [clamp₇_fn] (.app (.var ⟨7, "clamp"⟩) (.int 150)) (fun _ _ => True) [(⟨7, "clamp"⟩, clamp₇_fn.clos)] μ := by
  simp [clamp₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(clamp 150)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨7, "clamp"⟩) (.int 150)) (fun _ _ => True) [(⟨7, "clamp"⟩, clamp₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [clamp₇_fn]) (.cons .nil clamp₇_body) (top1_wp μ)
