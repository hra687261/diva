import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let square x = ...`, with its contract. -/
def square₉_fn : RecFun where
  name := ⟨9, "square"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.binop .mul (.var ⟨8, "x"⟩) (.var ⟨8, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (r₁₀ : Int), arg0 = .int x₈ ∧ res = .int r₁₀ ∧ (r₁₀ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `square`. If the proof fails, write one by hand. -/
theorem square₉_body : square₉_fn.BodyOk .none [square₉_fn] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [square₉_fn, wp, BinOp.denote, List.lookup, callEnv]
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- `square` meets its contract: every call of `square` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem square₉_correct : square₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [square₉_fn]) (.cons .nil square₉_body) (by simp)

/-- The proof obligation of the top-level expression `(square 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [square₉_fn] (.app (.var ⟨9, "square"⟩) (.int 3)) (fun _ _ => True) [(⟨9, "square"⟩, square₉_fn.clos)] μ := by
  simp [square₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(square 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨9, "square"⟩) (.int 3)) (fun _ _ => True) [(⟨9, "square"⟩, square₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [square₉_fn]) (.cons .nil square₉_body) (top1_wp μ)
