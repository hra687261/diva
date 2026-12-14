import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let square x = ...`, with its contract. -/
def square₈_fn : RecFun where
  name := ⟨8, "square"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.binop .mul (.var ⟨7, "x"⟩) (.var ⟨7, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (r₉ : Int), arg0 = .int x₇ ∧ res = .int r₉ ∧ (r₉ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `square`. If the proof fails, write one by hand. -/
theorem square₈_body : square₈_fn.BodyOk .none [square₈_fn] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [square₈_fn, wp, BinOp.denote, List.lookup, callEnv]
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- `square` meets its contract: every call of `square` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem square₈_correct : square₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [square₈_fn]) (.cons .nil square₈_body) (by simp)

/-- The proof obligation of the top-level expression `(square 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [square₈_fn] (.app (.var ⟨8, "square"⟩) (.int 3)) (fun _ _ => True) [(⟨8, "square"⟩, square₈_fn.clos)] μ := by
  simp [square₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(square 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨8, "square"⟩) (.int 3)) (fun _ _ => True) [(⟨8, "square"⟩, square₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [square₈_fn]) (.cons .nil square₈_body) (top1_wp μ)
