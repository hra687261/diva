import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let abs x = ...`, with its contract. -/
def abs₈_fn : RecFun where
  name := ⟨8, "abs"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.ite (.binop .lt (.var ⟨7, "x"⟩) (.int 0)) (.binop .sub (.int 0) (.var ⟨7, "x"⟩)) (.var ⟨7, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (r₉ : Int), arg0 = .int x₇ ∧ res = .int r₉ ∧ ((r₉ ≥ 0) ∧ ((r₉ ≥ x₇) ∧ (r₉ ≥ (0 - x₇))))
      | _, _, _, _ => False }

/-- The proof obligation of `abs`. If the proof fails, write one by hand. -/
theorem abs₈_body : abs₈_fn.BodyOk .none [abs₈_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [abs₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `abs` meets its contract: every call of `abs` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem abs₈_correct : abs₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [abs₈_fn]) (.cons .nil abs₈_body) (by simp)

/-- The proof obligation of the top-level expression `(abs (0 - 7))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [abs₈_fn] (.app (.var ⟨8, "abs"⟩) (.binop .sub (.int 0) (.int 7))) (fun _ _ => True) [(⟨8, "abs"⟩, abs₈_fn.clos)] μ := by
  simp [abs₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(abs (0 - 7))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨8, "abs"⟩) (.binop .sub (.int 0) (.int 7))) (fun _ _ => True) [(⟨8, "abs"⟩, abs₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [abs₈_fn]) (.cons .nil abs₈_body) (top1_wp μ)
