import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let abs x = ...`, with its contract. -/
def abs₉_fn : RecFun where
  name := ⟨9, "abs"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.ite (.binop .lt (.var ⟨8, "x"⟩) (.int 0)) (.binop .sub (.int 0) (.var ⟨8, "x"⟩)) (.var ⟨8, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (r₁₀ : Int), arg0 = .int x₈ ∧ res = .int r₁₀ ∧ ((r₁₀ ≥ 0) ∧ ((r₁₀ ≥ x₈) ∧ (r₁₀ ≥ (0 - x₈))))
      | _, _, _, _ => False }

/-- The proof obligation of `abs`. If the proof fails, write one by hand. -/
theorem abs₉_body : abs₉_fn.BodyOk .none [abs₉_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [abs₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `abs` meets its contract: every call of `abs` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem abs₉_correct : abs₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [abs₉_fn]) (.cons .nil abs₉_body) (by simp)

/-- The proof obligation of the top-level expression `(abs (0 - 7))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [abs₉_fn] (.app (.var ⟨9, "abs"⟩) (.binop .sub (.int 0) (.int 7))) (fun _ _ => True) [(⟨9, "abs"⟩, abs₉_fn.clos)] μ := by
  simp [abs₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(abs (0 - 7))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨9, "abs"⟩) (.binop .sub (.int 0) (.int 7))) (fun _ _ => True) [(⟨9, "abs"⟩, abs₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [abs₉_fn]) (.cons .nil abs₉_body) (top1_wp μ)
