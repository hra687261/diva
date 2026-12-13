import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let double x = ...`, with its contract. -/
def double₇_fn : RecFun where
  name := ⟨7, "double"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.binop .add (.var ⟨6, "x"⟩) (.var ⟨6, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ (x₆ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (r₈ : Int), arg0 = .int x₆ ∧ res = .int r₈ ∧ (r₈ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₇_body : double₇_fn.BodyOk .none [double₇_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [double₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₇_correct : double₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₇_fn]) (.cons .nil double₇_body) (by simp)

/-- `let quad x = ...`, with its contract. -/
def quad₁₀_fn : RecFun where
  name := ⟨10, "quad"⟩
  recursive := false
  x := ⟨9, "x"⟩
  body := (.app (.var ⟨7, "double"⟩) (.app (.var ⟨7, "double"⟩) (.var ⟨9, "x"⟩)))
  ρ := [(⟨7, "double"⟩, double₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₉ : Int), arg0 = .int x₉ ∧ (x₉ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₉ : Int) (r₁₁ : Int), arg0 = .int x₉ ∧ res = .int r₁₁ ∧ (r₁₁ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₁₀_body : quad₁₀_fn.BodyOk .none [quad₁₀_fn, double₇_fn] := by
  intro va μ ⟨x₉, hva, hpre⟩
  subst hva
  simp [quad₁₀_fn, double₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₁₀_correct : quad₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₁₀_fn, double₇_fn]) (.cons (.cons .nil double₇_body) quad₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(quad 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [quad₁₀_fn, double₇_fn] (.app (.var ⟨10, "quad"⟩) (.int 3)) (fun _ _ => True) [(⟨10, "quad"⟩, quad₁₀_fn.clos), (⟨7, "double"⟩, double₇_fn.clos)] μ := by
  simp [quad₁₀_fn, double₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(quad 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨10, "quad"⟩) (.int 3)) (fun _ _ => True) [(⟨10, "quad"⟩, quad₁₀_fn.clos), (⟨7, "double"⟩, double₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [quad₁₀_fn, double₇_fn]) (.cons (.cons .nil double₇_body) quad₁₀_body) (top1_wp μ)
