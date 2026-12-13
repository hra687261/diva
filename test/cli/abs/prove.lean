import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let abs x = ...`, with its contract. -/
def abs₇_fn : RecFun where
  name := ⟨7, "abs"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.ite (.binop .lt (.var ⟨6, "x"⟩) (.int 0)) (.binop .sub (.int 0) (.var ⟨6, "x"⟩)) (.var ⟨6, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (r₈ : Int), arg0 = .int x₆ ∧ res = .int r₈ ∧ ((r₈ ≥ 0) ∧ ((r₈ ≥ x₆) ∧ (r₈ ≥ (0 - x₆))))
      | _, _, _, _ => False }

/-- The proof obligation of `abs`. If the proof fails, write one by hand. -/
theorem abs₇_body : abs₇_fn.BodyOk .none [abs₇_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [abs₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `abs` meets its contract: every call of `abs` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem abs₇_correct : abs₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [abs₇_fn]) (.cons .nil abs₇_body) (by simp)

/-- `let dist a = ...`, with its contract. -/
def dist₁₀_fn : RecFun where
  name := ⟨10, "dist"⟩
  recursive := false
  x := ⟨9, "a"⟩
  body := (.app (.var ⟨7, "abs"⟩) (.binop .sub (.var ⟨9, "a"⟩) (.int 10)))
  ρ := [(⟨7, "abs"⟩, abs₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₉ : Int), arg0 = .int a₉ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₉ : Int) (result₁₁ : Int), arg0 = .int a₉ ∧ res = .int result₁₁ ∧ (result₁₁ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `dist`. If the proof fails, write one by hand. -/
theorem dist₁₀_body : dist₁₀_fn.BodyOk .none [dist₁₀_fn, abs₇_fn] := by
  intro va μ ⟨a₉, hva, hpre⟩
  subst hva
  simp [dist₁₀_fn, abs₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist₁₀_correct : dist₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist₁₀_fn, abs₇_fn]) (.cons (.cons .nil abs₇_body) dist₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(dist 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dist₁₀_fn, abs₇_fn] (.app (.var ⟨10, "dist"⟩) (.int 3)) (fun _ _ => True) [(⟨10, "dist"⟩, dist₁₀_fn.clos), (⟨7, "abs"⟩, abs₇_fn.clos)] μ := by
  simp [dist₁₀_fn, abs₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(dist 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨10, "dist"⟩) (.int 3)) (fun _ _ => True) [(⟨10, "dist"⟩, dist₁₀_fn.clos), (⟨7, "abs"⟩, abs₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dist₁₀_fn, abs₇_fn]) (.cons (.cons .nil abs₇_body) dist₁₀_body) (top1_wp μ)
