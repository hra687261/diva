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

/-- `let dist a = ...`, with its contract. -/
def dist₁₂_fn : RecFun where
  name := ⟨12, "dist"⟩
  recursive := false
  x := ⟨11, "a"⟩
  body := (.app (.var ⟨9, "abs"⟩) (.binop .sub (.var ⟨11, "a"⟩) (.int 10)))
  ρ := [(⟨9, "abs"⟩, abs₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₁ : Int), arg0 = .int a₁₁ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₁ : Int) (result₁₃ : Int), arg0 = .int a₁₁ ∧ res = .int result₁₃ ∧ (result₁₃ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `dist`. If the proof fails, write one by hand. -/
theorem dist₁₂_body : dist₁₂_fn.BodyOk .none [dist₁₂_fn, abs₉_fn] := by
  intro va μ ⟨a₁₁, hva, hpre⟩
  subst hva
  simp [dist₁₂_fn, abs₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist₁₂_correct : dist₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist₁₂_fn, abs₉_fn]) (.cons (.cons .nil abs₉_body) dist₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(dist 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dist₁₂_fn, abs₉_fn] (.app (.var ⟨12, "dist"⟩) (.int 3)) (fun _ _ => True) [(⟨12, "dist"⟩, dist₁₂_fn.clos), (⟨9, "abs"⟩, abs₉_fn.clos)] μ := by
  simp [dist₁₂_fn, abs₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(dist 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨12, "dist"⟩) (.int 3)) (fun _ _ => True) [(⟨12, "dist"⟩, dist₁₂_fn.clos), (⟨9, "abs"⟩, abs₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dist₁₂_fn, abs₉_fn]) (.cons (.cons .nil abs₉_body) dist₁₂_body) (top1_wp μ)
