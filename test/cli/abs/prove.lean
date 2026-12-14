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

/-- `let dist a = ...`, with its contract. -/
def dist₁₁_fn : RecFun where
  name := ⟨11, "dist"⟩
  recursive := false
  x := ⟨10, "a"⟩
  body := (.app (.var ⟨8, "abs"⟩) (.binop .sub (.var ⟨10, "a"⟩) (.int 10)))
  ρ := [(⟨8, "abs"⟩, abs₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₀ : Int), arg0 = .int a₁₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₀ : Int) (result₁₂ : Int), arg0 = .int a₁₀ ∧ res = .int result₁₂ ∧ (result₁₂ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `dist`. If the proof fails, write one by hand. -/
theorem dist₁₁_body : dist₁₁_fn.BodyOk .none [dist₁₁_fn, abs₈_fn] := by
  intro va μ ⟨a₁₀, hva, hpre⟩
  subst hva
  simp [dist₁₁_fn, abs₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist₁₁_correct : dist₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist₁₁_fn, abs₈_fn]) (.cons (.cons .nil abs₈_body) dist₁₁_body) (by simp)

/-- The proof obligation of the top-level expression `(dist 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dist₁₁_fn, abs₈_fn] (.app (.var ⟨11, "dist"⟩) (.int 3)) (fun _ _ => True) [(⟨11, "dist"⟩, dist₁₁_fn.clos), (⟨8, "abs"⟩, abs₈_fn.clos)] μ := by
  simp [dist₁₁_fn, abs₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(dist 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨11, "dist"⟩) (.int 3)) (fun _ _ => True) [(⟨11, "dist"⟩, dist₁₁_fn.clos), (⟨8, "abs"⟩, abs₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dist₁₁_fn, abs₈_fn]) (.cons (.cons .nil abs₈_body) dist₁₁_body) (top1_wp μ)
