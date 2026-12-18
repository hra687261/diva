import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let abs x = ...`, with its contract. -/
def abs₁_fn : RecFun where
  name := ⟨1, "abs"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.binop .sub (.int 0) (.var ⟨0, "x"⟩)) (.var ⟨0, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ ((r₂ ≥ 0) ∧ ((r₂ ≥ x₀) ∧ (r₂ ≥ (0 - x₀))))
      | _, _, _, _ => False }

/-- The proof obligation of `abs`. If the proof fails, write one by hand. -/
theorem abs₁_body : abs₁_fn.BodyOk .none [abs₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] (fun r₂ : Int => ((r₂ ≥ 0) ∧ ((r₂ ≥ x₀) ∧ (r₂ ≥ (0 - x₀)))))
    (.allTmp (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.eq (.tmp 0) (.sub (.lit 0) (.var ⟨0, "x"⟩)))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.eq (.tmp 0) (.var ⟨0, "x"⟩)))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.and .tt (.and .tt .tt))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) .tt))) (.app 0 [(.tmp 0)])))
    (by decide +kernel) rfl (fun r h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (∀ t0 : Int, (((x₀ < (0 : Int)) → (t0 = ((0 : Int) - x₀))) ∧ ((¬ (x₀ < (0 : Int))) → (t0 = x₀))) → (((True ∧ (True ∧ True)) ∧ (((x₀ < (0 : Int)) → (True ∧ (True ∧ True))) ∧ ((¬ (x₀ < (0 : Int))) → True))) ∧ ((t0 ≥ 0) ∧ ((t0 ≥ x₀) ∧ (t0 ≥ (0 - x₀))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `abs` meets its contract: every call of `abs` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem abs₁_correct : abs₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [abs₁_fn]) (.cons .nil abs₁_body) (by simp)

/-- `let dist a = ...`, with its contract. -/
def dist₄_fn : RecFun where
  name := ⟨4, "dist"⟩
  recursive := false
  x := ⟨3, "a"⟩
  body := (.app (.var ⟨1, "abs"⟩) (.binop .sub (.var ⟨3, "a"⟩) (.int 10)))
  ρ := [(⟨1, "abs"⟩, abs₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₃ : Int), arg0 = .int a₃ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₃ : Int) (result₅ : Int), arg0 = .int a₃ ∧ res = .int result₅ ∧ (result₅ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `dist`. If the proof fails, write one by hand. -/
theorem dist₄_body : dist₄_fn.BodyOk .none [dist₄_fn, abs₁_fn] := by
  intro va μ ⟨a₃, hva, hpre⟩
  subst hva
  simp [dist₄_fn, abs₁_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist₄_correct : dist₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist₄_fn, abs₁_fn]) (.cons (.cons .nil abs₁_body) dist₄_body) (by simp)

/-- The proof obligation of the top-level expression `(dist 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dist₄_fn, abs₁_fn] (.app (.var ⟨4, "dist"⟩) (.int 3)) (fun _ _ => True) [(⟨4, "dist"⟩, dist₄_fn.clos), (⟨1, "abs"⟩, abs₁_fn.clos)] μ := by
  simp [dist₄_fn, abs₁_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(dist 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨4, "dist"⟩) (.int 3)) (fun _ _ => True) [(⟨4, "dist"⟩, dist₄_fn.clos), (⟨1, "abs"⟩, abs₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dist₄_fn, abs₁_fn]) (.cons (.cons .nil abs₁_body) dist₄_body) (top1_wp μ)
