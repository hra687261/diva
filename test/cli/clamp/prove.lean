import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clamp x = ...`, with its contract. -/
def clamp₁_fn : RecFun where
  name := ⟨1, "clamp"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.int 0) (.ite (.binop .gt (.var ⟨0, "x"⟩) (.int 100)) (.int 100) (.var ⟨0, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ ((r₂ ≥ 0) ∧ (r₂ ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₁_body : clamp₁_fn.BodyOk .none [clamp₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] (fun r₂ : Int => ((r₂ ≥ 0) ∧ (r₂ ≤ 100)))
    (.allTmp (.and (.imp (.lt (.lit 100) (.var ⟨0, "x"⟩)) (.eq (.tmp 0) (.lit 100))) (.imp (.not (.lt (.lit 100) (.var ⟨0, "x"⟩))) (.eq (.tmp 0) (.var ⟨0, "x"⟩)))) (.allTmp (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.eq (.tmp 1) (.lit 0))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.eq (.tmp 1) (.tmp 0)))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) .tt) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.lit 100) (.var ⟨0, "x"⟩)) .tt) (.imp (.not (.lt (.lit 100) (.var ⟨0, "x"⟩))) .tt)))))) (.app 0 [(.tmp 1)]))))
    (by decide +kernel) rfl (fun r h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (∀ t0 : Int, ((((100 : Int) < x₀) → (t0 = (100 : Int))) ∧ ((¬ ((100 : Int) < x₀)) → (t0 = x₀))) → (∀ t1 : Int, (((x₀ < (0 : Int)) → (t1 = (0 : Int))) ∧ ((¬ (x₀ < (0 : Int))) → (t1 = t0))) → (((True ∧ (True ∧ True)) ∧ (((x₀ < (0 : Int)) → True) ∧ ((¬ (x₀ < (0 : Int))) → ((True ∧ (True ∧ True)) ∧ ((((100 : Int) < x₀) → True) ∧ ((¬ ((100 : Int) < x₀)) → True)))))) ∧ ((t1 ≥ 0) ∧ (t1 ≤ 100)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁_correct : clamp₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁_fn]) (.cons .nil clamp₁_body) (by simp)

/-- The proof obligation of the top-level expression `(clamp 150)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [clamp₁_fn] (.app (.var ⟨1, "clamp"⟩) (.int 150)) (fun _ _ => True) [(⟨1, "clamp"⟩, clamp₁_fn.clos)] μ := by
  simp [clamp₁_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(clamp 150)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨1, "clamp"⟩) (.int 150)) (fun _ _ => True) [(⟨1, "clamp"⟩, clamp₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [clamp₁_fn]) (.cons .nil clamp₁_body) (top1_wp μ)
