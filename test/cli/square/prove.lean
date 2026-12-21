import Diva.Verify.Vc
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `square`. -/
def square₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ (r₂ ≥ 0)
      | _, _, _, _ => False }

/-- `let square x = ...`, with its contract. -/
def square₁_fn : RecFun where
  name := ⟨1, "square"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .mul (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩))
  ρ := []
  spec := square₁_spec

/-- The result of `square` is an integer. -/
theorem square₁_gives : square₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [square₁_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `square`. If the proof fails, write one by hand. -/
theorem square₁_body : square₁_fn.BodyOk .none [square₁_fn] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [square₁_fn, square₁_spec, wp, BinOp.denote, List.lookup, callEnv]
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- `square` meets its contract: every call of `square` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem square₁_correct : square₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [square₁_fn]) (.cons .nil square₁_body) (by simp)

/-- The proof obligation of the top-level expression `(square 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [square₁_fn] (.app (.var ⟨1, "square"⟩) (.int 3)) (fun _ _ => True) [(⟨1, "square"⟩, square₁_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨1, "square"⟩, some ⟨1, [], .int⟩)] [] []
    (.and (.pre ⟨1, "square"⟩ [(.int (.lit 3))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨1, "square"⟩ [(.int (.lit 3))] .init (.int (.tmp 0)) (.tmp 1)) (.post (.tmp 1) []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, square₁_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((square₁_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (square₁_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, square₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(square 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨1, "square"⟩) (.int 3)) (fun _ _ => True) [(⟨1, "square"⟩, square₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [square₁_fn]) (.cons .nil square₁_body) (top1_wp μ)
