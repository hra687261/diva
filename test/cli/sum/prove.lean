import Diva.Verify.Vc
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `sum`. -/
def sum₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₁ : Int), arg0 = .int n₁ ∧ (n₁ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁ : Int) (r₂ : Int), arg0 = .int n₁ ∧ res = .int r₂ ∧ ((r₂ ≥ 0) ∧ (r₂ ≥ n₁))
      | _, _, _, _ => False }

/-- `let rec sum n = ...`, with its contract. -/
def sum₀_fn : RecFun where
  name := ⟨0, "sum"⟩
  recursive := true
  x := ⟨1, "n"⟩
  body := (.ite (.binop .le (.var ⟨1, "n"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨1, "n"⟩) (.app (.var ⟨0, "sum"⟩) (.binop .sub (.var ⟨1, "n"⟩) (.int 1)))))
  ρ := []
  spec := sum₀_spec

/-- The result of `sum` is an integer. -/
theorem sum₀_gives : sum₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sum₀_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₀_body : sum₀_fn.BodyOk .none [sum₀_fn] := by
  intro va μ ⟨n₁, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨1, "n"⟩] [] [] []
    (fun (r₂_v : Value) (μ' : Store) => ∃ (r₂ : Int), r₂_v = .int r₂ ∧ ((r₂ ≥ 0) ∧ (r₂ ≥ n₁)))
    [(⟨0, "sum"⟩, some ⟨1, [], .int⟩)] [] [] true
    (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.pre ⟨0, "sum"⟩ [(.int (.sub (.var ⟨1, "n"⟩) (.lit 1)))] .init)) (.forall_ .int .tt (.forall_ .store (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.postOf ⟨0, "sum"⟩ [(.int (.sub (.var ⟨1, "n"⟩) (.lit 1)))] .init (.int (.tmp 0)) (.tmp 1))) (.forall_ .int (.and (.imp (.le (.var ⟨1, "n"⟩) (.lit 0)) (.eq (.tmp 2) (.lit 0))) (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 2) (.add (.var ⟨1, "n"⟩) (.tmp 0))))) (.forall_ .store (.and (.imp (.le (.var ⟨1, "n"⟩) (.lit 0)) (.seq (.tmp 3) .init)) (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.seq (.tmp 3) (.tmp 1)))) (.post (.tmp 3) [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, sum₀_gives⟩, trivial⟩) trivial
    (fun _ _ ⟨r₂, hres, h⟩ => .intro n₁ (.intro r₂ (⟨rfl, hres, h⟩)))
  kernel_show ((((¬ (n₁ ≤ (0 : Int))) → (sum₀_spec.pre [(Value.int (n₁ - (1 : Int)))] (μ))) ∧ (∀ t0 : Int, True → (∀ t1 : Store, ((¬ (n₁ ≤ (0 : Int))) → (sum₀_spec.post [(Value.int (n₁ - (1 : Int)))] (μ) (Value.int t0) (t1))) → (∀ t2 : Int, (((n₁ ≤ (0 : Int)) → (t2 = (0 : Int))) ∧ ((¬ (n₁ ≤ (0 : Int))) → (t2 = (n₁ + t0)))) → (∀ t3 : Store, (((n₁ ≤ (0 : Int)) → (t3 = μ)) ∧ ((¬ (n₁ ≤ (0 : Int))) → (t3 = t1))) → (∃ (r₂ : Int), (Value.int t2) = .int r₂ ∧ ((r₂ ≥ 0) ∧ (r₂ ≥ n₁)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, sum₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₀_correct : sum₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₀_fn]) (.cons .nil sum₀_body) (by simp)

/-- The proof obligation of the top-level expression `(sum 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum₀_fn] (.app (.var ⟨0, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨0, "sum"⟩, sum₀_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨0, "sum"⟩, some ⟨1, [], .int⟩)] [] []
    (.and (.pre ⟨0, "sum"⟩ [(.int (.lit 10))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨0, "sum"⟩ [(.int (.lit 10))] .init (.int (.tmp 0)) (.tmp 1)) (.post (.tmp 1) []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, sum₀_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((sum₀_spec.pre [(Value.int (10 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (sum₀_spec.post [(Value.int (10 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, sum₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(sum 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨0, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨0, "sum"⟩, sum₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₀_fn]) (.cons .nil sum₀_body) (top1_wp μ)
