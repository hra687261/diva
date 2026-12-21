import Diva.Verify.Vc
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `sumsq`. -/
def sumsq₀_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (n₁ : Int) (acc₂ : Int), arg0 = .int n₁ ∧ arg1 = .int acc₂ ∧ (n₁ ≥ 0) ∧ (n₁ ≤ 10) ∧ (acc₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (n₁ : Int) (acc₂ : Int) (result : Int), arg0 = .int n₁ ∧ arg1 = .int acc₂ ∧ res = .int result ∧ (result ≥ 0)
      | _, _, _, _ => False }

/-- `let rec sumsq n acc = ...`, with the contract that the analysis infers (`diva hints`). -/
def sumsq₀_fn : RecFun where
  name := ⟨0, "sumsq"⟩
  recursive := true
  x := ⟨1, "n"⟩
  rest := [⟨2, "acc"⟩]
  body := (.ite (.binop .eq (.var ⟨1, "n"⟩) (.int 0)) (.var ⟨2, "acc"⟩) (.letin ⟨3, "acc"⟩ (.binop .add (.var ⟨2, "acc"⟩) (.binop .mul (.var ⟨1, "n"⟩) (.var ⟨1, "n"⟩))) (.ite (.binop .lt (.var ⟨3, "acc"⟩) (.int 0)) (.int 0) (.app (.app (.var ⟨0, "sumsq"⟩) (.binop .sub (.var ⟨1, "n"⟩) (.int 1))) (.var ⟨3, "acc"⟩)))))
  ρ := []
  spec := sumsq₀_spec

/-- The result of `sumsq` is an integer. -/
theorem sumsq₀_gives : sumsq₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sumsq₀_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `sumsq`. If the proof fails, write one by hand. -/
theorem sumsq₀_body : sumsq₀_fn.BodyOk .none [sumsq₀_fn] := by
  intro va0 va1 μ ⟨n₁, acc₂, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [⟨1, "n"⟩, ⟨2, "acc"⟩] [] [] []
    (fun (result_v : Value) (μ' : Store) => ∃ (result : Int), result_v = .int result ∧ (result ≥ 0))
    [(⟨0, "sumsq"⟩, some ⟨2, [], .int⟩)] [] [] true
    (.forall_ .int (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.add (.var ⟨2, "acc"⟩) (.mul (.var ⟨1, "n"⟩) (.var ⟨1, "n"⟩))))) (.and (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.imp (.not (.lt (.tmp 0) (.lit 0))) (.pre ⟨0, "sumsq"⟩ [(.int (.sub (.var ⟨1, "n"⟩) (.lit 1))), (.int (.tmp 0))] .init))) (.forall_ .int .tt (.forall_ .store (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.imp (.not (.lt (.tmp 0) (.lit 0))) (.postOf ⟨0, "sumsq"⟩ [(.int (.sub (.var ⟨1, "n"⟩) (.lit 1))), (.int (.tmp 0))] .init (.int (.tmp 1)) (.tmp 2)))) (.forall_ .int (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.and (.imp (.lt (.tmp 0) (.lit 0)) (.eq (.tmp 3) (.lit 0))) (.imp (.not (.lt (.tmp 0) (.lit 0))) (.eq (.tmp 3) (.tmp 1))))) (.forall_ .store (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.and (.imp (.lt (.tmp 0) (.lit 0)) (.seq (.tmp 4) .init)) (.imp (.not (.lt (.tmp 0) (.lit 0))) (.seq (.tmp 4) (.tmp 2))))) (.forall_ .int (.and (.imp (.eq (.var ⟨1, "n"⟩) (.lit 0)) (.eq (.tmp 5) (.var ⟨2, "acc"⟩))) (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 5) (.tmp 3)))) (.forall_ .store (.and (.imp (.eq (.var ⟨1, "n"⟩) (.lit 0)) (.seq (.tmp 6) .init)) (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.seq (.tmp 6) (.tmp 4)))) (.post (.tmp 6) [(.int (.tmp 5))])))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, sumsq₀_gives⟩, trivial⟩) trivial
    (fun _ _ ⟨result, hres, h⟩ => .intro n₁ (.intro acc₂ (.intro result (⟨rfl, rfl, hres, h⟩))))
  kernel_show ((∀ t0 : Int, ((¬ (n₁ = (0 : Int))) → (t0 = (acc₂ + (n₁ * n₁)))) → (((¬ (n₁ = (0 : Int))) → ((¬ (t0 < (0 : Int))) → (sumsq₀_spec.pre [(Value.int (n₁ - (1 : Int))), (Value.int t0)] (μ)))) ∧ (∀ t1 : Int, True → (∀ t2 : Store, ((¬ (n₁ = (0 : Int))) → ((¬ (t0 < (0 : Int))) → (sumsq₀_spec.post [(Value.int (n₁ - (1 : Int))), (Value.int t0)] (μ) (Value.int t1) (t2)))) → (∀ t3 : Int, ((¬ (n₁ = (0 : Int))) → (((t0 < (0 : Int)) → (t3 = (0 : Int))) ∧ ((¬ (t0 < (0 : Int))) → (t3 = t1)))) → (∀ t4 : Store, ((¬ (n₁ = (0 : Int))) → (((t0 < (0 : Int)) → (t4 = μ)) ∧ ((¬ (t0 < (0 : Int))) → (t4 = t2)))) → (∀ t5 : Int, (((n₁ = (0 : Int)) → (t5 = acc₂)) ∧ ((¬ (n₁ = (0 : Int))) → (t5 = t3))) → (∀ t6 : Store, (((n₁ = (0 : Int)) → (t6 = μ)) ∧ ((¬ (n₁ = (0 : Int))) → (t6 = t4))) → (∃ (result : Int), (Value.int t5) = .int result ∧ (result ≥ 0)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, sumsq₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sumsq` meets its contract: every call of `sumsq` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sumsq₀_correct : sumsq₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sumsq₀_fn]) (.cons .nil sumsq₀_body) (by simp)

/-- The proof obligation of the top-level expression `((sumsq 10) 0)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sumsq₀_fn] (.app (.app (.var ⟨0, "sumsq"⟩) (.int 10)) (.int 0)) (fun _ _ => True) [(⟨0, "sumsq"⟩, sumsq₀_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨0, "sumsq"⟩, some ⟨2, [], .int⟩)] [] []
    (.and (.pre ⟨0, "sumsq"⟩ [(.int (.lit 10)), (.int (.lit 0))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨0, "sumsq"⟩ [(.int (.lit 10)), (.int (.lit 0))] .init (.int (.tmp 0)) (.tmp 1)) (.post (.tmp 1) []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, sumsq₀_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((sumsq₀_spec.pre [(Value.int (10 : Int)), (Value.int (0 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (sumsq₀_spec.post [(Value.int (10 : Int)), (Value.int (0 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, sumsq₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `((sumsq 10) 0)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨0, "sumsq"⟩) (.int 10)) (.int 0)) (fun _ _ => True) [(⟨0, "sumsq"⟩, sumsq₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sumsq₀_fn]) (.cons .nil sumsq₀_body) (top1_wp μ)
