import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `sum`. -/
def sum₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₁ : Int), arg0 = .int n₁ ∧ (isSInt32 n₁) ∧ ((0 ≤ n₁) ∧ (n₁ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (n₁ : Int) («%result₆» : Int), μ <+: μ' ∧ arg0 = .int n₁ ∧ res = .int «%result₆» ∧ (isSInt32 «%result₆») ∧ («%result₆» ≥ 0)
      | _, _, _, _ => False }

/-- `let rec sum n = ...`, with its contract. -/
def sum₀_fn : RecFun where
  name := ⟨0, "sum"⟩
  recursive := true
  x := ⟨1, "n"⟩
  body := (.ite (.binop .eq (.var ⟨1, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨2, "_"⟩ .unit (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "n"⟩) (.app (.var ⟨0, "sum"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨1, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))
  ρ := []
  spec := sum₀_spec

/-- The result of `sum` is an integer. -/
theorem sum₀_gives : sum₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sum₀_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₀_body : sum₀_fn.BodyOk .none [sum₀_fn] := by
  intro va μ ⟨n₁, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨1, "n"⟩, .int)] []
    (fun («%result₆_v» : Value) (μ' : Store) => ∃ («%result₆» : Int), «%result₆_v» = .int «%result₆» ∧ μ <+: μ' ∧ (isSInt32 «%result₆») ∧ («%result₆» ≥ 0))
    [(⟨0, "sum"⟩, some ⟨1, [], .int⟩)] [] [] true
    (.forall_ .int (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨1, "n"⟩) (.lit 1)))) (.and (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647)))) (.and (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.pre ⟨0, "sum"⟩ [(.int (.tmp 0))] .init)) (.forall_ .int .tt (.forall_ .store (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.postOf ⟨0, "sum"⟩ [(.int (.tmp 0))] .init (.int (.tmp 1)) (.tmp 2))) (.forall_ .int (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 3) (.add (.var ⟨1, "n"⟩) (.tmp 1)))) (.and (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647)))) (.forall_ .int (.and (.imp (.eq (.var ⟨1, "n"⟩) (.lit 0)) (.eq (.tmp 4) (.lit 0))) (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 4) (.tmp 3)))) (.forall_ .store (.and (.imp (.eq (.var ⟨1, "n"⟩) (.lit 0)) (.seq (.tmp 5) .init)) (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.seq (.tmp 5) (.tmp 2)))) (.post (.tmp 5) [(.int (.tmp 4))]))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, sum₀_gives⟩, trivial⟩) trivial
    (fun _ _ ⟨«%result₆», hres, hf0, h⟩ => .intro n₁ (.intro «%result₆» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₁ = (0 : Int))) → (t0 = (n₁ - (1 : Int)))) → (((¬ (n₁ = (0 : Int))) → (((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int)))) ∧ (((¬ (n₁ = (0 : Int))) → (sum₀_spec.pre [(Value.int t0)] (μ))) ∧ (∀ t1 : Int, True → (∀ t2 : Store, ((¬ (n₁ = (0 : Int))) → (sum₀_spec.post [(Value.int t0)] (μ) (Value.int t1) (t2))) → (∀ t3 : Int, ((¬ (n₁ = (0 : Int))) → (t3 = (n₁ + t1))) → (((¬ (n₁ = (0 : Int))) → (((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int)))) ∧ (∀ t4 : Int, (((n₁ = (0 : Int)) → (t4 = (0 : Int))) ∧ ((¬ (n₁ = (0 : Int))) → (t4 = t3))) → (∀ t5 : Store, (((n₁ = (0 : Int)) → (t5 = μ)) ∧ ((¬ (n₁ = (0 : Int))) → (t5 = t2))) → (∃ («%result₆» : Int), (Value.int t4) = .int «%result₆» ∧ μ <+: t5 ∧ (isSInt32 «%result₆») ∧ («%result₆» ≥ 0))))))))))))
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
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨0, "sum"⟩, some ⟨1, [], .int⟩)] [] []
    (.and (.pre ⟨0, "sum"⟩ [(.int (.lit 10))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨0, "sum"⟩ [(.int (.lit 10))] .init (.int (.tmp 0)) (.tmp 1)) (.post (.tmp 1) []))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, sum₀_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((sum₀_spec.pre [(Value.int (10 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (sum₀_spec.post [(Value.int (10 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, sum₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(sum 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨0, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨0, "sum"⟩, sum₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₀_fn]) (.cons .nil sum₀_body) (top1_wp μ)
