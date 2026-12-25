import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `count`. -/
def count₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₁ : Int), arg0 = .int n₁ ∧ (isSInt32 n₁) ∧ ((0 ≤ n₁) ∧ (n₁ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (n₁ : Int) («%result₆» : Int), μ <+: μ' ∧ arg0 = .int n₁ ∧ res = .int «%result₆» ∧ (isSInt32 «%result₆») ∧ («%result₆» = n₁)
      | _, _, _, _ => False }

/-- `let rec count n = ...`, with its contract. -/
def count₀_fn : RecFun where
  name := ⟨0, "count"⟩
  recursive := true
  x := ⟨1, "n"⟩
  body := (.ite (.binop .le (.var ⟨1, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨2, "_"⟩ .unit (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨0, "count"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨1, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))
  ρ := []
  spec := count₀_spec

/-- The result of `count` is an integer. -/
theorem count₀_gives : count₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [count₀_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₀_body : count₀_fn.BodyOk .none [count₀_fn] := by
  intro va μ ⟨n₁, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨1, "n"⟩, .int)] []
    (fun («%result₆_v» : Value) (μ' : Store) => ∃ («%result₆» : Int), «%result₆_v» = .int «%result₆» ∧ μ <+: μ' ∧ (isSInt32 «%result₆») ∧ («%result₆» = n₁))
    [(⟨0, "count"⟩, some ⟨1, [], .int⟩)] [] [] true
    (.forall_ .int (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨1, "n"⟩) (.lit 1)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.pre ⟨0, "count"⟩ [(.int (.tmp 0))] .init)) (.forall_ .int .tt (.forall_ .store (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.postOf ⟨0, "count"⟩ [(.int (.tmp 0))] .init (.int (.tmp 1)) (.tmp 2))) (.forall_ .int (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 3) (.add (.lit 1) (.tmp 1)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647)))) (.forall_ .int (.and (.imp (.le (.var ⟨1, "n"⟩) (.lit 0)) (.eq (.tmp 4) (.lit 0))) (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 4) (.tmp 3)))) (.forall_ .store (.and (.imp (.le (.var ⟨1, "n"⟩) (.lit 0)) (.seq (.tmp 5) .init)) (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.seq (.tmp 5) (.tmp 2)))) (.post (.tmp 5) [(.int (.tmp 4))]))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, count₀_gives⟩, trivial⟩) trivial
    (fun _ _ ⟨«%result₆», hres, hf0, h⟩ => .intro n₁ (.intro «%result₆» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₁ ≤ (0 : Int))) → (t0 = (n₁ - (1 : Int)))) → (((¬ (n₁ ≤ (0 : Int))) → (((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int)))) ∧ (((¬ (n₁ ≤ (0 : Int))) → (count₀_spec.pre [(Value.int t0)] (μ))) ∧ (∀ t1 : Int, True → (∀ t2 : Store, ((¬ (n₁ ≤ (0 : Int))) → (count₀_spec.post [(Value.int t0)] (μ) (Value.int t1) (t2))) → (∀ t3 : Int, ((¬ (n₁ ≤ (0 : Int))) → (t3 = ((1 : Int) + t1))) → (((¬ (n₁ ≤ (0 : Int))) → (((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int)))) ∧ (∀ t4 : Int, (((n₁ ≤ (0 : Int)) → (t4 = (0 : Int))) ∧ ((¬ (n₁ ≤ (0 : Int))) → (t4 = t3))) → (∀ t5 : Store, (((n₁ ≤ (0 : Int)) → (t5 = μ)) ∧ ((¬ (n₁ ≤ (0 : Int))) → (t5 = t2))) → (∃ («%result₆» : Int), (Value.int t4) = .int «%result₆» ∧ μ <+: t5 ∧ (isSInt32 «%result₆») ∧ («%result₆» = n₁))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, count₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₀_correct : count₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [count₀_fn]) (.cons .nil count₀_body) (by simp)

/-- The contract of `sum2`. -/
def sum2₉_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (n₇ : Int) («%result₁₀» : Int), μ <+: μ' ∧ arg0 = .int n₇ ∧ res = .int «%result₁₀» ∧ (isSInt32 «%result₁₀») ∧ («%result₁₀» ≥ 0)
      | _, _, _, _ => False }

/-- `let sum2 n = ...`, with its contract. -/
def sum2₉_fn : RecFun where
  name := ⟨9, "sum2"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨0, "count"⟩) (.var ⟨7, "n"⟩)) (.app (.var ⟨0, "count"⟩) (.var ⟨7, "n"⟩))) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "count"⟩, count₀_fn.clos)]
  spec := sum2₉_spec

/-- The result of `sum2` is an integer. -/
theorem sum2₉_gives : sum2₉_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sum2₉_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `sum2`. If the proof fails, write one by hand. -/
theorem sum2₉_body : sum2₉_fn.BodyOk .none [sum2₉_fn, count₀_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨7, "n"⟩, .int)] []
    (fun («%result₁₀_v» : Value) (μ' : Store) => ∃ («%result₁₀» : Int), «%result₁₀_v» = .int «%result₁₀» ∧ μ <+: μ' ∧ (isSInt32 «%result₁₀») ∧ («%result₁₀» ≥ 0))
    [(⟨9, "sum2"⟩, none), (⟨0, "count"⟩, some ⟨1, [], .int⟩)] [] [] true
    (.and (.pre ⟨0, "count"⟩ [(.int (.var ⟨7, "n"⟩))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨0, "count"⟩ [(.int (.var ⟨7, "n"⟩))] .init (.int (.tmp 0)) (.tmp 1)) (.and (.pre ⟨0, "count"⟩ [(.int (.var ⟨7, "n"⟩))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨0, "count"⟩ [(.int (.var ⟨7, "n"⟩))] (.tmp 1) (.int (.tmp 2)) (.tmp 3)) (.forall_ .int (.eq (.tmp 4) (.add (.tmp 0) (.tmp 2))) (.and (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647))) (.post (.tmp 3) [(.int (.tmp 4))])))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl, rfl, count₀_gives⟩, trivial⟩) trivial
    (fun _ _ ⟨«%result₁₀», hres, hf0, h⟩ => .intro n₇ (.intro «%result₁₀» (⟨hf0, rfl, hres, h⟩)))
  kernel_show (((count₀_spec.pre [(Value.int n₇)] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (count₀_spec.post [(Value.int n₇)] (μ) (Value.int t0) (t1)) → ((count₀_spec.pre [(Value.int n₇)] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (count₀_spec.post [(Value.int n₇)] (t1) (Value.int t2) (t3)) → (∀ t4 : Int, (t4 = (t0 + t2)) → ((((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int))) ∧ (∃ («%result₁₀» : Int), (Value.int t4) = .int «%result₁₀» ∧ μ <+: t3 ∧ (isSInt32 «%result₁₀») ∧ («%result₁₀» ≥ 0)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, count₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum2` meets its contract: every call of `sum2` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum2₉_correct : sum2₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum2₉_fn, count₀_fn]) (.cons (.cons .nil count₀_body) sum2₉_body) (by simp)

/-- The proof obligation of the top-level expression `(sum2 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum2₉_fn, count₀_fn] (.app (.var ⟨9, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨9, "sum2"⟩, sum2₉_fn.clos), (⟨0, "count"⟩, count₀_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨9, "sum2"⟩, some ⟨1, [], .int⟩), (⟨0, "count"⟩, none)] [] []
    (.and (.pre ⟨9, "sum2"⟩ [(.int (.lit 3))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨9, "sum2"⟩ [(.int (.lit 3))] .init (.int (.tmp 0)) (.tmp 1)) (.post (.tmp 1) []))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, sum2₉_gives⟩, rfl, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((sum2₉_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (sum2₉_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, sum2₉_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(sum2 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨9, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨9, "sum2"⟩, sum2₉_fn.clos), (⟨0, "count"⟩, count₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum2₉_fn, count₀_fn]) (.cons (.cons .nil count₀_body) sum2₉_body) (top1_wp μ)
