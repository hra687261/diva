import Diva.Verify.Vc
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
      | [arg0], _, res, _ => ∃ (n₁ : Int) («%result₄» : Int), arg0 = .int n₁ ∧ res = .int «%result₄» ∧ (isSInt32 «%result₄») ∧ («%result₄» = n₁)
      | _, _, _, _ => False }

/-- `let rec count n = ...`, with its contract. -/
def count₀_fn : RecFun where
  name := ⟨0, "count"⟩
  recursive := true
  x := ⟨1, "n"⟩
  body := (.ite (.binop .le (.var ⟨1, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨0, "count"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨1, "n"⟩) (.int 1)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := []
  spec := count₀_spec

/-- The result of `count` is an integer. -/
theorem count₀_gives : count₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [count₀_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₀_body : count₀_fn.BodyOk .none [count₀_fn] := by
  intro va μ ⟨n₁, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨1, "n"⟩] [] [] []
    (fun («%result₄_v» : Value) (μ' : Store) => ∃ («%result₄» : Int), «%result₄_v» = .int «%result₄» ∧ (isSInt32 «%result₄») ∧ («%result₄» = n₁))
    [(⟨0, "count"⟩, some ⟨1, [], .int⟩)] [] [] true
    (.forall_ .int (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨1, "n"⟩) (.lit 1)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.pre ⟨0, "count"⟩ [(.int (.tmp 0))] .init)) (.forall_ .int .tt (.forall_ .store (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.postOf ⟨0, "count"⟩ [(.int (.tmp 0))] .init (.int (.tmp 1)) (.tmp 2))) (.forall_ .int (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 3) (.add (.lit 1) (.tmp 1)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647)))) (.forall_ .int (.and (.imp (.le (.var ⟨1, "n"⟩) (.lit 0)) (.eq (.tmp 4) (.lit 0))) (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 4) (.tmp 3)))) (.forall_ .store (.and (.imp (.le (.var ⟨1, "n"⟩) (.lit 0)) (.seq (.tmp 5) .init)) (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.seq (.tmp 5) (.tmp 2)))) (.post (.tmp 5) [(.int (.tmp 4))]))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, count₀_gives⟩, trivial⟩) trivial
    (fun _ _ ⟨«%result₄», hres, h⟩ => .intro n₁ (.intro «%result₄» (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₁ ≤ (0 : Int))) → (t0 = (n₁ - (1 : Int)))) → (((¬ (n₁ ≤ (0 : Int))) → (((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int)))) ∧ (((¬ (n₁ ≤ (0 : Int))) → (count₀_spec.pre [(Value.int t0)] (μ))) ∧ (∀ t1 : Int, True → (∀ t2 : Store, ((¬ (n₁ ≤ (0 : Int))) → (count₀_spec.post [(Value.int t0)] (μ) (Value.int t1) (t2))) → (∀ t3 : Int, ((¬ (n₁ ≤ (0 : Int))) → (t3 = ((1 : Int) + t1))) → (((¬ (n₁ ≤ (0 : Int))) → (((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int)))) ∧ (∀ t4 : Int, (((n₁ ≤ (0 : Int)) → (t4 = (0 : Int))) ∧ ((¬ (n₁ ≤ (0 : Int))) → (t4 = t3))) → (∀ t5 : Store, (((n₁ ≤ (0 : Int)) → (t5 = μ)) ∧ ((¬ (n₁ ≤ (0 : Int))) → (t5 = t2))) → (∃ («%result₄» : Int), (Value.int t4) = .int «%result₄» ∧ (isSInt32 «%result₄») ∧ («%result₄» = n₁))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, count₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₀_correct : count₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [count₀_fn]) (.cons .nil count₀_body) (by simp)

/-- The contract of `sum2`. -/
def sum2₇_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₅ : Int), arg0 = .int n₅ ∧ (isSInt32 n₅) ∧ ((0 ≤ n₅) ∧ (n₅ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅ : Int) («%result₈» : Int), arg0 = .int n₅ ∧ res = .int «%result₈» ∧ (isSInt32 «%result₈») ∧ («%result₈» ≥ 0)
      | _, _, _, _ => False }

/-- `let sum2 n = ...`, with its contract. -/
def sum2₇_fn : RecFun where
  name := ⟨7, "sum2"⟩
  recursive := false
  x := ⟨5, "n"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨0, "count"⟩) (.var ⟨5, "n"⟩)) (.app (.var ⟨0, "count"⟩) (.var ⟨5, "n"⟩))) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "count"⟩, count₀_fn.clos)]
  spec := sum2₇_spec

/-- The result of `sum2` is an integer. -/
theorem sum2₇_gives : sum2₇_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sum2₇_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `sum2`. If the proof fails, write one by hand. -/
theorem sum2₇_body : sum2₇_fn.BodyOk .none [sum2₇_fn, count₀_fn] := by
  intro va μ ⟨n₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨5, "n"⟩] [] [] []
    (fun («%result₈_v» : Value) (μ' : Store) => ∃ («%result₈» : Int), «%result₈_v» = .int «%result₈» ∧ (isSInt32 «%result₈») ∧ («%result₈» ≥ 0))
    [(⟨7, "sum2"⟩, none), (⟨0, "count"⟩, some ⟨1, [], .int⟩)] [] [] true
    (.and (.pre ⟨0, "count"⟩ [(.int (.var ⟨5, "n"⟩))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨0, "count"⟩ [(.int (.var ⟨5, "n"⟩))] .init (.int (.tmp 0)) (.tmp 1)) (.and (.pre ⟨0, "count"⟩ [(.int (.var ⟨5, "n"⟩))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨0, "count"⟩ [(.int (.var ⟨5, "n"⟩))] (.tmp 1) (.int (.tmp 2)) (.tmp 3)) (.forall_ .int (.eq (.tmp 4) (.add (.tmp 0) (.tmp 2))) (.and (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647))) (.post (.tmp 3) [(.int (.tmp 4))])))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl, rfl, count₀_gives⟩, trivial⟩) trivial
    (fun _ _ ⟨«%result₈», hres, h⟩ => .intro n₅ (.intro «%result₈» (⟨rfl, hres, h⟩)))
  kernel_show (((count₀_spec.pre [(Value.int n₅)] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (count₀_spec.post [(Value.int n₅)] (μ) (Value.int t0) (t1)) → ((count₀_spec.pre [(Value.int n₅)] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (count₀_spec.post [(Value.int n₅)] (t1) (Value.int t2) (t3)) → (∀ t4 : Int, (t4 = (t0 + t2)) → ((((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int))) ∧ (∃ («%result₈» : Int), (Value.int t4) = .int «%result₈» ∧ (isSInt32 «%result₈») ∧ («%result₈» ≥ 0)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, count₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum2` meets its contract: every call of `sum2` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum2₇_correct : sum2₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum2₇_fn, count₀_fn]) (.cons (.cons .nil count₀_body) sum2₇_body) (by simp)

/-- The proof obligation of the top-level expression `(sum2 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum2₇_fn, count₀_fn] (.app (.var ⟨7, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨7, "sum2"⟩, sum2₇_fn.clos), (⟨0, "count"⟩, count₀_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨7, "sum2"⟩, some ⟨1, [], .int⟩), (⟨0, "count"⟩, none)] [] []
    (.and (.pre ⟨7, "sum2"⟩ [(.int (.lit 3))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨7, "sum2"⟩ [(.int (.lit 3))] .init (.int (.tmp 0)) (.tmp 1)) (.post (.tmp 1) []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, sum2₇_gives⟩, rfl, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((sum2₇_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (sum2₇_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, sum2₇_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(sum2 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨7, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨7, "sum2"⟩, sum2₇_fn.clos), (⟨0, "count"⟩, count₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum2₇_fn, count₀_fn]) (.cons (.cons .nil count₀_body) sum2₇_body) (top1_wp μ)
