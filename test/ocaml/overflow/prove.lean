import Diva.Verify.Vc
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `sum`. -/
def sum₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₁ : Int), arg0 = .int n₁ ∧ ((-4611686018427387904) ≤ n₁) ∧ (n₁ ≤ 4611686018427387903) ∧ ((0 ≤ n₁) ∧ (n₁ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁ : Int) (r₄ : Int), arg0 = .int n₁ ∧ res = .int r₄ ∧ ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ ((0 ≤ r₄) ∧ (r₄ ≤ (1000 * n₁)))
      | _, _, _, _ => False }

/-- `let rec sum n = ...`, with its contract. -/
def sum₀_fn : RecFun where
  name := ⟨0, "sum"⟩
  recursive := true
  x := ⟨1, "n"⟩
  body := (.ite (.binop .le (.var ⟨1, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "n"⟩) (.app (.var ⟨0, "sum"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨1, "n"⟩) (.int 1)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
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
    (fun (r₄_v : Value) (μ' : Store) => ∃ (r₄ : Int), r₄_v = .int r₄ ∧ ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ ((0 ≤ r₄) ∧ (r₄ ≤ (1000 * n₁))))
    [(⟨0, "sum"⟩, some ⟨1, [], .int⟩)] [] [] true
    (.forall_ .int (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨1, "n"⟩) (.lit 1)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.pre ⟨0, "sum"⟩ [(.int (.tmp 0))] .init)) (.forall_ .int .tt (.forall_ .store (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.postOf ⟨0, "sum"⟩ [(.int (.tmp 0))] .init (.int (.tmp 1)) (.tmp 2))) (.forall_ .int (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 3) (.add (.var ⟨1, "n"⟩) (.tmp 1)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.and (.le (.lit (-4611686018427387904)) (.tmp 3)) (.le (.tmp 3) (.lit 4611686018427387903)))) (.forall_ .int (.and (.imp (.le (.var ⟨1, "n"⟩) (.lit 0)) (.eq (.tmp 4) (.lit 0))) (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 4) (.tmp 3)))) (.forall_ .store (.and (.imp (.le (.var ⟨1, "n"⟩) (.lit 0)) (.seq (.tmp 5) .init)) (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.seq (.tmp 5) (.tmp 2)))) (.post (.tmp 5) [(.int (.tmp 4))]))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, sum₀_gives⟩, trivial⟩) trivial
    (fun _ _ ⟨r₄, hres, h⟩ => .intro n₁ (.intro r₄ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₁ ≤ (0 : Int))) → (t0 = (n₁ - (1 : Int)))) → (((¬ (n₁ ≤ (0 : Int))) → (((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int)))) ∧ (((¬ (n₁ ≤ (0 : Int))) → (sum₀_spec.pre [(Value.int t0)] (μ))) ∧ (∀ t1 : Int, True → (∀ t2 : Store, ((¬ (n₁ ≤ (0 : Int))) → (sum₀_spec.post [(Value.int t0)] (μ) (Value.int t1) (t2))) → (∀ t3 : Int, ((¬ (n₁ ≤ (0 : Int))) → (t3 = (n₁ + t1))) → (((¬ (n₁ ≤ (0 : Int))) → (((-4611686018427387904 : Int) ≤ t3) ∧ (t3 ≤ (4611686018427387903 : Int)))) ∧ (∀ t4 : Int, (((n₁ ≤ (0 : Int)) → (t4 = (0 : Int))) ∧ ((¬ (n₁ ≤ (0 : Int))) → (t4 = t3))) → (∀ t5 : Store, (((n₁ ≤ (0 : Int)) → (t5 = μ)) ∧ ((¬ (n₁ ≤ (0 : Int))) → (t5 = t2))) → (∃ (r₄ : Int), (Value.int t4) = .int r₄ ∧ ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ ((0 ≤ r₄) ∧ (r₄ ≤ (1000 * n₁))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, sum₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₀_correct : sum₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₀_fn]) (.cons .nil sum₀_body) (by simp)

/-- The contract of `next32`. -/
def next32₇_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₅ : Int), arg0 = .int x₅ ∧ ((-2147483648) ≤ x₅) ∧ (x₅ ≤ 2147483647)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₅ : Int) (result : Int), arg0 = .int x₅ ∧ res = .int result ∧ ((-2147483648) ≤ result) ∧ (result ≤ 2147483647)
      | _, _, _, _ => False }

/-- `let next32 x = ...`, without a contract: it gets the empty contract. Its proof
    says that `next32` doesn't fail on integers. -/
def next32₇_fn : RecFun where
  name := ⟨7, "next32"⟩
  recursive := false
  x := ⟨5, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨5, "x"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "sum"⟩, sum₀_fn.clos)]
  spec := next32₇_spec

/-- The result of `next32` is an integer. -/
theorem next32₇_gives : next32₇_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [next32₇_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `next32`. If the proof fails, write one by hand. -/
theorem next32₇_body : next32₇_fn.BodyOk .none [next32₇_fn, sum₀_fn] := by
  intro va μ ⟨x₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨5, "x"⟩] [] [] []
    (fun (result_v : Value) (μ' : Store) => ∃ (result : Int), result_v = .int result ∧ ((-2147483648) ≤ result) ∧ (result ≤ 2147483647))
    [(⟨7, "next32"⟩, none), (⟨0, "sum"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.add (.var ⟨5, "x"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.post .init [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨result, hres, h⟩ => .intro x₅ (.intro result (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₅ + (1 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (result : Int), (Value.int t0) = .int result ∧ ((-2147483648) ≤ result) ∧ (result ≤ 2147483647)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `next32` meets its contract: every call of `next32` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next32₇_correct : next32₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next32₇_fn, sum₀_fn]) (.cons (.cons .nil sum₀_body) next32₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let %t2 = (next32 2147483647) in (let %t1 = (sum 10) in (let %r = (%t1 + %t2) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next32₇_fn, sum₀_fn] (.letin ⟨8, "%t2"⟩ (.app (.var ⟨7, "next32"⟩) (.int 2147483647)) (.letin ⟨9, "%t1"⟩ (.app (.var ⟨0, "sum"⟩) (.int 10)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨9, "%t1"⟩) (.var ⟨8, "%t2"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨7, "next32"⟩, next32₇_fn.clos), (⟨0, "sum"⟩, sum₀_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨7, "next32"⟩, some ⟨1, [], .int⟩), (⟨0, "sum"⟩, some ⟨1, [], .int⟩)] [] []
    (.and (.pre ⟨7, "next32"⟩ [(.int (.lit 2147483647))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨7, "next32"⟩ [(.int (.lit 2147483647))] .init (.int (.tmp 0)) (.tmp 1)) (.forall_ .int (.eq (.tmp 2) (.tmp 0)) (.and (.pre ⟨0, "sum"⟩ [(.int (.lit 10))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨0, "sum"⟩ [(.int (.lit 10))] (.tmp 1) (.int (.tmp 3)) (.tmp 4)) (.forall_ .int (.eq (.tmp 5) (.tmp 3)) (.forall_ .int (.eq (.tmp 6) (.add (.tmp 5) (.tmp 2))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 6)) (.le (.tmp 6) (.lit 4611686018427387903))) (.post (.tmp 4) [])))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, next32₇_gives⟩, rfl, ⟨rfl, rfl, rfl, sum₀_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((next32₇_spec.pre [(Value.int (2147483647 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (next32₇_spec.post [(Value.int (2147483647 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → ((sum₀_spec.pre [(Value.int (10 : Int))] (t1)) ∧ (∀ t3 : Int, True → (∀ t4 : Store, (sum₀_spec.post [(Value.int (10 : Int))] (t1) (Value.int t3) (t4)) → (∀ t5 : Int, (t5 = t3) → (∀ t6 : Int, (t6 = (t5 + t2)) → ((((-4611686018427387904 : Int) ≤ t6) ∧ (t6 ≤ (4611686018427387903 : Int))) ∧ True))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, next32₇_spec, sum₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let %t2 = (next32 2147483647) in (let %t1 = (sum 10) in (let %r = (%t1 + %t2) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨8, "%t2"⟩ (.app (.var ⟨7, "next32"⟩) (.int 2147483647)) (.letin ⟨9, "%t1"⟩ (.app (.var ⟨0, "sum"⟩) (.int 10)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨9, "%t1"⟩) (.var ⟨8, "%t2"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨7, "next32"⟩, next32₇_fn.clos), (⟨0, "sum"⟩, sum₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next32₇_fn, sum₀_fn]) (.cons (.cons .nil sum₀_body) next32₇_body) (top1_wp μ)
