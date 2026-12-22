import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `bump`. -/
def bump₃_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (x₁ : Int) (count₀ : Int), μ[0]? = some [.int count₀] ∧ arg0 = .int x₁ ∧ (0 ≤ x₁)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁ : Int) (result₄ : Int) (count₀ : Int) (count_old₀ : Int), μ'[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ arg0 = .int x₁ ∧ res = .int result₄ ∧ ((count₀ = (count_old₀ + x₁)) ∧ (result₄ = count₀))
      | _, _, _, _ => False }

/-- `let bump x = ...`, with its contract. -/
def bump₃_fn : RecFun where
  name := ⟨3, "bump"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨2, "_"⟩ (.assign (.var ⟨0, "count"⟩) (.binop .add (.deref (.var ⟨0, "count"⟩)) (.var ⟨1, "x"⟩))) (.deref (.var ⟨0, "count"⟩)))
  ρ := [(⟨0, "count"⟩, (.ref 0))]
  spec := bump₃_spec

/-- The result of `bump` is an integer. -/
theorem bump₃_gives : bump₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [bump₃_spec] at h
  split at h
  · obtain ⟨_, r, _, _, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₃_body : bump₃_fn.BodyOk .none [bump₃_fn] := by
  intro va μ ⟨x₁, count₀, hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨1, "x"⟩, .int)] [(⟨0, "count"⟩, 0)]
    (fun (result₄_v : Value) (μ' : Store) => ∃ (result₄ : Int), result₄_v = .int result₄ ∧ ∃ (count₀ : Int) (count_old₀ : Int), μ'[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ ((count₀ = (count_old₀ + x₁)) ∧ (result₄ = count₀)))
    [(⟨3, "bump"⟩, none)] [] [] true
    (.and (.ok .init (.deref (.ref 0))) (.forall_ .val (.gives .init (.deref (.ref 0)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forall_ .int (.veq (.tmp 0) (.int (.tmp 1))) (.and (.ok .init (.assign (.ref 0) (.int (.add (.tmp 1) (.var ⟨1, "x"⟩))))) (.and (.ok (.after .init (.assign (.ref 0) (.int (.add (.tmp 1) (.var ⟨1, "x"⟩))))) (.deref (.ref 0))) (.forall_ .val (.gives (.after .init (.assign (.ref 0) (.int (.add (.tmp 1) (.var ⟨1, "x"⟩))))) (.deref (.ref 0)) (.tmp 2)) (.and (.isInt (.tmp 2)) (.forall_ .int (.veq (.tmp 2) (.int (.tmp 3))) (.post (.after .init (.assign (.ref 0) (.int (.add (.tmp 1) (.var ⟨1, "x"⟩))))) [(.int (.tmp 3))]))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₄, hres, w0, o0, hc0, ho0, h⟩ => .intro x₁ (.intro result₄ (.intro w0 (.intro o0 (⟨hc0, ho0, rfl, hres, h⟩)))))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 0)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 0)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → ((Outcome.isOk (assignV μ (Value.ref 0) (Value.int (t1 + x₁))).1 = true) ∧ ((Outcome.isOk (derefV (assignV μ (Value.ref 0) (Value.int (t1 + x₁))).2 (Value.ref 0)) = true) ∧ (∀ t2 : Value, ((derefV (assignV μ (Value.ref 0) (Value.int (t1 + x₁))).2 (Value.ref 0)) = .ok t2) → ((Value.isInt t2 = true) ∧ (∀ t3 : Int, (t2 = (Value.int t3)) → (∃ (result₄ : Int), (Value.int t3) = .int result₄ ∧ ∃ (count₀ : Int) (count_old₀ : Int), (assignV μ (Value.ref 0) (Value.int (t1 + x₁))).2[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ ((count₀ = (count_old₀ + x₁)) ∧ (result₄ = count₀)))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₃_correct : bump₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump₃_fn]) (.cons .nil bump₃_body) (by simp)

/-- The contract of `bump2`. -/
def bump2₇_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (x₅ : Int) (count₀ : Int), μ[0]? = some [.int count₀] ∧ arg0 = .int x₅ ∧ (0 ≤ x₅)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₅ : Int) (result₈ : Int) (count₀ : Int) (count_old₀ : Int), μ'[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ arg0 = .int x₅ ∧ res = .int result₈ ∧ (count₀ = (count_old₀ + (2 * x₅)))
      | _, _, _, _ => False }

/-- `let bump2 x = ...`, with its contract. -/
def bump2₇_fn : RecFun where
  name := ⟨7, "bump2"⟩
  recursive := false
  x := ⟨5, "x"⟩
  body := (.letin ⟨6, "_"⟩ (.app (.var ⟨3, "bump"⟩) (.var ⟨5, "x"⟩)) (.app (.var ⟨3, "bump"⟩) (.var ⟨5, "x"⟩)))
  ρ := [(⟨3, "bump"⟩, bump₃_fn.clos), (⟨0, "count"⟩, (.ref 0))]
  spec := bump2₇_spec

/-- The result of `bump2` is an integer. -/
theorem bump2₇_gives : bump2₇_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [bump2₇_spec] at h
  split at h
  · obtain ⟨_, r, _, _, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `bump2`. If the proof fails, write one by hand. -/
theorem bump2₇_body : bump2₇_fn.BodyOk .none [bump2₇_fn, bump₃_fn] := by
  intro va μ ⟨x₅, count₀, hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨5, "x"⟩, .int)] [(⟨0, "count"⟩, 0)]
    (fun (result₈_v : Value) (μ' : Store) => ∃ (result₈ : Int), result₈_v = .int result₈ ∧ ∃ (count₀ : Int) (count_old₀ : Int), μ'[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ (count₀ = (count_old₀ + (2 * x₅))))
    [(⟨7, "bump2"⟩, none), (⟨3, "bump"⟩, some ⟨1, [], .int⟩)] [] [] true
    (.and (.pre ⟨3, "bump"⟩ [(.int (.var ⟨5, "x"⟩))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨3, "bump"⟩ [(.int (.var ⟨5, "x"⟩))] .init (.int (.tmp 0)) (.tmp 1)) (.forall_ .int (.eq (.tmp 2) (.tmp 0)) (.and (.pre ⟨3, "bump"⟩ [(.int (.var ⟨5, "x"⟩))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨3, "bump"⟩ [(.int (.var ⟨5, "x"⟩))] (.tmp 1) (.int (.tmp 3)) (.tmp 4)) (.post (.tmp 4) [(.int (.tmp 3))]))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl, rfl, bump₃_gives⟩, trivial⟩) trivial
    (fun _ _ ⟨result₈, hres, w0, o0, hc0, ho0, h⟩ => .intro x₅ (.intro result₈ (.intro w0 (.intro o0 (⟨hc0, ho0, rfl, hres, h⟩)))))
  kernel_show (((bump₃_spec.pre [(Value.int x₅)] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (bump₃_spec.post [(Value.int x₅)] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → ((bump₃_spec.pre [(Value.int x₅)] (t1)) ∧ (∀ t3 : Int, True → (∀ t4 : Store, (bump₃_spec.post [(Value.int x₅)] (t1) (Value.int t3) (t4)) → (∃ (result₈ : Int), (Value.int t3) = .int result₈ ∧ ∃ (count₀ : Int) (count_old₀ : Int), t4[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ (count₀ = (count_old₀ + (2 * x₅))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, bump₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `bump2` meets its contract: every call of `bump2` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump2₇_correct : bump2₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump2₇_fn, bump₃_fn]) (.cons (.cons .nil bump₃_body) bump2₇_body) (by simp)

/-- The proof obligation of the top-level expression `(bump2 3)`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [bump2₇_fn, bump₃_fn] (.app (.var ⟨7, "bump2"⟩) (.int 3)) (fun _ _ => True) [(⟨7, "bump2"⟩, bump2₇_fn.clos), (⟨3, "bump"⟩, bump₃_fn.clos), (⟨0, "count"⟩, (.ref 0))] [[(.int 0)]] := by
  generalize hμ : ([[(.int 0)]] : Store) = μ
  apply Vc.vc_body_unit [] [(⟨0, "count"⟩, 0)] (fun _ => True) [(⟨7, "bump2"⟩, some ⟨1, [], .int⟩), (⟨3, "bump"⟩, none)] [] []
    (.and (.pre ⟨7, "bump2"⟩ [(.int (.lit 3))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨7, "bump2"⟩ [(.int (.lit 3))] .init (.int (.tmp 0)) (.tmp 1)) (.post (.tmp 1) []))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, bump2₇_gives⟩, rfl, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((bump2₇_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (bump2₇_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → True)))
  subst hμ
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, bump2₇_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(bump2 3)` runs without error. -/
theorem top1_safe : Holds (.app (.var ⟨7, "bump2"⟩) (.int 3)) (fun _ _ => True) [(⟨7, "bump2"⟩, bump2₇_fn.clos), (⟨3, "bump"⟩, bump₃_fn.clos), (⟨0, "count"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [bump2₇_fn, bump₃_fn]) (.cons (.cons .nil bump₃_body) bump2₇_body) top1_wp
