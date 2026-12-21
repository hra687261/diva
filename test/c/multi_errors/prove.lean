import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `twice`. -/
def twice₃_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (x₁ : Int) (total₀ : Int), μ[0]? = some [.int total₀] ∧ arg0 = .int x₁ ∧ (isSInt32 total₀) ∧ (isSInt32 x₁) ∧ ((0 ≤ x₁) ∧ (x₁ < 10))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁ : Int) (result₄ : Int) (total₀ : Int), μ'[0]? = some [.int total₀] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁ ∧ res = .int result₄ ∧ (isSInt32 total₀) ∧ (isSInt32 result₄) ∧ (result₄ ≥ 0) ∧ (result₄ < 18)
      | _, _, _, _ => False }

/-- `let twice x = ...`, with its contract. -/
def twice₃_fn : RecFun where
  name := ⟨3, "twice"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "x"⟩) (.var ⟨1, "x"⟩)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "total"⟩, (.ref 0))]
  spec := twice₃_spec

/-- The result of `twice` is an integer. -/
theorem twice₃_gives : twice₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [twice₃_spec] at h
  split at h
  · obtain ⟨_, r, _, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₃_body : twice₃_fn.BodyOk .none [twice₃_fn] := by
  intro va μ ⟨x₁, total₀, hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨1, "x"⟩] [] [] [(⟨0, "total"⟩, 0)]
    (fun (result₄_v : Value) (μ' : Store) => ∃ (result₄ : Int), result₄_v = .int result₄ ∧ ∃ (total₀ : Int), μ'[0]? = some [.int total₀] ∧ μ'[0]? = μ[0]? ∧ (isSInt32 total₀) ∧ (isSInt32 result₄) ∧ (result₄ ≥ 0) ∧ (result₄ < 18))
    [(⟨3, "twice"⟩, none)] [.value] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.add (.var ⟨1, "x"⟩) (.var ⟨1, "x"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.post .init [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₄, hres, w0, hc0, hf0, h⟩ => .intro x₁ (.intro result₄ (.intro w0 (⟨hc0, hf0, rfl, hres, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = (x₁ + x₁)) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (result₄ : Int), (Value.int t0) = .int result₄ ∧ ∃ (total₀ : Int), μ[0]? = some [.int total₀] ∧ μ[0]? = μ[0]? ∧ (isSInt32 total₀) ∧ (isSInt32 result₄) ∧ (result₄ ≥ 0) ∧ (result₄ < 18)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₃_correct : twice₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₃_fn]) (.cons .nil twice₃_body) (by simp)

/-- The contract of `ratio`. -/
def ratio₁₀_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], μ => ∃ (n₅ : Int) (d₆ : Int) (total₀ : Int), μ[0]? = some [.int total₀] ∧ arg0 = .int n₅ ∧ arg1 = .int d₆ ∧ (isSInt32 total₀) ∧ (isSInt32 n₅) ∧ (isSInt32 d₆) ∧ (d₆ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, μ' => ∃ (n₅ : Int) (d₆ : Int) (result₁₁ : Int) (total₀ : Int), μ'[0]? = some [.int total₀] ∧ arg0 = .int n₅ ∧ arg1 = .int d₆ ∧ res = .int result₁₁ ∧ (isSInt32 total₀) ∧ (isSInt32 result₁₁)
      | _, _, _, _ => False }

/-- `let ratio n d = ...`, with its contract. -/
def ratio₁₀_fn : RecFun where
  name := ⟨10, "ratio"⟩
  recursive := false
  x := ⟨5, "n"⟩
  rest := [⟨6, "d"⟩]
  body := (.letin ⟨8, "_"⟩ (.assign (.var ⟨0, "total"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "total"⟩)) (.var ⟨5, "n"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨-5, "%r"⟩ (.binop .div (.var ⟨5, "n"⟩) (.var ⟨6, "d"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨3, "twice"⟩, twice₃_fn.clos), (⟨0, "total"⟩, (.ref 0))]
  spec := ratio₁₀_spec

/-- The result of `ratio` is an integer. -/
theorem ratio₁₀_gives : ratio₁₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [ratio₁₀_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `ratio`. If the proof fails, write one by hand. -/
theorem ratio₁₀_body : ratio₁₀_fn.BodyOk .none [ratio₁₀_fn, twice₃_fn] := by
  intro va0 va1 μ ⟨n₅, d₆, total₀, hg0, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [⟨5, "n"⟩, ⟨6, "d"⟩] [] [] [(⟨0, "total"⟩, 0)]
    (fun (result₁₁_v : Value) (μ' : Store) => ∃ (result₁₁ : Int), result₁₁_v = .int result₁₁ ∧ ∃ (total₀ : Int), μ'[0]? = some [.int total₀] ∧ (isSInt32 total₀) ∧ (isSInt32 result₁₁))
    [(⟨10, "ratio"⟩, none), (⟨3, "twice"⟩, none)] [.value, .value] [] [] true
    (.and (.ok .init (.deref (.ref 0))) (.forall_ .val (.gives .init (.deref (.ref 0)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forall_ .int (.veq (.tmp 0) (.int (.tmp 1))) (.forall_ .int (.eq (.tmp 2) (.add (.tmp 1) (.var ⟨5, "n"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.and (.ok .init (.assign (.ref 0) (.int (.tmp 2)))) (.and (.not (.eq (.var ⟨6, "d"⟩) (.lit 0))) (.forall_ .int (.eq (.tmp 3) (.div (.var ⟨5, "n"⟩) (.var ⟨6, "d"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647))) (.post (.after .init (.assign (.ref 0) (.int (.tmp 2)))) [(.int (.tmp 3))])))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₁₁, hres, w0, hc0, h⟩ => .intro n₅ (.intro d₆ (.intro result₁₁ (.intro w0 (⟨hc0, rfl, rfl, hres, h⟩)))))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 0)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 0)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 + n₅)) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (assignV μ (Value.ref 0) (Value.int t2)).1 = true) ∧ ((¬ (d₆ = (0 : Int))) ∧ (∀ t3 : Int, (t3 = (Int.tdiv n₅ d₆)) → ((((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int))) ∧ (∃ (result₁₁ : Int), (Value.int t3) = .int result₁₁ ∧ ∃ (total₀ : Int), (assignV μ (Value.ref 0) (Value.int t2)).2[0]? = some [.int total₀] ∧ (isSInt32 total₀) ∧ (isSInt32 result₁₁)))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `ratio` meets its contract: every call of `ratio` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ratio₁₀_correct : ratio₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ratio₁₀_fn, twice₃_fn]) (.cons (.cons .nil twice₃_body) ratio₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (twice 12) in (let b = ((ratio a) (let %r = (a - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in (let %r = ((let %r = (a + b) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [ratio₁₀_fn, twice₃_fn] (.letin ⟨12, "a"⟩ (.app (.var ⟨3, "twice"⟩) (.int 12)) (.letin ⟨14, "b"⟩ (.app (.app (.var ⟨10, "ratio"⟩) (.var ⟨12, "a"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨12, "a"⟩) (.int 3)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨12, "a"⟩) (.var ⟨14, "b"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.deref (.var ⟨0, "total"⟩))) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨10, "ratio"⟩, ratio₁₀_fn.clos), (⟨3, "twice"⟩, twice₃_fn.clos), (⟨0, "total"⟩, (.ref 0))] [[(.int 0)]] := by
  generalize hμ : ([[(.int 0)]] : Store) = μ
  apply Vc.vc_body_unit [] [] [] [(⟨0, "total"⟩, 0)] (fun _ => True) [(⟨10, "ratio"⟩, some 2), (⟨3, "twice"⟩, some 1)] [.int, .int] [] []
    (.and (.pre 1 [(.int (.lit 12))] .init) (.forall_ .int .tt (.forall_ .store (.postOf 1 [(.int (.lit 12))] .init (.int (.tmp 0)) (.tmp 1)) (.forall_ .int (.eq (.tmp 2) (.tmp 0)) (.forall_ .int (.eq (.tmp 3) (.sub (.tmp 2) (.lit 3))) (.and (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647))) (.and (.pre 0 [(.int (.tmp 2)), (.int (.tmp 3))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf 0 [(.int (.tmp 2)), (.int (.tmp 3))] (.tmp 1) (.int (.tmp 4)) (.tmp 5)) (.forall_ .int (.eq (.tmp 6) (.tmp 4)) (.forall_ .int (.eq (.tmp 7) (.add (.tmp 2) (.tmp 6))) (.and (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647))) (.and (.ok (.tmp 5) (.deref (.ref 0))) (.forall_ .val (.gives (.tmp 5) (.deref (.ref 0)) (.tmp 8)) (.and (.isInt (.tmp 8)) (.forall_ .int (.veq (.tmp 8) (.int (.tmp 9))) (.forall_ .int (.eq (.tmp 10) (.add (.tmp 7) (.tmp 9))) (.and (.and (.le (.lit (-2147483648)) (.tmp 10)) (.le (.tmp 10) (.lit 2147483647))) (.post (.tmp 5) [])))))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨ratio₁₀_gives, twice₃_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((twice₃_spec.pre [(Value.int (12 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (twice₃_spec.post [(Value.int (12 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → (∀ t3 : Int, (t3 = (t2 - (3 : Int))) → ((((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int))) ∧ ((ratio₁₀_spec.pre [(Value.int t2), (Value.int t3)] (t1)) ∧ (∀ t4 : Int, True → (∀ t5 : Store, (ratio₁₀_spec.post [(Value.int t2), (Value.int t3)] (t1) (Value.int t4) (t5)) → (∀ t6 : Int, (t6 = t4) → (∀ t7 : Int, (t7 = (t2 + t6)) → ((((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (derefV t5 (Value.ref 0)) = true) ∧ (∀ t8 : Value, ((derefV t5 (Value.ref 0)) = .ok t8) → ((Value.isInt t8 = true) ∧ (∀ t9 : Int, (t8 = (Value.int t9)) → (∀ t10 : Int, (t10 = (t7 + t9)) → ((((-2147483648 : Int) ≤ t10) ∧ (t10 ≤ (2147483647 : Int))) ∧ True))))))))))))))))))
  subst hμ
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ratio₁₀_spec, twice₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let a = (twice 12) in (let b = ((ratio a) (let %r = (a - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in (let %r = ((let %r = (a + b) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨12, "a"⟩ (.app (.var ⟨3, "twice"⟩) (.int 12)) (.letin ⟨14, "b"⟩ (.app (.app (.var ⟨10, "ratio"⟩) (.var ⟨12, "a"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨12, "a"⟩) (.int 3)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨12, "a"⟩) (.var ⟨14, "b"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.deref (.var ⟨0, "total"⟩))) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨10, "ratio"⟩, ratio₁₀_fn.clos), (⟨3, "twice"⟩, twice₃_fn.clos), (⟨0, "total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [ratio₁₀_fn, twice₃_fn]) (.cons (.cons .nil twice₃_body) ratio₁₀_body) top1_wp
