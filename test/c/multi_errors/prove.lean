import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let twice x = ...`, with its contract. -/
def twice₃_fn : RecFun where
  name := ⟨3, "twice"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "x"⟩) (.var ⟨1, "x"⟩)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁ : Int) (total₀ : Int), μ[0]? = some [.int total₀] ∧ arg0 = .int x₁ ∧ (isSInt32 total₀) ∧ (isSInt32 x₁) ∧ ((0 ≤ x₁) ∧ (x₁ < 10))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁ : Int) (result₄ : Int) (total₀ : Int), μ'[0]? = some [.int total₀] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁ ∧ res = .int result₄ ∧ (isSInt32 total₀) ∧ (isSInt32 result₄) ∧ (result₄ ≥ 0) ∧ (result₄ < 18)
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₃_body : twice₃_fn.BodyOk .none [twice₃_fn] := by
  intro va μ ⟨x₁, total₀, hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨1, "x"⟩] [] [] [(⟨0, "total"⟩, 0)]
    (fun (result₄ : Int) (μ' : Store) => ∃ (total₀ : Int), μ'[0]? = some [.int total₀] ∧ μ'[0]? = μ[0]? ∧ (isSInt32 total₀) ∧ (isSInt32 result₄) ∧ (result₄ ≥ 0) ∧ (result₄ < 18))
    [(⟨3, "twice"⟩, none)] [] []
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨1, "x"⟩) (.var ⟨1, "x"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.appS 0 [.init] [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun r _ ⟨w0, hc0, hf0, h⟩ => .intro x₁ (.intro r (.intro w0 (⟨hc0, hf0, rfl, rfl, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = (x₁ + x₁)) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (total₀ : Int), μ[0]? = some [.int total₀] ∧ μ[0]? = μ[0]? ∧ (isSInt32 total₀) ∧ (isSInt32 t0) ∧ (t0 ≥ 0) ∧ (t0 < 18)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₃_correct : twice₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₃_fn]) (.cons .nil twice₃_body) (by simp)

/-- `let ratio n d = ...`, with its contract. -/
def ratio₁₀_fn : RecFun where
  name := ⟨10, "ratio"⟩
  recursive := false
  x := ⟨5, "n"⟩
  rest := [⟨6, "d"⟩]
  body := (.letin ⟨8, "_"⟩ (.assign (.var ⟨0, "total"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "total"⟩)) (.var ⟨5, "n"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨-5, "%r"⟩ (.binop .div (.var ⟨5, "n"⟩) (.var ⟨6, "d"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨3, "twice"⟩, twice₃_fn.clos), (⟨0, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0, arg1], μ => ∃ (n₅ : Int) (d₆ : Int) (total₀ : Int), μ[0]? = some [.int total₀] ∧ arg0 = .int n₅ ∧ arg1 = .int d₆ ∧ (isSInt32 total₀) ∧ (isSInt32 n₅) ∧ (isSInt32 d₆) ∧ (d₆ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, μ' => ∃ (n₅ : Int) (d₆ : Int) (result₁₁ : Int) (total₀ : Int), μ'[0]? = some [.int total₀] ∧ arg0 = .int n₅ ∧ arg1 = .int d₆ ∧ res = .int result₁₁ ∧ (isSInt32 total₀) ∧ (isSInt32 result₁₁)
      | _, _, _, _ => False }

/-- The proof obligation of `ratio`. If the proof fails, write one by hand. -/
theorem ratio₁₀_body : ratio₁₀_fn.BodyOk .none [ratio₁₀_fn, twice₃_fn] := by
  intro va0 va1 μ ⟨n₅, d₆, total₀, hg0, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body_st [⟨5, "n"⟩, ⟨6, "d"⟩] [] [] [(⟨0, "total"⟩, 0)]
    (fun (result₁₁ : Int) (μ' : Store) => ∃ (total₀ : Int), μ'[0]? = some [.int total₀] ∧ (isSInt32 total₀) ∧ (isSInt32 result₁₁))
    [(⟨10, "ratio"⟩, none), (⟨3, "twice"⟩, none)] [] []
    (.and (.ok .init (.deref (.ref 0))) (.forallVal (.gives .init (.deref (.ref 0)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.forallInt (.eq (.tmp 2) (.add (.tmp 1) (.var ⟨5, "n"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.and (.ok .init (.assign (.ref 0) (.int (.tmp 2)))) (.and (.not (.eq (.var ⟨6, "d"⟩) (.lit 0))) (.forallInt (.eq (.tmp 3) (.div (.var ⟨5, "n"⟩) (.var ⟨6, "d"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647))) (.appS 0 [(.after .init (.assign (.ref 0) (.int (.tmp 2))))] [(.int (.tmp 3))])))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun r _ ⟨w0, hc0, h⟩ => .intro n₅ (.intro d₆ (.intro r (.intro w0 (⟨hc0, rfl, rfl, rfl, h⟩)))))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 0)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 0)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 + n₅)) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (assignV μ (Value.ref 0) (Value.int t2)).1 = true) ∧ ((¬ (d₆ = (0 : Int))) ∧ (∀ t3 : Int, (t3 = (Int.tdiv n₅ d₆)) → ((((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int))) ∧ (∃ (total₀ : Int), (assignV μ (Value.ref 0) (Value.int t2)).2[0]? = some [.int total₀] ∧ (isSInt32 total₀) ∧ (isSInt32 t3)))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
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
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "total"⟩, 0)] (fun _ => True) [(⟨10, "ratio"⟩, some 2), (⟨3, "twice"⟩, some 1)] [] []
    (.and (.appS 3 [.init] [(.int (.lit 12))]) (.forallVal .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.lit 12)), (.tmp 0)]) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 2))) (.forallInt (.eq (.tmp 3) (.sub (.tmp 2) (.lit 3))) (.and (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647))) (.and (.appS 1 [(.tmp 1)] [(.tmp 0), (.int (.tmp 3))]) (.forallVal .tt (.forallStore (.appS 2 [(.tmp 1), (.tmp 5)] [(.tmp 0), (.int (.tmp 3)), (.tmp 4)]) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 6))) (.and (.isInt (.tmp 4)) (.forallInt (.veq (.tmp 4) (.int (.tmp 7))) (.forallInt (.eq (.tmp 8) (.add (.tmp 6) (.tmp 7))) (.and (.and (.le (.lit (-2147483648)) (.tmp 8)) (.le (.tmp 8) (.lit 2147483647))) (.and (.ok (.tmp 5) (.deref (.ref 0))) (.forallVal (.gives (.tmp 5) (.deref (.ref 0)) (.tmp 9)) (.and (.isInt (.tmp 9)) (.forallInt (.veq (.tmp 9) (.int (.tmp 10))) (.forallInt (.eq (.tmp 11) (.add (.tmp 8) (.tmp 10))) (.and (.and (.le (.lit (-2147483648)) (.tmp 11)) (.le (.tmp 11) (.lit 2147483647))) (.appS 0 [(.tmp 5)] [])))))))))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((∃ (x₁ : Int) (total₀ : Int), μ[0]? = some [.int total₀] ∧ (Value.int (12 : Int)) = .int x₁ ∧ (isSInt32 total₀) ∧ (isSInt32 x₁) ∧ ((0 ≤ x₁) ∧ (x₁ < 10))) ∧ (∀ t0 : Value, True → (∀ t1 : Store, (∃ (x₁ : Int) (result₄ : Int) (total₀ : Int), t1[0]? = some [.int total₀] ∧ t1[0]? = μ[0]? ∧ (Value.int (12 : Int)) = .int x₁ ∧ t0 = .int result₄ ∧ (isSInt32 total₀) ∧ (isSInt32 result₄) ∧ (result₄ ≥ 0) ∧ (result₄ < 18)) → ((Value.isInt t0 = true) ∧ (∀ t2 : Int, (t0 = (Value.int t2)) → (∀ t3 : Int, (t3 = (t2 - (3 : Int))) → ((((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int))) ∧ ((∃ (n₅ : Int) (d₆ : Int) (total₀ : Int), t1[0]? = some [.int total₀] ∧ t0 = .int n₅ ∧ (Value.int t3) = .int d₆ ∧ (isSInt32 total₀) ∧ (isSInt32 n₅) ∧ (isSInt32 d₆) ∧ (d₆ ≠ 0)) ∧ (∀ t4 : Value, True → (∀ t5 : Store, (∃ (n₅ : Int) (d₆ : Int) (result₁₁ : Int) (total₀ : Int), t5[0]? = some [.int total₀] ∧ t0 = .int n₅ ∧ (Value.int t3) = .int d₆ ∧ t4 = .int result₁₁ ∧ (isSInt32 total₀) ∧ (isSInt32 result₁₁)) → ((Value.isInt t0 = true) ∧ (∀ t6 : Int, (t0 = (Value.int t6)) → ((Value.isInt t4 = true) ∧ (∀ t7 : Int, (t4 = (Value.int t7)) → (∀ t8 : Int, (t8 = (t6 + t7)) → ((((-2147483648 : Int) ≤ t8) ∧ (t8 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (derefV t5 (Value.ref 0)) = true) ∧ (∀ t9 : Value, ((derefV t5 (Value.ref 0)) = .ok t9) → ((Value.isInt t9 = true) ∧ (∀ t10 : Int, (t9 = (Value.int t10)) → (∀ t11 : Int, (t11 = (t8 + t10)) → ((((-2147483648 : Int) ≤ t11) ∧ (t11 ≤ (2147483647 : Int))) ∧ True))))))))))))))))))))))
  subst hμ
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let a = (twice 12) in (let b = ((ratio a) (let %r = (a - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in (let %r = ((let %r = (a + b) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨12, "a"⟩ (.app (.var ⟨3, "twice"⟩) (.int 12)) (.letin ⟨14, "b"⟩ (.app (.app (.var ⟨10, "ratio"⟩) (.var ⟨12, "a"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨12, "a"⟩) (.int 3)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨12, "a"⟩) (.var ⟨14, "b"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.deref (.var ⟨0, "total"⟩))) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨10, "ratio"⟩, ratio₁₀_fn.clos), (⟨3, "twice"⟩, twice₃_fn.clos), (⟨0, "total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [ratio₁₀_fn, twice₃_fn]) (.cons (.cons .nil twice₃_body) ratio₁₀_body) top1_wp
