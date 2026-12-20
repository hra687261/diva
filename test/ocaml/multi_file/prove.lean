import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Lib.next x = ...`, with its contract. -/
def Lib.next₃_fn : RecFun where
  name := ⟨3, "Lib.next"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "x"⟩) (.int 1)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "Lib.total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁ : Int) («Lib.total₀» : Int), μ[0]? = some [.int «Lib.total₀»] ∧ arg0 = .int x₁ ∧ ((-4611686018427387904) ≤ x₁) ∧ (x₁ ≤ 4611686018427387903) ∧ ((0 ≤ x₁) ∧ (x₁ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁ : Int) (r₄ : Int) («Lib.total₀» : Int), μ'[0]? = some [.int «Lib.total₀»] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁ ∧ res = .int r₄ ∧ ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ (r₄ = (x₁ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `Lib.next`. If the proof fails, write one by hand. -/
theorem Lib.next₃_body : Lib.next₃_fn.BodyOk .none [Lib.next₃_fn] := by
  intro va μ ⟨x₁, «Lib.total₀», hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨1, "x"⟩] [] [] [(⟨0, "Lib.total"⟩, 0)]
    (fun (r₄ : Int) (μ' : Store) => ∃ («Lib.total₀» : Int), μ'[0]? = some [.int «Lib.total₀»] ∧ μ'[0]? = μ[0]? ∧ ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ (r₄ = (x₁ + 1)))
    [(⟨3, "Lib.next"⟩, none)] [] []
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨1, "x"⟩) (.lit 1))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.appS 0 [.init] [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun r _ ⟨w0, hc0, hf0, h⟩ => .intro x₁ (.intro r (.intro w0 (⟨hc0, hf0, rfl, rfl, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = (x₁ + (1 : Int))) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ (∃ («Lib.total₀» : Int), μ[0]? = some [.int «Lib.total₀»] ∧ μ[0]? = μ[0]? ∧ ((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (x₁ + 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `Lib.next` meets its contract: every call of `Lib.next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.next₃_correct : Lib.next₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.next₃_fn]) (.cons .nil Lib.next₃_body) (by simp)

/-- `Lib.add`, which has no contract. -/
def Lib.add₁₀_val : Value := .clos [] ⟨5, "x"⟩ (.letin ⟨9, "_"⟩ (.assign (.var ⟨0, "Lib.total"⟩) (.letin ⟨6, "%t2"⟩ (.app (.var ⟨3, "Lib.next"⟩) (.var ⟨5, "x"⟩)) (.letin ⟨7, "%t1"⟩ (.deref (.var ⟨0, "Lib.total"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨7, "%t1"⟩) (.var ⟨6, "%t2"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))) (.deref (.var ⟨0, "Lib.total"⟩))) [(⟨3, "Lib.next"⟩, Lib.next₃_fn.clos), (⟨0, "Lib.total"⟩, (.ref 0))]

/-- `let twice x = ...`, with its contract. -/
def twice₁₂_fn : RecFun where
  name := ⟨12, "twice"⟩
  recursive := false
  x := ⟨11, "x"⟩
  body := (.app (.var ⟨3, "Lib.next"⟩) (.app (.var ⟨3, "Lib.next"⟩) (.var ⟨11, "x"⟩)))
  ρ := [(⟨10, "Lib.add"⟩, Lib.add₁₀_val), (⟨3, "Lib.next"⟩, Lib.next₃_fn.clos), (⟨0, "Lib.total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁₁ : Int) («Lib.total₀» : Int), μ[0]? = some [.int «Lib.total₀»] ∧ arg0 = .int x₁₁ ∧ ((-4611686018427387904) ≤ x₁₁) ∧ (x₁₁ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₁) ∧ (x₁₁ < 50))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁₁ : Int) (r₁₃ : Int) («Lib.total₀» : Int), μ'[0]? = some [.int «Lib.total₀»] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁₁ ∧ res = .int r₁₃ ∧ ((-4611686018427387904) ≤ r₁₃) ∧ (r₁₃ ≤ 4611686018427387903) ∧ (r₁₃ = (x₁₁ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₂_body : twice₁₂_fn.BodyOk .none [twice₁₂_fn, Lib.next₃_fn] := by
  intro va μ ⟨x₁₁, «Lib.total₀», hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨11, "x"⟩] [] [] [(⟨0, "Lib.total"⟩, 0)]
    (fun (r₁₃ : Int) (μ' : Store) => ∃ («Lib.total₀» : Int), μ'[0]? = some [.int «Lib.total₀»] ∧ μ'[0]? = μ[0]? ∧ ((-4611686018427387904) ≤ r₁₃) ∧ (r₁₃ ≤ 4611686018427387903) ∧ (r₁₃ = (x₁₁ + 2)))
    [(⟨12, "twice"⟩, none), (⟨3, "Lib.next"⟩, some 1)] [] []
    (.and (.appS 3 [.init] [(.int (.var ⟨11, "x"⟩))]) (.forallVal .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.var ⟨11, "x"⟩)), (.tmp 0)]) (.and (.appS 3 [(.tmp 1)] [(.tmp 0)]) (.forallVal .tt (.forallStore (.appS 4 [(.tmp 1), (.tmp 3)] [(.tmp 0), (.tmp 2)]) (.and (.isInt (.tmp 2)) (.forallInt (.veq (.tmp 2) (.int (.tmp 4))) (.appS 0 [(.tmp 3)] [(.int (.tmp 4))])))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) trivial
    (fun r _ ⟨w0, hc0, hf0, h⟩ => .intro x₁₁ (.intro r (.intro w0 (⟨hc0, hf0, rfl, rfl, h⟩))))
  kernel_show (((∃ (x₁ : Int) («Lib.total₀» : Int), μ[0]? = some [.int «Lib.total₀»] ∧ (Value.int x₁₁) = .int x₁ ∧ ((-4611686018427387904) ≤ x₁) ∧ (x₁ ≤ 4611686018427387903) ∧ ((0 ≤ x₁) ∧ (x₁ < 100))) ∧ (∀ t0 : Value, True → (∀ t1 : Store, (∃ (x₁ : Int) (r₄ : Int) («Lib.total₀» : Int), t1[0]? = some [.int «Lib.total₀»] ∧ t1[0]? = μ[0]? ∧ (Value.int x₁₁) = .int x₁ ∧ t0 = .int r₄ ∧ ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ (r₄ = (x₁ + 1))) → ((∃ (x₁ : Int) («Lib.total₀» : Int), t1[0]? = some [.int «Lib.total₀»] ∧ t0 = .int x₁ ∧ ((-4611686018427387904) ≤ x₁) ∧ (x₁ ≤ 4611686018427387903) ∧ ((0 ≤ x₁) ∧ (x₁ < 100))) ∧ (∀ t2 : Value, True → (∀ t3 : Store, (∃ (x₁ : Int) (r₄ : Int) («Lib.total₀» : Int), t3[0]? = some [.int «Lib.total₀»] ∧ t3[0]? = t1[0]? ∧ t0 = .int x₁ ∧ t2 = .int r₄ ∧ ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ (r₄ = (x₁ + 1))) → ((Value.isInt t2 = true) ∧ (∀ t4 : Int, (t2 = (Value.int t4)) → (∃ («Lib.total₀» : Int), t3[0]? = some [.int «Lib.total₀»] ∧ t3[0]? = μ[0]? ∧ ((-4611686018427387904) ≤ t4) ∧ (t4 ≤ 4611686018427387903) ∧ (t4 = (x₁₁ + 2))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₂_correct : twice₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₁₂_fn, Lib.next₃_fn]) (.cons (.cons .nil Lib.next₃_body) twice₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (let %t4 = !Lib.total in (let %t3 = (twice 4) in (let %r = (%t3 + %t4) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ())`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [twice₁₂_fn, Lib.next₃_fn] (.letin ⟨17, "_"⟩ (.letin ⟨14, "%t4"⟩ (.deref (.var ⟨0, "Lib.total"⟩)) (.letin ⟨15, "%t3"⟩ (.app (.var ⟨12, "twice"⟩) (.int 4)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "%t3"⟩) (.var ⟨14, "%t4"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit) (fun _ _ => True) [(⟨12, "twice"⟩, twice₁₂_fn.clos), (⟨10, "Lib.add"⟩, Lib.add₁₀_val), (⟨3, "Lib.next"⟩, Lib.next₃_fn.clos), (⟨0, "Lib.total"⟩, (.ref 0))] [[(.int 0)]] := by
  generalize hμ : ([[(.int 0)]] : Store) = μ
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "Lib.total"⟩, 0)] (fun _ => True) [(⟨12, "twice"⟩, some 1), (⟨3, "Lib.next"⟩, none)] [] []
    (.and (.ok .init (.deref (.ref 0))) (.forallVal (.gives .init (.deref (.ref 0)) (.tmp 0)) (.and (.appS 1 [.init] [(.int (.lit 4))]) (.forallVal .tt (.forallStore (.appS 2 [.init, (.tmp 2)] [(.int (.lit 4)), (.tmp 1)]) (.and (.isInt (.tmp 1)) (.forallInt (.veq (.tmp 1) (.int (.tmp 3))) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 4))) (.forallInt (.eq (.tmp 5) (.add (.tmp 3) (.tmp 4))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 5)) (.le (.tmp 5) (.lit 4611686018427387903))) (.forallInt (.eq (.tmp 6) (.tmp 5)) (.appS 0 [(.tmp 2)] [])))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((Outcome.isOk (derefV μ (Value.ref 0)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 0)) = .ok t0) → ((∃ (x₁₁ : Int) («Lib.total₀» : Int), μ[0]? = some [.int «Lib.total₀»] ∧ (Value.int (4 : Int)) = .int x₁₁ ∧ ((-4611686018427387904) ≤ x₁₁) ∧ (x₁₁ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₁) ∧ (x₁₁ < 50))) ∧ (∀ t1 : Value, True → (∀ t2 : Store, (∃ (x₁₁ : Int) (r₁₃ : Int) («Lib.total₀» : Int), t2[0]? = some [.int «Lib.total₀»] ∧ t2[0]? = μ[0]? ∧ (Value.int (4 : Int)) = .int x₁₁ ∧ t1 = .int r₁₃ ∧ ((-4611686018427387904) ≤ r₁₃) ∧ (r₁₃ ≤ 4611686018427387903) ∧ (r₁₃ = (x₁₁ + 2))) → ((Value.isInt t1 = true) ∧ (∀ t3 : Int, (t1 = (Value.int t3)) → ((Value.isInt t0 = true) ∧ (∀ t4 : Int, (t0 = (Value.int t4)) → (∀ t5 : Int, (t5 = (t3 + t4)) → ((((-4611686018427387904 : Int) ≤ t5) ∧ (t5 ≤ (4611686018427387903 : Int))) ∧ (∀ t6 : Int, (t6 = t5) → True))))))))))))
  subst hμ
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let _ = (let %t4 = !Lib.total in (let %t3 = (twice 4) in (let %r = (%t3 + %t4) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ())` runs without error. -/
theorem top1_safe : Holds (.letin ⟨17, "_"⟩ (.letin ⟨14, "%t4"⟩ (.deref (.var ⟨0, "Lib.total"⟩)) (.letin ⟨15, "%t3"⟩ (.app (.var ⟨12, "twice"⟩) (.int 4)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "%t3"⟩) (.var ⟨14, "%t4"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit) (fun _ _ => True) [(⟨12, "twice"⟩, twice₁₂_fn.clos), (⟨10, "Lib.add"⟩, Lib.add₁₀_val), (⟨3, "Lib.next"⟩, Lib.next₃_fn.clos), (⟨0, "Lib.total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [twice₁₂_fn, Lib.next₃_fn]) (.cons (.cons .nil Lib.next₃_body) twice₁₂_body) top1_wp
