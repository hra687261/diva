import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let add x = ...`, with its contract. -/
def add₃_fn : RecFun where
  name := ⟨3, "add"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨2, "_"⟩ (.assign (.var ⟨0, "total"⟩) (.binop .add (.deref (.var ⟨0, "total"⟩)) (.var ⟨1, "x"⟩))) (.deref (.var ⟨0, "total"⟩)))
  ρ := [(⟨0, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁ : Int) (total₀ : Int), μ[0]? = some [.int total₀] ∧ arg0 = .int x₁ ∧ ((0 ≤ x₁) ∧ (0 ≤ total₀))
      | _, _ => False
    post := fun
      | [arg0], _, res, μ' => ∃ (x₁ : Int) (result₄ : Int) (total₀ : Int), μ'[0]? = some [.int total₀] ∧ arg0 = .int x₁ ∧ res = .int result₄ ∧ ((result₄ = total₀) ∧ (total₀ ≥ x₁))
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₃_body : add₃_fn.BodyOk .none [add₃_fn] := by
  intro va μ ⟨x₁, total₀, hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨1, "x"⟩] [] [] [(⟨0, "total"⟩, 0)]
    (fun (result₄ : Int) (μ' : Store) => ∃ (total₀ : Int), μ'[0]? = some [.int total₀] ∧ ((result₄ = total₀) ∧ (total₀ ≥ x₁)))
    [(⟨3, "add"⟩, none)] [] []
    (.and (.ok .init (.deref (.ref 0))) (.forallVal (.gives .init (.deref (.ref 0)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.and (.ok .init (.assign (.ref 0) (.int (.add (.tmp 1) (.var ⟨1, "x"⟩))))) (.and (.ok (.after .init (.assign (.ref 0) (.int (.add (.tmp 1) (.var ⟨1, "x"⟩))))) (.deref (.ref 0))) (.forallVal (.gives (.after .init (.assign (.ref 0) (.int (.add (.tmp 1) (.var ⟨1, "x"⟩))))) (.deref (.ref 0)) (.tmp 2)) (.and (.isInt (.tmp 2)) (.forallInt (.veq (.tmp 2) (.int (.tmp 3))) (.appS 0 [(.after .init (.assign (.ref 0) (.int (.add (.tmp 1) (.var ⟨1, "x"⟩)))))] [(.int (.tmp 3))]))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun r _ ⟨w0, hc0, h⟩ => .intro x₁ (.intro r (.intro w0 (⟨hc0, rfl, rfl, h⟩))))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 0)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 0)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → ((Outcome.isOk (assignV μ (Value.ref 0) (Value.int (t1 + x₁))).1 = true) ∧ ((Outcome.isOk (derefV (assignV μ (Value.ref 0) (Value.int (t1 + x₁))).2 (Value.ref 0)) = true) ∧ (∀ t2 : Value, ((derefV (assignV μ (Value.ref 0) (Value.int (t1 + x₁))).2 (Value.ref 0)) = .ok t2) → ((Value.isInt t2 = true) ∧ (∀ t3 : Int, (t2 = (Value.int t3)) → (∃ (total₀ : Int), (assignV μ (Value.ref 0) (Value.int (t1 + x₁))).2[0]? = some [.int total₀] ∧ ((t3 = total₀) ∧ (total₀ ≥ x₁)))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₃_correct : add₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add₃_fn]) (.cons .nil add₃_body) (by simp)

/-- `let double x = ...`, with its contract. -/
def double₆_fn : RecFun where
  name := ⟨6, "double"⟩
  recursive := false
  x := ⟨5, "x"⟩
  body := (.binop .mul (.int 2) (.var ⟨5, "x"⟩))
  ρ := [(⟨3, "add"⟩, add₃_fn.clos), (⟨0, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₅ : Int) (total₀ : Int), μ[0]? = some [.int total₀] ∧ arg0 = .int x₅ ∧ True
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₅ : Int) (result₇ : Int) (total₀ : Int), μ'[0]? = some [.int total₀] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₅ ∧ res = .int result₇ ∧ (result₇ = (2 * x₅))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₆_body : double₆_fn.BodyOk .none [double₆_fn, add₃_fn] := by
  intro va μ ⟨x₅, total₀, hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨5, "x"⟩] [] [] [(⟨0, "total"⟩, 0)]
    (fun (result₇ : Int) (μ' : Store) => ∃ (total₀ : Int), μ'[0]? = some [.int total₀] ∧ μ'[0]? = μ[0]? ∧ (result₇ = (2 * x₅)))
    [(⟨6, "double"⟩, none), (⟨3, "add"⟩, none)] [] []
    (.appS 0 [.init] [(.int (.mul (.lit 2) (.var ⟨5, "x"⟩)))])
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun r _ ⟨w0, hc0, hf0, h⟩ => .intro x₅ (.intro r (.intro w0 (⟨hc0, hf0, rfl, rfl, h⟩))))
  kernel_show ((∃ (total₀ : Int), μ[0]? = some [.int total₀] ∧ μ[0]? = μ[0]? ∧ (((2 : Int) * x₅) = (2 * x₅))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₆_correct : double₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₆_fn, add₃_fn]) (.cons (.cons .nil add₃_body) double₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (add 5) in (let _ = (double 3) in (add 1)))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [double₆_fn, add₃_fn] (.letin ⟨8, "_"⟩ (.app (.var ⟨3, "add"⟩) (.int 5)) (.letin ⟨9, "_"⟩ (.app (.var ⟨6, "double"⟩) (.int 3)) (.app (.var ⟨3, "add"⟩) (.int 1)))) (fun _ _ => True) [(⟨6, "double"⟩, double₆_fn.clos), (⟨3, "add"⟩, add₃_fn.clos), (⟨0, "total"⟩, (.ref 0))] [[(.int 0)]] := by
  generalize hμ : ([[(.int 0)]] : Store) = μ
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "total"⟩, 0)] (fun _ => True) [(⟨6, "double"⟩, some 1), (⟨3, "add"⟩, some 1)] [] []
    (.and (.appS 3 [.init] [(.int (.lit 5))]) (.forallVal .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.lit 5)), (.tmp 0)]) (.and (.appS 1 [(.tmp 1)] [(.int (.lit 3))]) (.forallVal .tt (.forallStore (.appS 2 [(.tmp 1), (.tmp 3)] [(.int (.lit 3)), (.tmp 2)]) (.and (.appS 3 [(.tmp 3)] [(.int (.lit 1))]) (.forallVal .tt (.forallStore (.appS 4 [(.tmp 3), (.tmp 5)] [(.int (.lit 1)), (.tmp 4)]) (.appS 0 [(.tmp 5)] []))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((∃ (x₁ : Int) (total₀ : Int), μ[0]? = some [.int total₀] ∧ (Value.int (5 : Int)) = .int x₁ ∧ ((0 ≤ x₁) ∧ (0 ≤ total₀))) ∧ (∀ t0 : Value, True → (∀ t1 : Store, (∃ (x₁ : Int) (result₄ : Int) (total₀ : Int), t1[0]? = some [.int total₀] ∧ (Value.int (5 : Int)) = .int x₁ ∧ t0 = .int result₄ ∧ ((result₄ = total₀) ∧ (total₀ ≥ x₁))) → ((∃ (x₅ : Int) (total₀ : Int), t1[0]? = some [.int total₀] ∧ (Value.int (3 : Int)) = .int x₅ ∧ True) ∧ (∀ t2 : Value, True → (∀ t3 : Store, (∃ (x₅ : Int) (result₇ : Int) (total₀ : Int), t3[0]? = some [.int total₀] ∧ t3[0]? = t1[0]? ∧ (Value.int (3 : Int)) = .int x₅ ∧ t2 = .int result₇ ∧ (result₇ = (2 * x₅))) → ((∃ (x₁ : Int) (total₀ : Int), t3[0]? = some [.int total₀] ∧ (Value.int (1 : Int)) = .int x₁ ∧ ((0 ≤ x₁) ∧ (0 ≤ total₀))) ∧ (∀ t4 : Value, True → (∀ t5 : Store, (∃ (x₁ : Int) (result₄ : Int) (total₀ : Int), t5[0]? = some [.int total₀] ∧ (Value.int (1 : Int)) = .int x₁ ∧ t4 = .int result₄ ∧ ((result₄ = total₀) ∧ (total₀ ≥ x₁))) → True)))))))))
  subst hμ
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let _ = (add 5) in (let _ = (double 3) in (add 1)))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨8, "_"⟩ (.app (.var ⟨3, "add"⟩) (.int 5)) (.letin ⟨9, "_"⟩ (.app (.var ⟨6, "double"⟩) (.int 3)) (.app (.var ⟨3, "add"⟩) (.int 1)))) (fun _ _ => True) [(⟨6, "double"⟩, double₆_fn.clos), (⟨3, "add"⟩, add₃_fn.clos), (⟨0, "total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [double₆_fn, add₃_fn]) (.cons (.cons .nil add₃_body) double₆_body) top1_wp
