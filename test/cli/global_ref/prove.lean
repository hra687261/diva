import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `add`. -/
def add₃_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (x₁ : Int) (total₀ : Int), μ[0]? = some [.int total₀] ∧ arg0 = .int x₁ ∧ ((0 ≤ x₁) ∧ (0 ≤ total₀))
      | _, _ => False
    post := fun
      | [arg0], _, res, μ' => ∃ (x₁ : Int) (result₄ : Int) (total₀ : Int), μ'[0]? = some [.int total₀] ∧ arg0 = .int x₁ ∧ res = .int result₄ ∧ ((result₄ = total₀) ∧ (total₀ ≥ x₁))
      | _, _, _, _ => False }

/-- `let add x = ...`, with its contract. -/
def add₃_fn : RecFun where
  name := ⟨3, "add"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨2, "_"⟩ (.assign (.var ⟨0, "total"⟩) (.binop .add (.deref (.var ⟨0, "total"⟩)) (.var ⟨1, "x"⟩))) (.deref (.var ⟨0, "total"⟩)))
  ρ := [(⟨0, "total"⟩, (.ref 0))]
  spec := add₃_spec

/-- The result of `add` is an integer. -/
theorem add₃_gives : add₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [add₃_spec] at h
  split at h
  · obtain ⟨_, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₃_body : add₃_fn.BodyOk .none [add₃_fn] := by
  intro va μ ⟨x₁, total₀, hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨1, "x"⟩] [] [] [(⟨0, "total"⟩, 0)]
    (fun (result₄_v : Value) (μ' : Store) => ∃ (result₄ : Int), result₄_v = .int result₄ ∧ ∃ (total₀ : Int), μ'[0]? = some [.int total₀] ∧ ((result₄ = total₀) ∧ (total₀ ≥ x₁)))
    [(⟨3, "add"⟩, none)] [.value] [] [] true
    (.and (.ok .init (.deref (.ref 0))) (.forallVal (.gives .init (.deref (.ref 0)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.and (.ok .init (.assign (.ref 0) (.int (.add (.tmp 1) (.var ⟨1, "x"⟩))))) (.and (.ok (.after .init (.assign (.ref 0) (.int (.add (.tmp 1) (.var ⟨1, "x"⟩))))) (.deref (.ref 0))) (.forallVal (.gives (.after .init (.assign (.ref 0) (.int (.add (.tmp 1) (.var ⟨1, "x"⟩))))) (.deref (.ref 0)) (.tmp 2)) (.and (.isInt (.tmp 2)) (.forallInt (.veq (.tmp 2) (.int (.tmp 3))) (.appS 0 [(.after .init (.assign (.ref 0) (.int (.add (.tmp 1) (.var ⟨1, "x"⟩)))))] [(.int (.tmp 3))]))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₄, hres, w0, hc0, h⟩ => .intro x₁ (.intro result₄ (.intro w0 (⟨hc0, rfl, hres, h⟩))))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 0)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 0)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → ((Outcome.isOk (assignV μ (Value.ref 0) (Value.int (t1 + x₁))).1 = true) ∧ ((Outcome.isOk (derefV (assignV μ (Value.ref 0) (Value.int (t1 + x₁))).2 (Value.ref 0)) = true) ∧ (∀ t2 : Value, ((derefV (assignV μ (Value.ref 0) (Value.int (t1 + x₁))).2 (Value.ref 0)) = .ok t2) → ((Value.isInt t2 = true) ∧ (∀ t3 : Int, (t2 = (Value.int t3)) → (∃ (result₄ : Int), (Value.int t3) = .int result₄ ∧ ∃ (total₀ : Int), (assignV μ (Value.ref 0) (Value.int (t1 + x₁))).2[0]? = some [.int total₀] ∧ ((result₄ = total₀) ∧ (total₀ ≥ x₁)))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₃_correct : add₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add₃_fn]) (.cons .nil add₃_body) (by simp)

/-- The contract of `double`. -/
def double₆_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (x₅ : Int) (total₀ : Int), μ[0]? = some [.int total₀] ∧ arg0 = .int x₅ ∧ True
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₅ : Int) (result₇ : Int) (total₀ : Int), μ'[0]? = some [.int total₀] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₅ ∧ res = .int result₇ ∧ (result₇ = (2 * x₅))
      | _, _, _, _ => False }

/-- `let double x = ...`, with its contract. -/
def double₆_fn : RecFun where
  name := ⟨6, "double"⟩
  recursive := false
  x := ⟨5, "x"⟩
  body := (.binop .mul (.int 2) (.var ⟨5, "x"⟩))
  ρ := [(⟨3, "add"⟩, add₃_fn.clos), (⟨0, "total"⟩, (.ref 0))]
  spec := double₆_spec

/-- The result of `double` is an integer. -/
theorem double₆_gives : double₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [double₆_spec] at h
  split at h
  · obtain ⟨_, r, _, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₆_body : double₆_fn.BodyOk .none [double₆_fn, add₃_fn] := by
  intro va μ ⟨x₅, total₀, hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨5, "x"⟩] [] [] [(⟨0, "total"⟩, 0)]
    (fun (result₇_v : Value) (μ' : Store) => ∃ (result₇ : Int), result₇_v = .int result₇ ∧ ∃ (total₀ : Int), μ'[0]? = some [.int total₀] ∧ μ'[0]? = μ[0]? ∧ (result₇ = (2 * x₅)))
    [(⟨6, "double"⟩, none), (⟨3, "add"⟩, none)] [.value, .value] [] [] true
    (.appS 0 [.init] [(.int (.mul (.lit 2) (.var ⟨5, "x"⟩)))])
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₇, hres, w0, hc0, hf0, h⟩ => .intro x₅ (.intro result₇ (.intro w0 (⟨hc0, hf0, rfl, hres, h⟩))))
  kernel_show ((∃ (result₇ : Int), (Value.int ((2 : Int) * x₅)) = .int result₇ ∧ ∃ (total₀ : Int), μ[0]? = some [.int total₀] ∧ μ[0]? = μ[0]? ∧ (result₇ = (2 * x₅))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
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
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "total"⟩, 0)] (fun _ => True) [(⟨6, "double"⟩, some 1), (⟨3, "add"⟩, some 1)] [.int, .int] [] []
    (.and (.appS 3 [.init] [(.int (.lit 5))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.lit 5)), (.int (.tmp 0))]) (.forallInt (.eq (.tmp 2) (.tmp 0)) (.and (.appS 1 [(.tmp 1)] [(.int (.lit 3))]) (.forallInt .tt (.forallStore (.appS 2 [(.tmp 1), (.tmp 4)] [(.int (.lit 3)), (.int (.tmp 3))]) (.forallInt (.eq (.tmp 5) (.tmp 3)) (.and (.appS 3 [(.tmp 4)] [(.int (.lit 1))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 4), (.tmp 7)] [(.int (.lit 1)), (.int (.tmp 6))]) (.appS 0 [(.tmp 7)] []))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨double₆_gives, add₃_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((add₃_spec.pre [(Value.int (5 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (add₃_spec.post [(Value.int (5 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → ((double₆_spec.pre [(Value.int (3 : Int))] (t1)) ∧ (∀ t3 : Int, True → (∀ t4 : Store, (double₆_spec.post [(Value.int (3 : Int))] (t1) (Value.int t3) (t4)) → (∀ t5 : Int, (t5 = t3) → ((add₃_spec.pre [(Value.int (1 : Int))] (t4)) ∧ (∀ t6 : Int, True → (∀ t7 : Store, (add₃_spec.post [(Value.int (1 : Int))] (t4) (Value.int t6) (t7)) → True)))))))))))
  subst hμ
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, double₆_spec, add₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (add 5) in (let _ = (double 3) in (add 1)))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨8, "_"⟩ (.app (.var ⟨3, "add"⟩) (.int 5)) (.letin ⟨9, "_"⟩ (.app (.var ⟨6, "double"⟩) (.int 3)) (.app (.var ⟨3, "add"⟩) (.int 1)))) (fun _ _ => True) [(⟨6, "double"⟩, double₆_fn.clos), (⟨3, "add"⟩, add₃_fn.clos), (⟨0, "total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [double₆_fn, add₃_fn]) (.cons (.cons .nil add₃_body) double₆_body) top1_wp
