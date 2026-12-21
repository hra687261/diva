import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `inv`. -/
def inv₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (d₀ : Int), arg0 = .int d₀ ∧ (isSInt32 d₀) ∧ (d₀ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (d₀ : Int) (result₃ : Int), arg0 = .int d₀ ∧ res = .int result₃ ∧ (isSInt32 result₃)
      | _, _, _, _ => False }

/-- `let inv d = ...`, with its contract. -/
def inv₂_fn : RecFun where
  name := ⟨2, "inv"⟩
  recursive := false
  x := ⟨0, "d"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.int 100) (.var ⟨0, "d"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := inv₂_spec

/-- The result of `inv` is an integer. -/
theorem inv₂_gives : inv₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [inv₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₂_body : inv₂_fn.BodyOk .none [inv₂_fn] := by
  intro va μ ⟨d₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "d"⟩] [] [] []
    (fun (result₃_v : Value) (μ' : Store) => ∃ (result₃ : Int), result₃_v = .int result₃ ∧ (isSInt32 result₃))
    [(⟨2, "inv"⟩, none)] [.value] [] [] true
    (.and (.not (.eq (.var ⟨0, "d"⟩) (.lit 0))) (.forallInt (.eq (.tmp 0) (.div (.lit 100) (.var ⟨0, "d"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.appS 0 [.init] [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₃, hres, h⟩ => .intro d₀ (.intro result₃ (⟨rfl, hres, h⟩)))
  kernel_show (((¬ (d₀ = (0 : Int))) ∧ (∀ t0 : Int, (t0 = (Int.tdiv (100 : Int) d₀)) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (result₃ : Int), (Value.int t0) = .int result₃ ∧ (isSInt32 result₃))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₂_correct : inv₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₂_fn]) (.cons .nil inv₂_body) (by simp)

/-- The contract of `one`. -/
def one₆_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (z₄ : Int), arg0 = .int z₄ ∧ (isSInt32 z₄) ∧ (¬ (z₄ ≠ 0))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (z₄ : Int) (result₇ : Int), arg0 = .int z₄ ∧ res = .int result₇ ∧ (isSInt32 result₇) ∧ (result₇ = 1)
      | _, _, _, _ => False }

/-- `let one z = ...`, with its contract. -/
def one₆_fn : RecFun where
  name := ⟨6, "one"⟩
  recursive := false
  x := ⟨4, "z"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨4, "z"⟩) (.int 1)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨2, "inv"⟩, inv₂_fn.clos)]
  spec := one₆_spec

/-- The result of `one` is an integer. -/
theorem one₆_gives : one₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [one₆_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `one`. If the proof fails, write one by hand. -/
theorem one₆_body : one₆_fn.BodyOk .none [one₆_fn, inv₂_fn] := by
  intro va μ ⟨z₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨4, "z"⟩] [] [] []
    (fun (result₇_v : Value) (μ' : Store) => ∃ (result₇ : Int), result₇_v = .int result₇ ∧ (isSInt32 result₇) ∧ (result₇ = 1))
    [(⟨6, "one"⟩, none), (⟨2, "inv"⟩, none)] [.value, .value] [] [] true
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨4, "z"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.appS 0 [.init] [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₇, hres, h⟩ => .intro z₄ (.intro result₇ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (z₄ + (1 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (result₇ : Int), (Value.int t0) = .int result₇ ∧ (isSInt32 result₇) ∧ (result₇ = 1)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `one` meets its contract: every call of `one` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem one₆_correct : one₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [one₆_fn, inv₂_fn]) (.cons (.cons .nil inv₂_body) one₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((one 0) + (inv 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [one₆_fn, inv₂_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨6, "one"⟩) (.int 0)) (.app (.var ⟨2, "inv"⟩) (.int 0))) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨6, "one"⟩, one₆_fn.clos), (⟨2, "inv"⟩, inv₂_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨6, "one"⟩, some 1), (⟨2, "inv"⟩, some 1)] [.int, .int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 0))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 0)), (.int (.tmp 0))]) (.and (.appS 3 [(.tmp 1)] [(.int (.lit 0))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 1), (.tmp 3)] [(.int (.lit 0)), (.int (.tmp 2))]) (.forallInt (.eq (.tmp 4) (.add (.tmp 0) (.tmp 2))) (.and (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647))) (.appS 0 [(.tmp 3)] [])))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨one₆_gives, inv₂_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((one₆_spec.pre [(Value.int (0 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (one₆_spec.post [(Value.int (0 : Int))] (μ) (Value.int t0) (t1)) → ((inv₂_spec.pre [(Value.int (0 : Int))] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (inv₂_spec.post [(Value.int (0 : Int))] (t1) (Value.int t2) (t3)) → (∀ t4 : Int, (t4 = (t0 + t2)) → ((((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int))) ∧ True))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, one₆_spec, inv₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let %r = ((one 0) + (inv 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨6, "one"⟩) (.int 0)) (.app (.var ⟨2, "inv"⟩) (.int 0))) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨6, "one"⟩, one₆_fn.clos), (⟨2, "inv"⟩, inv₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [one₆_fn, inv₂_fn]) (.cons (.cons .nil inv₂_body) one₆_body) (top1_wp μ)
