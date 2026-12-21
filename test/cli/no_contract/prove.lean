import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `half`. -/
def half₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result : Int), arg0 = .int x₀ ∧ res = .int result ∧ True
      | _, _, _, _ => False }

/-- `let half x = ...`, without a contract: it gets the empty contract. Its proof
    says that `half` doesn't fail on integers. -/
def half₁_fn : RecFun where
  name := ⟨1, "half"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .div (.var ⟨0, "x"⟩) (.int 2))
  ρ := []
  spec := half₁_spec

/-- The result of `half` is an integer. -/
theorem half₁_gives : half₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [half₁_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `half`. If the proof fails, write one by hand. -/
theorem half₁_body : half₁_fn.BodyOk .none [half₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun (result_v : Value) (μ' : Store) => ∃ (result : Int), result_v = .int result ∧ True)
    [(⟨1, "half"⟩, none)] [.value] [] [] true
    (.appS 0 [.init] [(.int (.div (.var ⟨0, "x"⟩) (.lit 2)))])
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result, hres, h⟩ => .intro x₀ (.intro result (⟨rfl, hres, h⟩)))
  kernel_show ((∃ (result : Int), (Value.int (Int.tdiv x₀ (2 : Int))) = .int result ∧ True))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `half` meets its contract: every call of `half` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem half₁_correct : half₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [half₁_fn]) (.cons .nil half₁_body) (by simp)

/-- The contract of `inv`. -/
def inv₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₂ : Int), arg0 = .int x₂ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₂ : Int) (result : Int), arg0 = .int x₂ ∧ res = .int result ∧ True
      | _, _, _, _ => False }

/-- `let inv x = ...`, without a contract: it gets the empty contract. Its proof
    says that `inv` doesn't fail on integers. -/
def inv₃_fn : RecFun where
  name := ⟨3, "inv"⟩
  recursive := false
  x := ⟨2, "x"⟩
  body := (.binop .div (.int 100) (.var ⟨2, "x"⟩))
  ρ := [(⟨1, "half"⟩, half₁_fn.clos)]
  spec := inv₃_spec

/-- The result of `inv` is an integer. -/
theorem inv₃_gives : inv₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [inv₃_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₃_body : inv₃_fn.BodyOk .none [inv₃_fn, half₁_fn] := by
  intro va μ ⟨x₂, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨2, "x"⟩] [] [] []
    (fun (result_v : Value) (μ' : Store) => ∃ (result : Int), result_v = .int result ∧ True)
    [(⟨3, "inv"⟩, none), (⟨1, "half"⟩, none)] [.value, .value] [] [] true
    (.and (.not (.eq (.var ⟨2, "x"⟩) (.lit 0))) (.appS 0 [.init] [(.int (.div (.lit 100) (.var ⟨2, "x"⟩)))]))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result, hres, h⟩ => .intro x₂ (.intro result (⟨rfl, hres, h⟩)))
  kernel_show (((¬ (x₂ = (0 : Int))) ∧ (∃ (result : Int), (Value.int (Int.tdiv (100 : Int) x₂)) = .int result ∧ True)))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₃_correct : inv₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₃_fn, half₁_fn]) (.cons (.cons .nil half₁_body) inv₃_body) (by simp)

/-- `unused`, which has no contract. -/
def unused₅_val : Value := .clos [] ⟨4, "x"⟩ (.binop .div (.int 1) (.int 0)) [(⟨3, "inv"⟩, inv₃_fn.clos), (⟨1, "half"⟩, half₁_fn.clos)]

/-- The contract of `f`. -/
def f₇_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (r₈ : Int), arg0 = .int x₆ ∧ res = .int r₈ ∧ True
      | _, _, _, _ => False }

/-- `let f x = ...`, with its contract. -/
def f₇_fn : RecFun where
  name := ⟨7, "f"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.binop .add (.app (.var ⟨1, "half"⟩) (.var ⟨6, "x"⟩)) (.app (.var ⟨3, "inv"⟩) (.var ⟨6, "x"⟩)))
  ρ := [(⟨5, "unused"⟩, unused₅_val), (⟨3, "inv"⟩, inv₃_fn.clos), (⟨1, "half"⟩, half₁_fn.clos)]
  spec := f₇_spec

/-- The result of `f` is an integer. -/
theorem f₇_gives : f₇_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [f₇_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₇_body : f₇_fn.BodyOk .none [f₇_fn, inv₃_fn, half₁_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨6, "x"⟩] [] [] []
    (fun (r₈_v : Value) (μ' : Store) => ∃ (r₈ : Int), r₈_v = .int r₈ ∧ True)
    [(⟨7, "f"⟩, none), (⟨3, "inv"⟩, some 1), (⟨1, "half"⟩, some 1)] [.value, .int, .int] [] [] true
    (.and (.appS 5 [.init] [(.int (.var ⟨6, "x"⟩))]) (.forallInt .tt (.forallStore (.appS 6 [.init, (.tmp 1)] [(.int (.var ⟨6, "x"⟩)), (.int (.tmp 0))]) (.and (.appS 3 [(.tmp 1)] [(.int (.var ⟨6, "x"⟩))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 1), (.tmp 3)] [(.int (.var ⟨6, "x"⟩)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [(.int (.add (.tmp 0) (.tmp 2)))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, inv₃_gives, half₁_gives, trivial⟩) trivial
    (fun _ _ ⟨r₈, hres, h⟩ => .intro x₆ (.intro r₈ (⟨rfl, hres, h⟩)))
  kernel_show (((half₁_spec.pre [(Value.int x₆)] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (half₁_spec.post [(Value.int x₆)] (μ) (Value.int t0) (t1)) → ((inv₃_spec.pre [(Value.int x₆)] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (inv₃_spec.post [(Value.int x₆)] (t1) (Value.int t2) (t3)) → (∃ (r₈ : Int), (Value.int (t0 + t2)) = .int r₈ ∧ True))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, inv₃_spec, half₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₇_correct : f₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₇_fn, inv₃_fn, half₁_fn]) (.cons (.cons (.cons .nil half₁_body) inv₃_body) f₇_body) (by simp)

/-- The proof obligation of the top-level expression `(f 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [f₇_fn, inv₃_fn, half₁_fn] (.app (.var ⟨7, "f"⟩) (.int 3)) (fun _ _ => True) [(⟨7, "f"⟩, f₇_fn.clos), (⟨5, "unused"⟩, unused₅_val), (⟨3, "inv"⟩, inv₃_fn.clos), (⟨1, "half"⟩, half₁_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨7, "f"⟩, some 1), (⟨3, "inv"⟩, none), (⟨1, "half"⟩, none)] [.int, .value, .value] [] []
    (.and (.appS 1 [.init] [(.int (.lit 3))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 3)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨f₇_gives, trivial, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((f₇_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (f₇_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, f₇_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(f 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨7, "f"⟩) (.int 3)) (fun _ _ => True) [(⟨7, "f"⟩, f₇_fn.clos), (⟨5, "unused"⟩, unused₅_val), (⟨3, "inv"⟩, inv₃_fn.clos), (⟨1, "half"⟩, half₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [f₇_fn, inv₃_fn, half₁_fn]) (.cons (.cons (.cons .nil half₁_body) inv₃_body) f₇_body) (top1_wp μ)
