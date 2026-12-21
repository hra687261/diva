import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `share`. -/
def share₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ (isSInt32 a₀) ∧ ((0 ≤ a₀) ∧ (a₀ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₀ : Int) (result₄ : Int), arg0 = .int a₀ ∧ res = .int result₄ ∧ (isSInt32 result₄) ∧ ((0 ≤ result₄) ∧ (result₄ ≤ 100))
      | _, _, _, _ => False }

/-- `let share a = ...`, with its contract. -/
def share₃_fn : RecFun where
  name := ⟨3, "share"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.int 100) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "a"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := share₃_spec

/-- The result of `share` is an integer. -/
theorem share₃_gives : share₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [share₃_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `share`. If the proof fails, write one by hand. -/
theorem share₃_body : share₃_fn.BodyOk .none [share₃_fn] := by
  intro va μ ⟨a₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "a"⟩] [] [] []
    (fun (result₄_v : Value) (μ' : Store) => ∃ (result₄ : Int), result₄_v = .int result₄ ∧ (isSInt32 result₄) ∧ ((0 ≤ result₄) ∧ (result₄ ≤ 100)))
    [(⟨3, "share"⟩, none)] [.value] [] [] true
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨0, "a"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.and (.not (.eq (.tmp 0) (.lit 0))) (.forallInt (.eq (.tmp 1) (.div (.lit 100) (.tmp 0))) (.and (.and (.le (.lit (-2147483648)) (.tmp 1)) (.le (.tmp 1) (.lit 2147483647))) (.appS 0 [.init] [(.int (.tmp 1))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₄, hres, h⟩ => .intro a₀ (.intro result₄ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (a₀ + (1 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ ((¬ (t0 = (0 : Int))) ∧ (∀ t1 : Int, (t1 = (Int.tdiv (100 : Int) t0)) → ((((-2147483648 : Int) ≤ t1) ∧ (t1 ≤ (2147483647 : Int))) ∧ (∃ (result₄ : Int), (Value.int t1) = .int result₄ ∧ (isSInt32 result₄) ∧ ((0 ≤ result₄) ∧ (result₄ ≤ 100)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `share` meets its contract: every call of `share` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem share₃_correct : share₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [share₃_fn]) (.cons .nil share₃_body) (by simp)

/-- The proof obligation of the top-level expression `(share 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [share₃_fn] (.app (.var ⟨3, "share"⟩) (.int 3)) (fun _ _ => True) [(⟨3, "share"⟩, share₃_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨3, "share"⟩, some 1)] [.int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 3))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 3)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨share₃_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((share₃_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (share₃_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, share₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(share 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨3, "share"⟩) (.int 3)) (fun _ _ => True) [(⟨3, "share"⟩, share₃_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [share₃_fn]) (.cons .nil share₃_body) (top1_wp μ)
