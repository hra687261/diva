import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `fold`. -/
def fold₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₃ : Int), arg0 = .int x₀ ∧ res = .int result₃ ∧ (isSInt32 result₃) ∧ ((¬ (x₀ > 50)) ∨ (result₃ = (x₀ - 50))) ∧ ((¬ (x₀ ≤ 50)) ∨ (result₃ = x₀))
      | _, _, _, _ => False }

/-- `let fold x = ...`, with its contract. -/
def fold₂_fn : RecFun where
  name := ⟨2, "fold"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.ite (.binop .gt (.var ⟨0, "x"⟩) (.int 50)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨0, "x"⟩) (.int 50)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨0, "x"⟩))
  ρ := []
  spec := fold₂_spec

/-- The result of `fold` is an integer. -/
theorem fold₂_gives : fold₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [fold₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `fold`. If the proof fails, write one by hand. -/
theorem fold₂_body : fold₂_fn.BodyOk .none [fold₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun (result₃_v : Value) (μ' : Store) => ∃ (result₃ : Int), result₃_v = .int result₃ ∧ (isSInt32 result₃) ∧ ((¬ (x₀ > 50)) ∨ (result₃ = (x₀ - 50))) ∧ ((¬ (x₀ ≤ 50)) ∨ (result₃ = x₀)))
    [(⟨2, "fold"⟩, none)] [.value] [] [] true
    (.forallInt (.imp (.lt (.lit 50) (.var ⟨0, "x"⟩)) (.eq (.tmp 0) (.sub (.var ⟨0, "x"⟩) (.lit 50)))) (.and (.imp (.lt (.lit 50) (.var ⟨0, "x"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647)))) (.forallInt (.and (.imp (.lt (.lit 50) (.var ⟨0, "x"⟩)) (.eq (.tmp 1) (.tmp 0))) (.imp (.not (.lt (.lit 50) (.var ⟨0, "x"⟩))) (.eq (.tmp 1) (.var ⟨0, "x"⟩)))) (.appS 0 [.init] [(.int (.tmp 1))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₃, hres, h⟩ => .intro x₀ (.intro result₃ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (((50 : Int) < x₀) → (t0 = (x₀ - (50 : Int)))) → ((((50 : Int) < x₀) → (((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int)))) ∧ (∀ t1 : Int, ((((50 : Int) < x₀) → (t1 = t0)) ∧ ((¬ ((50 : Int) < x₀)) → (t1 = x₀))) → (∃ (result₃ : Int), (Value.int t1) = .int result₃ ∧ (isSInt32 result₃) ∧ ((¬ (x₀ > 50)) ∨ (result₃ = (x₀ - 50))) ∧ ((¬ (x₀ ≤ 50)) ∨ (result₃ = x₀)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `fold` meets its contract: every call of `fold` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem fold₂_correct : fold₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [fold₂_fn]) (.cons .nil fold₂_body) (by simp)

/-- The proof obligation of the top-level expression `(fold 70)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [fold₂_fn] (.app (.var ⟨2, "fold"⟩) (.int 70)) (fun _ _ => True) [(⟨2, "fold"⟩, fold₂_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨2, "fold"⟩, some 1)] [.int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 70))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 70)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨fold₂_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((fold₂_spec.pre [(Value.int (70 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (fold₂_spec.post [(Value.int (70 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, fold₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(fold 70)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨2, "fold"⟩) (.int 70)) (fun _ _ => True) [(⟨2, "fold"⟩, fold₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [fold₂_fn]) (.cons .nil fold₂_body) (top1_wp μ)
