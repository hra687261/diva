import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `inv`. -/
def inv₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (x₀ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ True
      | _, _, _, _ => False }

/-- `let inv x = ...`, with its contract. -/
def inv₁_fn : RecFun where
  name := ⟨1, "inv"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .div (.int 100) (.var ⟨0, "x"⟩))
  ρ := []
  spec := inv₁_spec

/-- The result of `inv` is an integer. -/
theorem inv₁_gives : inv₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [inv₁_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₁_body : inv₁_fn.BodyOk .none [inv₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun (r₂_v : Value) (μ' : Store) => ∃ (r₂ : Int), r₂_v = .int r₂ ∧ True)
    [(⟨1, "inv"⟩, none)] [.value] [] [] true
    (.and (.not (.eq (.var ⟨0, "x"⟩) (.lit 0))) (.appS 0 [.init] [(.int (.div (.lit 100) (.var ⟨0, "x"⟩)))]))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₂, hres, h⟩ => .intro x₀ (.intro r₂ (⟨rfl, hres, h⟩)))
  kernel_show (((¬ (x₀ = (0 : Int))) ∧ (∃ (r₂ : Int), (Value.int (Int.tdiv (100 : Int) x₀)) = .int r₂ ∧ True)))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₁_correct : inv₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₁_fn]) (.cons .nil inv₁_body) (by simp)

/-- The proof obligation of the top-level expression `(inv 0)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [inv₁_fn] (.app (.var ⟨1, "inv"⟩) (.int 0)) (fun _ _ => True) [(⟨1, "inv"⟩, inv₁_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨1, "inv"⟩, some 1)] [.int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 0))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 0)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨inv₁_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((inv₁_spec.pre [(Value.int (0 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (inv₁_spec.post [(Value.int (0 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, inv₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(inv 0)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨1, "inv"⟩) (.int 0)) (fun _ _ => True) [(⟨1, "inv"⟩, inv₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [inv₁_fn]) (.cons .nil inv₁_body) (top1_wp μ)
