import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `max`. -/
def max₂_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₀ : Int) (b₁ : Int), arg0 = .int a₀ ∧ arg1 = .int b₁ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₀ : Int) (b₁ : Int) (r₃ : Int), arg0 = .int a₀ ∧ arg1 = .int b₁ ∧ res = .int r₃ ∧ ((r₃ ≥ a₀) ∧ (r₃ ≥ b₁))
      | _, _, _, _ => False }

/-- `let max a b = ...`, with its contract. -/
def max₂_fn : RecFun where
  name := ⟨2, "max"⟩
  recursive := false
  x := ⟨0, "a"⟩
  rest := [⟨1, "b"⟩]
  body := (.ite (.binop .lt (.var ⟨0, "a"⟩) (.var ⟨1, "b"⟩)) (.var ⟨1, "b"⟩) (.var ⟨0, "a"⟩))
  ρ := []
  spec := max₂_spec

/-- The result of `max` is an integer. -/
theorem max₂_gives : max₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [max₂_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₂_body : max₂_fn.BodyOk .none [max₂_fn] := by
  intro va0 va1 μ ⟨a₀, b₁, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body_st [⟨0, "a"⟩, ⟨1, "b"⟩] [] [] []
    (fun (r₃_v : Value) (μ' : Store) => ∃ (r₃ : Int), r₃_v = .int r₃ ∧ ((r₃ ≥ a₀) ∧ (r₃ ≥ b₁)))
    [(⟨2, "max"⟩, none)] [.value] [] [] true
    (.forallInt (.and (.imp (.lt (.var ⟨0, "a"⟩) (.var ⟨1, "b"⟩)) (.eq (.tmp 0) (.var ⟨1, "b"⟩))) (.imp (.not (.lt (.var ⟨0, "a"⟩) (.var ⟨1, "b"⟩))) (.eq (.tmp 0) (.var ⟨0, "a"⟩)))) (.appS 0 [.init] [(.int (.tmp 0))]))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₃, hres, h⟩ => .intro a₀ (.intro b₁ (.intro r₃ (⟨rfl, rfl, hres, h⟩))))
  kernel_show ((∀ t0 : Int, (((a₀ < b₁) → (t0 = b₁)) ∧ ((¬ (a₀ < b₁)) → (t0 = a₀))) → (∃ (r₃ : Int), (Value.int t0) = .int r₃ ∧ ((r₃ ≥ a₀) ∧ (r₃ ≥ b₁)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₂_correct : max₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₂_fn]) (.cons .nil max₂_body) (by simp)

/-- The proof obligation of the top-level expression `((max 1) 2)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [max₂_fn] (.app (.app (.var ⟨2, "max"⟩) (.int 1)) (.int 2)) (fun _ _ => True) [(⟨2, "max"⟩, max₂_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨2, "max"⟩, some 2)] [.int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 1)), (.int (.lit 2))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 1)), (.int (.lit 2)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨max₂_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((max₂_spec.pre [(Value.int (1 : Int)), (Value.int (2 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (max₂_spec.post [(Value.int (1 : Int)), (Value.int (2 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, max₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `((max 1) 2)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨2, "max"⟩) (.int 1)) (.int 2)) (fun _ _ => True) [(⟨2, "max"⟩, max₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [max₂_fn]) (.cons .nil max₂_body) (top1_wp μ)
