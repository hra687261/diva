import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let half x = ...`, without a contract: it gets the empty contract. Its proof
    says that `half` doesn't fail on integers. -/
def half₁_fn : RecFun where
  name := ⟨1, "half"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .div (.var ⟨0, "x"⟩) (.int 2))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result : Int), arg0 = .int x₀ ∧ res = .int result ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `half`. If the proof fails, write one by hand. -/
theorem half₁_body : half₁_fn.BodyOk .none [half₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun result : Int => True)
    [(⟨1, "half"⟩, none)] [none] [] []
    (.app 0 [(.int (.div (.var ⟨0, "x"⟩) (.lit 2)))])
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((True))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `half` meets its contract: every call of `half` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem half₁_correct : half₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [half₁_fn]) (.cons .nil half₁_body) (by simp)

/-- `let inv x = ...`, without a contract: it gets the empty contract. Its proof
    says that `inv` doesn't fail on integers. -/
def inv₃_fn : RecFun where
  name := ⟨3, "inv"⟩
  recursive := false
  x := ⟨2, "x"⟩
  body := (.binop .div (.int 100) (.var ⟨2, "x"⟩))
  ρ := [(⟨1, "half"⟩, half₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₂ : Int), arg0 = .int x₂ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₂ : Int) (result : Int), arg0 = .int x₂ ∧ res = .int result ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₃_body : inv₃_fn.BodyOk .none [inv₃_fn, half₁_fn] := by
  intro va μ ⟨x₂, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨2, "x"⟩] [] []
    (fun result : Int => True)
    [(⟨3, "inv"⟩, none), (⟨1, "half"⟩, none)] [none, none] [] []
    (.and (.not (.eq (.var ⟨2, "x"⟩) (.lit 0))) (.app 0 [(.int (.div (.lit 100) (.var ⟨2, "x"⟩)))]))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₂ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((¬ (x₂ = (0 : Int))) ∧ (True)))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₃_correct : inv₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₃_fn, half₁_fn]) (.cons (.cons .nil half₁_body) inv₃_body) (by simp)

/-- `unused`, which has no contract. -/
def unused₅_val : Value := .clos [] ⟨4, "x"⟩ (.binop .div (.int 1) (.int 0)) [(⟨3, "inv"⟩, inv₃_fn.clos), (⟨1, "half"⟩, half₁_fn.clos)]

/-- `let f x = ...`, with its contract. -/
def f₇_fn : RecFun where
  name := ⟨7, "f"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.binop .add (.app (.var ⟨1, "half"⟩) (.var ⟨6, "x"⟩)) (.app (.var ⟨3, "inv"⟩) (.var ⟨6, "x"⟩)))
  ρ := [(⟨5, "unused"⟩, unused₅_val), (⟨3, "inv"⟩, inv₃_fn.clos), (⟨1, "half"⟩, half₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (r₈ : Int), arg0 = .int x₆ ∧ res = .int r₈ ∧ True
      | _, _, _, _ => False }

/-- The contract of `inv` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def inv₃_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₂] => True
    | _ => False
  post := fun
    | [.int x₂, .int result] => True
    | _ => False

/-- `inv₃_ispec` says what the contract of `inv` says. -/
theorem inv₃_link : inv₃_ispec.Link inv₃_fn.spec := by
  constructor
  · intro vs _ h
    simp only [inv₃_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [inv₃_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `half` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def half₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => True
    | _ => False
  post := fun
    | [.int x₀, .int result] => True
    | _ => False

/-- `half₁_ispec` says what the contract of `half` says. -/
theorem half₁_link : half₁_ispec.Link half₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [half₁_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [half₁_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₇_body : f₇_fn.BodyOk .none [f₇_fn, inv₃_fn, half₁_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨6, "x"⟩] [] []
    (fun r₈ : Int => True)
    [(⟨7, "f"⟩, none), (⟨3, "inv"⟩, some 1), (⟨1, "half"⟩, some 1)] [none, some inv₃_ispec, some half₁_ispec] [] []
    (.and (.app 5 [(.int (.var ⟨6, "x"⟩))]) (.forallInt (.app 6 [(.int (.var ⟨6, "x"⟩)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.var ⟨6, "x"⟩))]) (.forallInt (.app 4 [(.int (.var ⟨6, "x"⟩)), (.int (.tmp 1))]) (.app 0 [(.int (.add (.tmp 0) (.tmp 1)))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, inv₃_link, half₁_link, trivial⟩) trivial
    (fun r _ h => .intro x₆ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((True) ∧ (∀ t0 : Int, (True) → ((True) ∧ (∀ t1 : Int, (True) → (True))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₇_correct : f₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₇_fn, inv₃_fn, half₁_fn]) (.cons (.cons (.cons .nil half₁_body) inv₃_body) f₇_body) (by simp)

/-- The contract of `f` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def f₇_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₆] => True
    | _ => False
  post := fun
    | [.int x₆, .int r₈] => True
    | _ => False

/-- `f₇_ispec` says what the contract of `f` says. -/
theorem f₇_link : f₇_ispec.Link f₇_fn.spec := by
  constructor
  · intro vs _ h
    simp only [f₇_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [f₇_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(f 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [f₇_fn, inv₃_fn, half₁_fn] (.app (.var ⟨7, "f"⟩) (.int 3)) (fun _ _ => True) [(⟨7, "f"⟩, f₇_fn.clos), (⟨5, "unused"⟩, unused₅_val), (⟨3, "inv"⟩, inv₃_fn.clos), (⟨1, "half"⟩, half₁_fn.clos)] μ := by
  apply Vc.vc_top [(⟨7, "f"⟩, some 1), (⟨3, "inv"⟩, none), (⟨1, "half"⟩, none)] [some f₇_ispec, none, none]
    (.app 1 [(.int (.lit 3))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨f₇_link, trivial, trivial, trivial⟩) (fun _ _ => trivial)
  kernel_show (True)
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(f 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨7, "f"⟩) (.int 3)) (fun _ _ => True) [(⟨7, "f"⟩, f₇_fn.clos), (⟨5, "unused"⟩, unused₅_val), (⟨3, "inv"⟩, inv₃_fn.clos), (⟨1, "half"⟩, half₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [f₇_fn, inv₃_fn, half₁_fn]) (.cons (.cons (.cons .nil half₁_body) inv₃_body) f₇_body) (top1_wp μ)
