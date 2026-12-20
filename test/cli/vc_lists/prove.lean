import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let three x = ...`, with its contract. -/
def three₁_fn : RecFun where
  name := ⟨1, "three"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.listLen (.cons (.var ⟨0, "x"⟩) (.cons (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.cons (.int 0) .nil))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ (r₂ = 3)
      | _, _, _, _ => False }

/-- The proof obligation of `three`. If the proof fails, write one by hand. -/
theorem three₁_body : three₁_fn.BodyOk .none [three₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun r₂ : Int => (r₂ = 3))
    [(⟨1, "three"⟩, none)] [none] [] []
    (.app 0 [(.int (.len (.cons (.int (.var ⟨0, "x"⟩)) (.cons (.int (.add (.var ⟨0, "x"⟩) (.lit 1))) (.cons (.int (.lit 0)) .nil)))))])
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((((Value.length (Value.cons (Value.int x₀) (Value.cons (Value.int (x₀ + (1 : Int))) (Value.cons (Value.int (0 : Int)) Value.nil)))) = 3)))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `three` meets its contract: every call of `three` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem three₁_correct : three₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [three₁_fn]) (.cons .nil three₁_body) (by simp)

/-- `let more x = ...`, with its contract. -/
def more₅_fn : RecFun where
  name := ⟨5, "more"⟩
  recursive := false
  x := ⟨3, "x"⟩
  body := (.letin ⟨4, "l"⟩ (.cons (.var ⟨3, "x"⟩) (.cons (.var ⟨3, "x"⟩) .nil)) (.binop .add (.listLen (.cons (.int 0) (.var ⟨4, "l"⟩))) (.var ⟨3, "x"⟩)))
  ρ := [(⟨1, "three"⟩, three₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₃ : Int), arg0 = .int x₃ ∧ (0 ≤ x₃)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₃ : Int) (r₆ : Int), arg0 = .int x₃ ∧ res = .int r₆ ∧ (r₆ = (x₃ + 3))
      | _, _, _, _ => False }

/-- The proof obligation of `more`. If the proof fails, write one by hand. -/
theorem more₅_body : more₅_fn.BodyOk .none [more₅_fn, three₁_fn] := by
  intro va μ ⟨x₃, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨3, "x"⟩] [] []
    (fun r₆ : Int => (r₆ = (x₃ + 3)))
    [(⟨5, "more"⟩, none), (⟨1, "three"⟩, none)] [none, none] [] []
    (.app 0 [(.int (.add (.len (.cons (.int (.lit 0)) (.cons (.int (.var ⟨3, "x"⟩)) (.cons (.int (.var ⟨3, "x"⟩)) .nil)))) (.var ⟨3, "x"⟩)))])
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₃ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((((Value.length (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int x₃) (Value.cons (Value.int x₃) Value.nil)))) + x₃) = (x₃ + 3))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `more` meets its contract: every call of `more` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem more₅_correct : more₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [more₅_fn, three₁_fn]) (.cons (.cons .nil three₁_body) more₅_body) (by simp)

/-- The contract of `more` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def more₅_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₃] => (0 ≤ x₃)
    | _ => False
  post := fun
    | [.int x₃, .int r₆] => (r₆ = (x₃ + 3))
    | _ => False

/-- `more₅_ispec` says what the contract of `more` says. -/
theorem more₅_link : more₅_ispec.Link more₅_fn.spec := by
  constructor
  · intro vs _ h
    simp only [more₅_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [more₅_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `three` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def three₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => True
    | _ => False
  post := fun
    | [.int x₀, .int r₂] => (r₂ = 3)
    | _ => False

/-- `three₁_ispec` says what the contract of `three` says. -/
theorem three₁_link : three₁_ispec.Link three₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [three₁_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [three₁_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `((three 5) + (more 2))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [more₅_fn, three₁_fn] (.binop .add (.app (.var ⟨1, "three"⟩) (.int 5)) (.app (.var ⟨5, "more"⟩) (.int 2))) (fun _ _ => True) [(⟨5, "more"⟩, more₅_fn.clos), (⟨1, "three"⟩, three₁_fn.clos)] μ := by
  apply Vc.vc_top [(⟨5, "more"⟩, some 1), (⟨1, "three"⟩, some 1)] [some more₅_ispec, some three₁_ispec]
    (.and (.app 3 [(.int (.lit 5))]) (.forallInt (.app 4 [(.int (.lit 5)), (.int (.tmp 0))]) (.app 1 [(.int (.lit 2))])))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨more₅_link, three₁_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((True) ∧ (∀ t0 : Int, ((t0 = 3)) → ((0 ≤ (2 : Int)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `((three 5) + (more 2))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.binop .add (.app (.var ⟨1, "three"⟩) (.int 5)) (.app (.var ⟨5, "more"⟩) (.int 2))) (fun _ _ => True) [(⟨5, "more"⟩, more₅_fn.clos), (⟨1, "three"⟩, three₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [more₅_fn, three₁_fn]) (.cons (.cons .nil three₁_body) more₅_body) (top1_wp μ)
