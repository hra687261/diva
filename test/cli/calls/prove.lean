import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let double x = ...`, with its contract. -/
def double₁_fn : RecFun where
  name := ⟨1, "double"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (x₀ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ (r₂ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₁_body : double₁_fn.BodyOk .none [double₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun r₂ : Int => (r₂ ≥ 0))
    [(⟨1, "double"⟩, none)] [none] [] []
    (.app 0 [(.int (.add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)))])
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((((x₀ + x₀) ≥ 0)))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₁_correct : double₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₁_fn]) (.cons .nil double₁_body) (by simp)

/-- `let quad x = ...`, with its contract. -/
def quad₄_fn : RecFun where
  name := ⟨4, "quad"⟩
  recursive := false
  x := ⟨3, "x"⟩
  body := (.app (.var ⟨1, "double"⟩) (.app (.var ⟨1, "double"⟩) (.var ⟨3, "x"⟩)))
  ρ := [(⟨1, "double"⟩, double₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₃ : Int), arg0 = .int x₃ ∧ (x₃ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₃ : Int) (r₅ : Int), arg0 = .int x₃ ∧ res = .int r₅ ∧ (r₅ ≥ 0)
      | _, _, _, _ => False }

/-- The contract of `double` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def double₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => (x₀ ≥ 0)
    | _ => False
  post := fun
    | [.int x₀, .int r₂] => (r₂ ≥ 0)
    | _ => False

/-- `double₁_ispec` says what the contract of `double` says. -/
theorem double₁_link : double₁_ispec.Link double₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [double₁_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [double₁_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₄_body : quad₄_fn.BodyOk .none [quad₄_fn, double₁_fn] := by
  intro va μ ⟨x₃, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨3, "x"⟩] [] []
    (fun r₅ : Int => (r₅ ≥ 0))
    [(⟨4, "quad"⟩, none), (⟨1, "double"⟩, some 1)] [none, some double₁_ispec] [] []
    (.and (.app 3 [(.int (.var ⟨3, "x"⟩))]) (.forallInt (.app 4 [(.int (.var ⟨3, "x"⟩)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.tmp 0))]) (.forallInt (.app 4 [(.int (.tmp 0)), (.int (.tmp 1))]) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, double₁_link, trivial⟩) trivial
    (fun r _ h => .intro x₃ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((((x₃ ≥ 0)) ∧ (∀ t0 : Int, ((t0 ≥ 0)) → (((t0 ≥ 0)) ∧ (∀ t1 : Int, ((t1 ≥ 0)) → ((t1 ≥ 0)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₄_correct : quad₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₄_fn, double₁_fn]) (.cons (.cons .nil double₁_body) quad₄_body) (by simp)

/-- The contract of `quad` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def quad₄_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₃] => (x₃ ≥ 0)
    | _ => False
  post := fun
    | [.int x₃, .int r₅] => (r₅ ≥ 0)
    | _ => False

/-- `quad₄_ispec` says what the contract of `quad` says. -/
theorem quad₄_link : quad₄_ispec.Link quad₄_fn.spec := by
  constructor
  · intro vs _ h
    simp only [quad₄_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [quad₄_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(quad 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [quad₄_fn, double₁_fn] (.app (.var ⟨4, "quad"⟩) (.int 3)) (fun _ _ => True) [(⟨4, "quad"⟩, quad₄_fn.clos), (⟨1, "double"⟩, double₁_fn.clos)] μ := by
  apply Vc.vc_top [(⟨4, "quad"⟩, some 1), (⟨1, "double"⟩, none)] [some quad₄_ispec, none]
    (.app 1 [(.int (.lit 3))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨quad₄_link, trivial, trivial⟩) (fun _ _ => trivial)
  kernel_show (((3 : Int) ≥ 0))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(quad 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨4, "quad"⟩) (.int 3)) (fun _ _ => True) [(⟨4, "quad"⟩, quad₄_fn.clos), (⟨1, "double"⟩, double₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [quad₄_fn, double₁_fn]) (.cons (.cons .nil double₁_body) quad₄_body) (top1_wp μ)
