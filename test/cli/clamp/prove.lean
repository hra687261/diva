import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clamp x = ...`, with its contract. -/
def clamp₁_fn : RecFun where
  name := ⟨1, "clamp"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.int 0) (.ite (.binop .gt (.var ⟨0, "x"⟩) (.int 100)) (.int 100) (.var ⟨0, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ ((r₂ ≥ 0) ∧ (r₂ ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₁_body : clamp₁_fn.BodyOk .none [clamp₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun r₂ : Int => ((r₂ ≥ 0) ∧ (r₂ ≤ 100)))
    [(⟨1, "clamp"⟩, none)] [none] [] []
    (.forallInt (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.and (.imp (.lt (.lit 100) (.var ⟨0, "x"⟩)) (.eq (.tmp 0) (.lit 100))) (.imp (.not (.lt (.lit 100) (.var ⟨0, "x"⟩))) (.eq (.tmp 0) (.var ⟨0, "x"⟩))))) (.forallInt (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.eq (.tmp 1) (.lit 0))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.eq (.tmp 1) (.tmp 0)))) (.app 0 [(.int (.tmp 1))])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (x₀ < (0 : Int))) → ((((100 : Int) < x₀) → (t0 = (100 : Int))) ∧ ((¬ ((100 : Int) < x₀)) → (t0 = x₀)))) → (∀ t1 : Int, (((x₀ < (0 : Int)) → (t1 = (0 : Int))) ∧ ((¬ (x₀ < (0 : Int))) → (t1 = t0))) → (((t1 ≥ 0) ∧ (t1 ≤ 100))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁_correct : clamp₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁_fn]) (.cons .nil clamp₁_body) (by simp)

/-- The contract of `clamp` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def clamp₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => True
    | _ => False
  post := fun
    | [.int x₀, .int r₂] => ((r₂ ≥ 0) ∧ (r₂ ≤ 100))
    | _ => False

/-- `clamp₁_ispec` says what the contract of `clamp` says. -/
theorem clamp₁_link : clamp₁_ispec.Link clamp₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [clamp₁_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [clamp₁_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(clamp 150)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [clamp₁_fn] (.app (.var ⟨1, "clamp"⟩) (.int 150)) (fun _ _ => True) [(⟨1, "clamp"⟩, clamp₁_fn.clos)] μ := by
  apply Vc.vc_top [(⟨1, "clamp"⟩, some 1)] [some clamp₁_ispec]
    (.app 1 [(.int (.lit 150))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨clamp₁_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (True)
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(clamp 150)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨1, "clamp"⟩) (.int 150)) (fun _ _ => True) [(⟨1, "clamp"⟩, clamp₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [clamp₁_fn]) (.cons .nil clamp₁_body) (top1_wp μ)
