import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let square x = ...`, with its contract. -/
def square₁_fn : RecFun where
  name := ⟨1, "square"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .mul (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ (r₂ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `square`. If the proof fails, write one by hand. -/
theorem square₁_body : square₁_fn.BodyOk .none [square₁_fn] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [square₁_fn, wp, BinOp.denote, List.lookup, callEnv]
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- `square` meets its contract: every call of `square` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem square₁_correct : square₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [square₁_fn]) (.cons .nil square₁_body) (by simp)

/-- The contract of `square` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def square₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => True
    | _ => False
  post := fun
    | [.int x₀, .int r₂] => (r₂ ≥ 0)
    | _ => False

/-- `square₁_ispec` says what the contract of `square` says. -/
theorem square₁_link : square₁_ispec.Link square₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [square₁_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [square₁_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(square 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [square₁_fn] (.app (.var ⟨1, "square"⟩) (.int 3)) (fun _ _ => True) [(⟨1, "square"⟩, square₁_fn.clos)] μ := by
  apply Vc.vc_top [(⟨1, "square"⟩, some 1)] [some square₁_ispec]
    (.app 1 [(.int (.lit 3))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨square₁_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (True)
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(square 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨1, "square"⟩) (.int 3)) (fun _ _ => True) [(⟨1, "square"⟩, square₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [square₁_fn]) (.cons .nil square₁_body) (top1_wp μ)
