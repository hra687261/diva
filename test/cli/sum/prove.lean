import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec sum n = ...`, with its contract. -/
def sum₀_fn : RecFun where
  name := ⟨0, "sum"⟩
  recursive := true
  x := ⟨1, "n"⟩
  body := (.ite (.binop .le (.var ⟨1, "n"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨1, "n"⟩) (.app (.var ⟨0, "sum"⟩) (.binop .sub (.var ⟨1, "n"⟩) (.int 1)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁ : Int), arg0 = .int n₁ ∧ (n₁ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁ : Int) (r₂ : Int), arg0 = .int n₁ ∧ res = .int r₂ ∧ ((r₂ ≥ 0) ∧ (r₂ ≥ n₁))
      | _, _, _, _ => False }

/-- The contract of `sum` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def sum₀_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₁] => (n₁ ≥ 0)
    | _ => False
  post := fun
    | [.int n₁, .int r₂] => ((r₂ ≥ 0) ∧ (r₂ ≥ n₁))
    | _ => False

/-- `sum₀_ispec` says what the contract of `sum` says. -/
theorem sum₀_link : sum₀_ispec.Link sum₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [sum₀_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [sum₀_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₀_body : sum₀_fn.BodyOk .none [sum₀_fn] := by
  intro va μ ⟨n₁, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨1, "n"⟩] [] []
    (fun r₂ : Int => ((r₂ ≥ 0) ∧ (r₂ ≥ n₁)))
    [(⟨0, "sum"⟩, some 1)] [some sum₀_ispec] [] []
    (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.app 1 [(.int (.sub (.var ⟨1, "n"⟩) (.lit 1)))])) (.forallInt (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.app 2 [(.int (.sub (.var ⟨1, "n"⟩) (.lit 1))), (.int (.tmp 0))])) (.forallInt (.and (.imp (.le (.var ⟨1, "n"⟩) (.lit 0)) (.eq (.tmp 1) (.lit 0))) (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 1) (.add (.var ⟨1, "n"⟩) (.tmp 0))))) (.app 0 [(.int (.tmp 1))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨sum₀_link, trivial⟩) trivial
    (fun r _ h => .intro n₁ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((((¬ (n₁ ≤ (0 : Int))) → (((n₁ - (1 : Int)) ≥ 0))) ∧ (∀ t0 : Int, ((¬ (n₁ ≤ (0 : Int))) → (((t0 ≥ 0) ∧ (t0 ≥ (n₁ - (1 : Int)))))) → (∀ t1 : Int, (((n₁ ≤ (0 : Int)) → (t1 = (0 : Int))) ∧ ((¬ (n₁ ≤ (0 : Int))) → (t1 = (n₁ + t0)))) → (((t1 ≥ 0) ∧ (t1 ≥ n₁)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₀_correct : sum₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₀_fn]) (.cons .nil sum₀_body) (by simp)

/-- The proof obligation of the top-level expression `(sum 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum₀_fn] (.app (.var ⟨0, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨0, "sum"⟩, sum₀_fn.clos)] μ := by
  apply Vc.vc_top [(⟨0, "sum"⟩, some 1)] [some sum₀_ispec]
    (.app 1 [(.int (.lit 10))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨sum₀_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((10 : Int) ≥ 0))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(sum 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨0, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨0, "sum"⟩, sum₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₀_fn]) (.cons .nil sum₀_body) (top1_wp μ)
