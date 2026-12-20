import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec sumsq n acc = ...`, with the contract that the analysis infers (`diva hints`). -/
def sumsq₀_fn : RecFun where
  name := ⟨0, "sumsq"⟩
  recursive := true
  x := ⟨1, "n"⟩
  rest := [⟨2, "acc"⟩]
  body := (.ite (.binop .eq (.var ⟨1, "n"⟩) (.int 0)) (.var ⟨2, "acc"⟩) (.letin ⟨3, "acc"⟩ (.binop .add (.var ⟨2, "acc"⟩) (.binop .mul (.var ⟨1, "n"⟩) (.var ⟨1, "n"⟩))) (.ite (.binop .lt (.var ⟨3, "acc"⟩) (.int 0)) (.int 0) (.app (.app (.var ⟨0, "sumsq"⟩) (.binop .sub (.var ⟨1, "n"⟩) (.int 1))) (.var ⟨3, "acc"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (n₁ : Int) (acc₂ : Int), arg0 = .int n₁ ∧ arg1 = .int acc₂ ∧ (n₁ ≥ 0) ∧ (n₁ ≤ 10) ∧ (acc₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (n₁ : Int) (acc₂ : Int) (result : Int), arg0 = .int n₁ ∧ arg1 = .int acc₂ ∧ res = .int result ∧ (result ≥ 0)
      | _, _, _, _ => False }

/-- The contract of `sumsq` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def sumsq₀_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₁, .int acc₂] => (n₁ ≥ 0) ∧ (n₁ ≤ 10) ∧ (acc₂ ≥ 0)
    | _ => False
  post := fun
    | [.int n₁, .int acc₂, .int result] => (result ≥ 0)
    | _ => False

/-- `sumsq₀_ispec` says what the contract of `sumsq` says. -/
theorem sumsq₀_link : sumsq₀_ispec.Link sumsq₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [sumsq₀_ispec] at h
    split at h
    · exact ⟨_, _, rfl, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [sumsq₀_ispec] at hp
    split at hp
    · obtain ⟨_, _, r, h0, h1, hv, h⟩ := h
      cases h0
      cases h1
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `sumsq`. If the proof fails, write one by hand. -/
theorem sumsq₀_body : sumsq₀_fn.BodyOk .none [sumsq₀_fn] := by
  intro va0 va1 μ ⟨n₁, acc₂, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [⟨1, "n"⟩, ⟨2, "acc"⟩] [] []
    (fun result : Int => (result ≥ 0))
    [(⟨0, "sumsq"⟩, some 2)] [some sumsq₀_ispec] [] []
    (.forallInt (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.add (.var ⟨2, "acc"⟩) (.mul (.var ⟨1, "n"⟩) (.var ⟨1, "n"⟩))))) (.and (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.imp (.not (.lt (.tmp 0) (.lit 0))) (.app 1 [(.int (.sub (.var ⟨1, "n"⟩) (.lit 1))), (.int (.tmp 0))]))) (.forallInt (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.imp (.not (.lt (.tmp 0) (.lit 0))) (.app 2 [(.int (.sub (.var ⟨1, "n"⟩) (.lit 1))), (.int (.tmp 0)), (.int (.tmp 1))]))) (.forallInt (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.and (.imp (.lt (.tmp 0) (.lit 0)) (.eq (.tmp 2) (.lit 0))) (.imp (.not (.lt (.tmp 0) (.lit 0))) (.eq (.tmp 2) (.tmp 1))))) (.forallInt (.and (.imp (.eq (.var ⟨1, "n"⟩) (.lit 0)) (.eq (.tmp 3) (.var ⟨2, "acc"⟩))) (.imp (.not (.eq (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 3) (.tmp 2)))) (.app 0 [(.int (.tmp 3))]))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨sumsq₀_link, trivial⟩) trivial
    (fun r _ h => .intro n₁ (.intro acc₂ (.intro r (⟨rfl, rfl, rfl, h⟩))))
  kernel_show ((∀ t0 : Int, ((¬ (n₁ = (0 : Int))) → (t0 = (acc₂ + (n₁ * n₁)))) → (((¬ (n₁ = (0 : Int))) → ((¬ (t0 < (0 : Int))) → (((n₁ - (1 : Int)) ≥ 0) ∧ ((n₁ - (1 : Int)) ≤ 10) ∧ (t0 ≥ 0)))) ∧ (∀ t1 : Int, ((¬ (n₁ = (0 : Int))) → ((¬ (t0 < (0 : Int))) → ((t1 ≥ 0)))) → (∀ t2 : Int, ((¬ (n₁ = (0 : Int))) → (((t0 < (0 : Int)) → (t2 = (0 : Int))) ∧ ((¬ (t0 < (0 : Int))) → (t2 = t1)))) → (∀ t3 : Int, (((n₁ = (0 : Int)) → (t3 = acc₂)) ∧ ((¬ (n₁ = (0 : Int))) → (t3 = t2))) → ((t3 ≥ 0))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `sumsq` meets its contract: every call of `sumsq` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sumsq₀_correct : sumsq₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sumsq₀_fn]) (.cons .nil sumsq₀_body) (by simp)

/-- The proof obligation of the top-level expression `((sumsq 10) 0)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sumsq₀_fn] (.app (.app (.var ⟨0, "sumsq"⟩) (.int 10)) (.int 0)) (fun _ _ => True) [(⟨0, "sumsq"⟩, sumsq₀_fn.clos)] μ := by
  apply Vc.vc_top [(⟨0, "sumsq"⟩, some 2)] [some sumsq₀_ispec]
    (.app 1 [(.int (.lit 10)), (.int (.lit 0))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨sumsq₀_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((10 : Int) ≥ 0) ∧ ((10 : Int) ≤ 10) ∧ ((0 : Int) ≥ 0))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `((sumsq 10) 0)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨0, "sumsq"⟩) (.int 10)) (.int 0)) (fun _ _ => True) [(⟨0, "sumsq"⟩, sumsq₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sumsq₀_fn]) (.cons .nil sumsq₀_body) (top1_wp μ)
