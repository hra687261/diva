import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₃_fn : RecFun where
  name := ⟨3, "clamp"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.var ⟨1, "lo"⟩) (.ite (.binop .gt (.var ⟨0, "x"⟩) (.var ⟨2, "hi"⟩)) (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂) ∧ (lo₁ ≤ hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int) (result₄ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ res = .int result₄ ∧ (isSInt32 result₄) ∧ ((lo₁ ≤ result₄) ∧ (result₄ ≤ hi₂))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₃_body : clamp₃_fn.BodyOk .none [clamp₃_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body [⟨0, "x"⟩, ⟨1, "lo"⟩, ⟨2, "hi"⟩] [] []
    (fun result₄ : Int => (isSInt32 result₄) ∧ ((lo₁ ≤ result₄) ∧ (result₄ ≤ hi₂)))
    [(⟨3, "clamp"⟩, none)] [none] [] []
    (.forallInt (.imp (.not (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩))) (.and (.imp (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩)) (.eq (.tmp 0) (.var ⟨2, "hi"⟩))) (.imp (.not (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩))) (.eq (.tmp 0) (.var ⟨0, "x"⟩))))) (.forallInt (.and (.imp (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.eq (.tmp 1) (.var ⟨1, "lo"⟩))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩))) (.eq (.tmp 1) (.tmp 0)))) (.app 0 [(.int (.tmp 1))])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro lo₁ (.intro hi₂ (.intro r (⟨rfl, rfl, rfl, rfl, h⟩)))))
  kernel_show ((∀ t0 : Int, ((¬ (x₀ < lo₁)) → (((hi₂ < x₀) → (t0 = hi₂)) ∧ ((¬ (hi₂ < x₀)) → (t0 = x₀)))) → (∀ t1 : Int, (((x₀ < lo₁) → (t1 = lo₁)) ∧ ((¬ (x₀ < lo₁)) → (t1 = t0))) → ((isSInt32 t1) ∧ ((lo₁ ≤ t1) ∧ (t1 ≤ hi₂))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₃_correct : clamp₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₃_fn]) (.cons .nil clamp₃_body) (by simp)

/-- The contract of `clamp` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def clamp₃_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀, .int lo₁, .int hi₂] => (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂) ∧ (lo₁ ≤ hi₂)
    | _ => False
  post := fun
    | [.int x₀, .int lo₁, .int hi₂, .int result₄] => (isSInt32 result₄) ∧ ((lo₁ ≤ result₄) ∧ (result₄ ≤ hi₂))
    | _ => False

/-- `clamp₃_ispec` says what the contract of `clamp` says. -/
theorem clamp₃_link : clamp₃_ispec.Link clamp₃_fn.spec := by
  constructor
  · intro vs _ h
    simp only [clamp₃_ispec] at h
    split at h
    · exact ⟨_, _, _, rfl, rfl, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [clamp₃_ispec] at hp
    split at hp
    · obtain ⟨_, _, _, r, h0, h1, h2, hv, h⟩ := h
      cases h0
      cases h1
      cases h2
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(((clamp 5) 0) 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [clamp₃_fn] (.app (.app (.app (.var ⟨3, "clamp"⟩) (.int 5)) (.int 0)) (.int 10)) (fun _ _ => True) [(⟨3, "clamp"⟩, clamp₃_fn.clos)] μ := by
  apply Vc.vc_top [(⟨3, "clamp"⟩, some 3)] [some clamp₃_ispec]
    (.app 1 [(.int (.lit 5)), (.int (.lit 0)), (.int (.lit 10))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨clamp₃_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((isSInt32 (5 : Int)) ∧ (isSInt32 (0 : Int)) ∧ (isSInt32 (10 : Int)) ∧ ((0 : Int) ≤ (10 : Int)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(((clamp 5) 0) 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.app (.var ⟨3, "clamp"⟩) (.int 5)) (.int 0)) (.int 10)) (fun _ _ => True) [(⟨3, "clamp"⟩, clamp₃_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [clamp₃_fn]) (.cons .nil clamp₃_body) (top1_wp μ)
