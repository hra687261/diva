import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let digit x = ...`, with its contract. -/
def digit₁_fn : RecFun where
  name := ⟨1, "digit"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .mod (.var ⟨0, "x"⟩) (.int 10))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isUInt32 x₀)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) («%result₂» : Int), arg0 = .int x₀ ∧ res = .int «%result₂» ∧ (isUInt32 «%result₂») ∧ («%result₂» < 10)
      | _, _, _, _ => False }

/-- The proof obligation of `digit`. If the proof fails, write one by hand. -/
theorem digit₁_body : digit₁_fn.BodyOk .none [digit₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun «%result₂» : Int => (isUInt32 «%result₂») ∧ («%result₂» < 10))
    [(⟨1, "digit"⟩, none)] [none] [] []
    (.app 0 [(.int (.mod (.var ⟨0, "x"⟩) (.lit 10)))])
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((isUInt32 (Int.tmod x₀ (10 : Int))) ∧ ((Int.tmod x₀ (10 : Int)) < 10)))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `digit` meets its contract: every call of `digit` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem digit₁_correct : digit₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [digit₁_fn]) (.cons .nil digit₁_body) (by simp)

/-- `let dec x = ...`, with its contract. -/
def dec₅_fn : RecFun where
  name := ⟨5, "dec"⟩
  recursive := false
  x := ⟨3, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨3, "x"⟩) (.int 1)) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4294967295)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨1, "digit"⟩, digit₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₃ : Int), arg0 = .int x₃ ∧ (isUInt32 x₃) ∧ (x₃ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₃ : Int) («%result₆» : Int), arg0 = .int x₃ ∧ res = .int «%result₆» ∧ (isUInt32 «%result₆») ∧ («%result₆» = (x₃ - 1))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₅_body : dec₅_fn.BodyOk .none [dec₅_fn, digit₁_fn] := by
  intro va μ ⟨x₃, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨3, "x"⟩] [] []
    (fun «%result₆» : Int => (isUInt32 «%result₆») ∧ («%result₆» = (x₃ - 1)))
    [(⟨5, "dec"⟩, none), (⟨1, "digit"⟩, none)] [none, none] [] []
    (.forallInt (.eq (.tmp 0) (.sub (.var ⟨3, "x"⟩) (.lit 1))) (.and (.and (.le (.lit 0) (.tmp 0)) (.le (.tmp 0) (.lit 4294967295))) (.app 0 [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₃ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₃ - (1 : Int))) → ((((0 : Int) ≤ t0) ∧ (t0 ≤ (4294967295 : Int))) ∧ ((isUInt32 t0) ∧ (t0 = (x₃ - 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₅_correct : dec₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₅_fn, digit₁_fn]) (.cons (.cons .nil digit₁_body) dec₅_body) (by simp)

/-- The contract of `dec` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def dec₅_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₃] => (isUInt32 x₃) ∧ (x₃ > 0)
    | _ => False
  post := fun
    | [.int x₃, .int «%result₆»] => (isUInt32 «%result₆») ∧ («%result₆» = (x₃ - 1))
    | _ => False

/-- `dec₅_ispec` says what the contract of `dec` says. -/
theorem dec₅_link : dec₅_ispec.Link dec₅_fn.spec := by
  constructor
  · intro vs _ h
    simp only [dec₅_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [dec₅_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `digit` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def digit₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => (isUInt32 x₀)
    | _ => False
  post := fun
    | [.int x₀, .int «%result₂»] => (isUInt32 «%result₂») ∧ («%result₂» < 10)
    | _ => False

/-- `digit₁_ispec` says what the contract of `digit` says. -/
theorem digit₁_link : digit₁_ispec.Link digit₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [digit₁_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [digit₁_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(if ((digit (dec 0)) = 9) then 9 else ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dec₅_fn, digit₁_fn] (.ite (.binop .eq (.app (.var ⟨1, "digit"⟩) (.app (.var ⟨5, "dec"⟩) (.int 0))) (.int 9)) (.int 9) .unit) (fun _ _ => True) [(⟨5, "dec"⟩, dec₅_fn.clos), (⟨1, "digit"⟩, digit₁_fn.clos)] μ := by
  apply Vc.vc_top [(⟨5, "dec"⟩, some 1), (⟨1, "digit"⟩, some 1)] [some dec₅_ispec, some digit₁_ispec]
    (.and (.app 1 [(.int (.lit 0))]) (.forallInt (.app 2 [(.int (.lit 0)), (.int (.tmp 0))]) (.app 3 [(.int (.tmp 0))])))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨dec₅_link, digit₁_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isUInt32 (0 : Int)) ∧ ((0 : Int) > 0)) ∧ (∀ t0 : Int, ((isUInt32 t0) ∧ (t0 = ((0 : Int) - 1))) → ((isUInt32 t0))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(if ((digit (dec 0)) = 9) then 9 else ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.ite (.binop .eq (.app (.var ⟨1, "digit"⟩) (.app (.var ⟨5, "dec"⟩) (.int 0))) (.int 9)) (.int 9) .unit) (fun _ _ => True) [(⟨5, "dec"⟩, dec₅_fn.clos), (⟨1, "digit"⟩, digit₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dec₅_fn, digit₁_fn]) (.cons (.cons .nil digit₁_body) dec₅_body) (top1_wp μ)
