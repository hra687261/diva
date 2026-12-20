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
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₂ : Int), arg0 = .int x₀ ∧ res = .int result₂ ∧ (isUInt32 result₂) ∧ (result₂ < 10)
      | _, _, _, _ => False }

/-- The proof obligation of `digit`. If the proof fails, write one by hand. -/
theorem digit₁_body : digit₁_fn.BodyOk .none [digit₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun result₂ : Int => (isUInt32 result₂) ∧ (result₂ < 10))
    [(⟨1, "digit"⟩, none)] [none] []
    (.and (.not (.eq (.lit 10) (.lit 0))) (.app 0 [(.int (.mod (.var ⟨0, "x"⟩) (.lit 10)))]))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((¬ ((10 : Int) = (0 : Int))) ∧ ((isUInt32 (Int.tmod x₀ (10 : Int))) ∧ ((Int.tmod x₀ (10 : Int)) < 10))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `digit` meets its contract: every call of `digit` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem digit₁_correct : digit₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [digit₁_fn]) (.cons .nil digit₁_body) (by simp)

/-- `let dec x = ...`, with its contract. -/
def dec₄_fn : RecFun where
  name := ⟨4, "dec"⟩
  recursive := false
  x := ⟨3, "x"⟩
  body := (.binop .mod (.binop .add (.binop .sub (.var ⟨3, "x"⟩) (.int 1)) (.int 4294967296)) (.int 4294967296))
  ρ := [(⟨1, "digit"⟩, digit₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₃ : Int), arg0 = .int x₃ ∧ (isUInt32 x₃)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₃ : Int) (result₅ : Int), arg0 = .int x₃ ∧ res = .int result₅ ∧ (isUInt32 result₅) ∧ ((¬ (x₃ > 0)) ∨ (result₅ = (x₃ - 1)))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₄_body : dec₄_fn.BodyOk .none [dec₄_fn, digit₁_fn] := by
  intro va μ ⟨x₃, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨3, "x"⟩] [] []
    (fun result₅ : Int => (isUInt32 result₅) ∧ ((¬ (x₃ > 0)) ∨ (result₅ = (x₃ - 1))))
    [(⟨4, "dec"⟩, none), (⟨1, "digit"⟩, none)] [none, none] []
    (.and (.not (.eq (.lit 4294967296) (.lit 0))) (.app 0 [(.int (.mod (.add (.sub (.var ⟨3, "x"⟩) (.lit 1)) (.lit 4294967296)) (.lit 4294967296)))]))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₃ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((¬ ((4294967296 : Int) = (0 : Int))) ∧ ((isUInt32 (Int.tmod ((x₃ - (1 : Int)) + (4294967296 : Int)) (4294967296 : Int))) ∧ ((¬ (x₃ > 0)) ∨ ((Int.tmod ((x₃ - (1 : Int)) + (4294967296 : Int)) (4294967296 : Int)) = (x₃ - 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₄_correct : dec₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₄_fn, digit₁_fn]) (.cons (.cons .nil digit₁_body) dec₄_body) (by simp)

/-- The contract of `dec` on integers and lists, for the calls in the proofs by `vc`. -/
def dec₄_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₃] => (isUInt32 x₃)
    | _ => False
  post := fun
    | [.int x₃, .int result₅] => (isUInt32 result₅) ∧ ((¬ (x₃ > 0)) ∨ (result₅ = (x₃ - 1)))
    | _ => False

/-- `dec₄_ispec` says what the contract of `dec` says. -/
theorem dec₄_link : dec₄_ispec.Link dec₄_fn.spec := by
  constructor
  · intro vs _ h
    simp only [dec₄_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [dec₄_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `digit` on integers and lists, for the calls in the proofs by `vc`. -/
def digit₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => (isUInt32 x₀)
    | _ => False
  post := fun
    | [.int x₀, .int result₂] => (isUInt32 result₂) ∧ (result₂ < 10)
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

/-- The proof obligation of the top-level expression `(let %c = (digit (dec 0)) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dec₄_fn, digit₁_fn] (.letin ⟨6, "%c"⟩ (.app (.var ⟨1, "digit"⟩) (.app (.var ⟨4, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨6, "%c"⟩) (.int 2147483647)) (.var ⟨6, "%c"⟩) (.binop .sub (.var ⟨6, "%c"⟩) (.int 4294967296)))) (fun _ _ => True) [(⟨4, "dec"⟩, dec₄_fn.clos), (⟨1, "digit"⟩, digit₁_fn.clos)] μ := by
  apply Vc.vc_top [(⟨4, "dec"⟩, some 1), (⟨1, "digit"⟩, some 1)] [some dec₄_ispec, some digit₁_ispec]
    (.and (.app 1 [(.int (.lit 0))]) (.allTmp (.app 2 [(.int (.lit 0)), (.int (.tmp 0))]) (.app 3 [(.int (.tmp 0))])))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨dec₄_link, digit₁_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isUInt32 (0 : Int))) ∧ (∀ t0 : Int, ((isUInt32 t0) ∧ ((¬ ((0 : Int) > 0)) ∨ (t0 = ((0 : Int) - 1)))) → ((isUInt32 t0))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let %c = (digit (dec 0)) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨6, "%c"⟩ (.app (.var ⟨1, "digit"⟩) (.app (.var ⟨4, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨6, "%c"⟩) (.int 2147483647)) (.var ⟨6, "%c"⟩) (.binop .sub (.var ⟨6, "%c"⟩) (.int 4294967296)))) (fun _ _ => True) [(⟨4, "dec"⟩, dec₄_fn.clos), (⟨1, "digit"⟩, digit₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dec₄_fn, digit₁_fn]) (.cons (.cons .nil digit₁_body) dec₄_body) (top1_wp μ)
