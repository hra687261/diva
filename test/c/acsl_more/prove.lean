import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let fold x = ...`, with its contract. -/
def fold₂_fn : RecFun where
  name := ⟨2, "fold"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.ite (.binop .gt (.var ⟨0, "x"⟩) (.int 50)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨0, "x"⟩) (.int 50)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨0, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₃ : Int), arg0 = .int x₀ ∧ res = .int result₃ ∧ (isSInt32 result₃) ∧ ((¬ (x₀ > 50)) ∨ (result₃ = (x₀ - 50))) ∧ ((¬ (x₀ ≤ 50)) ∨ (result₃ = x₀))
      | _, _, _, _ => False }

/-- The proof obligation of `fold`. If the proof fails, write one by hand. -/
theorem fold₂_body : fold₂_fn.BodyOk .none [fold₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun result₃ : Int => (isSInt32 result₃) ∧ ((¬ (x₀ > 50)) ∨ (result₃ = (x₀ - 50))) ∧ ((¬ (x₀ ≤ 50)) ∨ (result₃ = x₀)))
    [(⟨2, "fold"⟩, none)] [none] []
    (.allTmp (.imp (.lt (.lit 50) (.var ⟨0, "x"⟩)) (.eq (.tmp 0) (.sub (.var ⟨0, "x"⟩) (.lit 50)))) (.allTmp (.imp (.lt (.lit 50) (.var ⟨0, "x"⟩)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff)))) (.and (.imp (.lt (.lit 50) (.var ⟨0, "x"⟩)) (.not (.eq (.tmp 1) (.lit 0)))) (.allTmp (.and (.imp (.lt (.lit 50) (.var ⟨0, "x"⟩)) (.eq (.tmp 2) (.tmp 0))) (.imp (.not (.lt (.lit 50) (.var ⟨0, "x"⟩))) (.eq (.tmp 2) (.var ⟨0, "x"⟩)))) (.app 0 [(.int (.tmp 2))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (((50 : Int) < x₀) → (t0 = (x₀ - (50 : Int)))) → (∀ t1 : Int, (((50 : Int) < x₀) → ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False)))) → ((((50 : Int) < x₀) → (¬ (t1 = (0 : Int)))) ∧ (∀ t2 : Int, ((((50 : Int) < x₀) → (t2 = t0)) ∧ ((¬ ((50 : Int) < x₀)) → (t2 = x₀))) → ((isSInt32 t2) ∧ ((¬ (x₀ > 50)) ∨ (t2 = (x₀ - 50))) ∧ ((¬ (x₀ ≤ 50)) ∨ (t2 = x₀))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `fold` meets its contract: every call of `fold` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem fold₂_correct : fold₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [fold₂_fn]) (.cons .nil fold₂_body) (by simp)

/-- The contract of `fold` on integers and lists, for the calls in the proofs by `vc`. -/
def fold₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ ≤ 100))
    | _ => False
  post := fun
    | [.int x₀, .int result₃] => (isSInt32 result₃) ∧ ((¬ (x₀ > 50)) ∨ (result₃ = (x₀ - 50))) ∧ ((¬ (x₀ ≤ 50)) ∨ (result₃ = x₀))
    | _ => False

/-- `fold₂_ispec` says what the contract of `fold` says. -/
theorem fold₂_link : fold₂_ispec.Link fold₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [fold₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [fold₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(fold 70)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [fold₂_fn] (.app (.var ⟨2, "fold"⟩) (.int 70)) (fun _ _ => True) [(⟨2, "fold"⟩, fold₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨2, "fold"⟩, some 1)] [some fold₂_ispec]
    (.app 1 [(.int (.lit 70))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨fold₂_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((isSInt32 (70 : Int)) ∧ ((0 ≤ (70 : Int)) ∧ ((70 : Int) ≤ 100)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(fold 70)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨2, "fold"⟩) (.int 70)) (fun _ _ => True) [(⟨2, "fold"⟩, fold₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [fold₂_fn]) (.cons .nil fold₂_body) (top1_wp μ)
