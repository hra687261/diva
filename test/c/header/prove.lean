import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let inc x = ...`, with its contract. -/
def inc₂_fn : RecFun where
  name := ⟨2, "inc"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₃ : Int), arg0 = .int x₀ ∧ res = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (x₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `inc`. If the proof fails, write one by hand. -/
theorem inc₂_body : inc₂_fn.BodyOk .none [inc₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun result₃ : Int => (isSInt32 result₃) ∧ (result₃ = (x₀ + 1)))
    [(⟨2, "inc"⟩, none)] [none] []
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.lit 1))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ + (1 : Int))) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ ((isSInt32 t0) ∧ (t0 = (x₀ + 1)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `inc` meets its contract: every call of `inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inc₂_correct : inc₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inc₂_fn]) (.cons .nil inc₂_body) (by simp)

/-- The contract of `inc` on integers and lists, for the calls in the proofs by `vc`. -/
def inc₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
    | _ => False
  post := fun
    | [.int x₀, .int result₃] => (isSInt32 result₃) ∧ (result₃ = (x₀ + 1))
    | _ => False

/-- `inc₂_ispec` says what the contract of `inc` says. -/
theorem inc₂_link : inc₂_ispec.Link inc₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [inc₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [inc₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(inc 41)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [inc₂_fn] (.app (.var ⟨2, "inc"⟩) (.int 41)) (fun _ _ => True) [(⟨2, "inc"⟩, inc₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨2, "inc"⟩, some 1)] [some inc₂_ispec]
    (.app 1 [(.int (.lit 41))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨inc₂_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((isSInt32 (41 : Int)) ∧ ((0 ≤ (41 : Int)) ∧ ((41 : Int) < 100)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(inc 41)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨2, "inc"⟩) (.int 41)) (fun _ _ => True) [(⟨2, "inc"⟩, inc₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [inc₂_fn]) (.cons .nil inc₂_body) (top1_wp μ)
