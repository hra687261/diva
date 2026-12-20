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
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₃ : Int), arg0 = .int x₀ ∧ res = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `inc`. If the proof fails, write one by hand. -/
theorem inc₂_body : inc₂_fn.BodyOk .none [inc₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun r₃ : Int => ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + 1)))
    [(⟨2, "inc"⟩, none)] [none] []
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.lit 1))) (.allTmp (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 4611686018427387903)))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ + (1 : Int))) → (∀ t1 : Int, ((((-4611686018427387904 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (4611686018427387903 : Int)))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (x₀ + 1)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `inc` meets its contract: every call of `inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inc₂_correct : inc₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inc₂_fn]) (.cons .nil inc₂_body) (by simp)

/-- `let twice x = ...`, with its contract. -/
def twice₅_fn : RecFun where
  name := ⟨5, "twice"⟩
  recursive := false
  x := ⟨4, "x"⟩
  body := (.app (.var ⟨2, "inc"⟩) (.app (.var ⟨2, "inc"⟩) (.var ⟨4, "x"⟩)))
  ρ := [(⟨2, "inc"⟩, inc₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₄ : Int), arg0 = .int x₄ ∧ ((-4611686018427387904) ≤ x₄) ∧ (x₄ ≤ 4611686018427387903) ∧ ((0 ≤ x₄) ∧ (x₄ < 50))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₄ : Int) (r₆ : Int), arg0 = .int x₄ ∧ res = .int r₆ ∧ ((-4611686018427387904) ≤ r₆) ∧ (r₆ ≤ 4611686018427387903) ∧ (r₆ = (x₄ + 2))
      | _, _, _, _ => False }

/-- The contract of `inc` on integers and lists, for the calls in the proofs by `vc`. -/
def inc₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
    | _ => False
  post := fun
    | [.int x₀, .int r₃] => ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + 1))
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

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₅_body : twice₅_fn.BodyOk .none [twice₅_fn, inc₂_fn] := by
  intro va μ ⟨x₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨4, "x"⟩] [] []
    (fun r₆ : Int => ((-4611686018427387904) ≤ r₆) ∧ (r₆ ≤ 4611686018427387903) ∧ (r₆ = (x₄ + 2)))
    [(⟨5, "twice"⟩, none), (⟨2, "inc"⟩, some 1)] [none, some inc₂_ispec] []
    (.and (.app 3 [(.int (.var ⟨4, "x"⟩))]) (.allTmp (.app 4 [(.int (.var ⟨4, "x"⟩)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.tmp 0))]) (.allTmp (.app 4 [(.int (.tmp 0)), (.int (.tmp 1))]) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, inc₂_link, trivial⟩) trivial
    (fun r _ h => .intro x₄ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((((-4611686018427387904) ≤ x₄) ∧ (x₄ ≤ 4611686018427387903) ∧ ((0 ≤ x₄) ∧ (x₄ < 100))) ∧ (∀ t0 : Int, (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (x₄ + 1))) → ((((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ ((0 ≤ t0) ∧ (t0 < 100))) ∧ (∀ t1 : Int, (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903) ∧ (t1 = (t0 + 1))) → (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903) ∧ (t1 = (x₄ + 2))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₅_correct : twice₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₅_fn, inc₂_fn]) (.cons (.cons .nil inc₂_body) twice₅_body) (by simp)

/-- The contract of `twice` on integers and lists, for the calls in the proofs by `vc`. -/
def twice₅_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₄] => ((-4611686018427387904) ≤ x₄) ∧ (x₄ ≤ 4611686018427387903) ∧ ((0 ≤ x₄) ∧ (x₄ < 50))
    | _ => False
  post := fun
    | [.int x₄, .int r₆] => ((-4611686018427387904) ≤ r₆) ∧ (r₆ ≤ 4611686018427387903) ∧ (r₆ = (x₄ + 2))
    | _ => False

/-- `twice₅_ispec` says what the contract of `twice` says. -/
theorem twice₅_link : twice₅_ispec.Link twice₅_fn.spec := by
  constructor
  · intro vs _ h
    simp only [twice₅_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [twice₅_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let _ = (twice 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [twice₅_fn, inc₂_fn] (.letin ⟨7, "_"⟩ (.app (.var ⟨5, "twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨5, "twice"⟩, twice₅_fn.clos), (⟨2, "inc"⟩, inc₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨5, "twice"⟩, some 1), (⟨2, "inc"⟩, none)] [some twice₅_ispec, none]
    (.app 1 [(.int (.lit 3))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨twice₅_link, trivial, trivial⟩) (fun _ _ => trivial)
  kernel_show (((-4611686018427387904) ≤ (3 : Int)) ∧ ((3 : Int) ≤ 4611686018427387903) ∧ ((0 ≤ (3 : Int)) ∧ ((3 : Int) < 50)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let _ = (twice 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨7, "_"⟩ (.app (.var ⟨5, "twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨5, "twice"⟩, twice₅_fn.clos), (⟨2, "inc"⟩, inc₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [twice₅_fn, inc₂_fn]) (.cons (.cons .nil inc₂_body) twice₅_body) (top1_wp μ)
