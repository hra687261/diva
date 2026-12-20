import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let lib::inc x = ...`, with its contract. -/
def lib.inc₂_fn : RecFun where
  name := ⟨2, "lib::inc"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) («%result₃» : Int), arg0 = .int x₀ ∧ res = .int «%result₃» ∧ (isSInt32 «%result₃») ∧ («%result₃» = (x₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `lib::inc`. If the proof fails, write one by hand. -/
theorem lib.inc₂_body : lib.inc₂_fn.BodyOk .none [lib.inc₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun «%result₃» : Int => (isSInt32 «%result₃») ∧ («%result₃» = (x₀ + 1)))
    [(⟨2, "lib::inc"⟩, none)] [none] []
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.lit 1))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ + (1 : Int))) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ ((isSInt32 t0) ∧ (t0 = (x₀ + 1)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `lib::inc` meets its contract: every call of `lib::inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem lib.inc₂_correct : lib.inc₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [lib.inc₂_fn]) (.cons .nil lib.inc₂_body) (by simp)

/-- `let next x = ...`, with its contract. -/
def next₅_fn : RecFun where
  name := ⟨5, "next"⟩
  recursive := false
  x := ⟨4, "x"⟩
  body := (.app (.var ⟨2, "lib::inc"⟩) (.var ⟨4, "x"⟩))
  ρ := [(⟨2, "lib::inc"⟩, lib.inc₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₄ : Int), arg0 = .int x₄ ∧ (isSInt32 x₄) ∧ ((0 ≤ x₄) ∧ (x₄ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₄ : Int) («%result₆» : Int), arg0 = .int x₄ ∧ res = .int «%result₆» ∧ (isSInt32 «%result₆») ∧ («%result₆» = (x₄ + 1))
      | _, _, _, _ => False }

/-- The contract of `lib::inc` on integers and lists, for the calls in the proofs by `vc`. -/
def lib.inc₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
    | _ => False
  post := fun
    | [.int x₀, .int «%result₃»] => (isSInt32 «%result₃») ∧ («%result₃» = (x₀ + 1))
    | _ => False

/-- `lib.inc₂_ispec` says what the contract of `lib::inc` says. -/
theorem lib.inc₂_link : lib.inc₂_ispec.Link lib.inc₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [lib.inc₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [lib.inc₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₅_body : next₅_fn.BodyOk .none [next₅_fn, lib.inc₂_fn] := by
  intro va μ ⟨x₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨4, "x"⟩] [] []
    (fun «%result₆» : Int => (isSInt32 «%result₆») ∧ («%result₆» = (x₄ + 1)))
    [(⟨5, "next"⟩, none), (⟨2, "lib::inc"⟩, some 1)] [none, some lib.inc₂_ispec] []
    (.and (.app 3 [(.int (.var ⟨4, "x"⟩))]) (.allTmp (.app 4 [(.int (.var ⟨4, "x"⟩)), (.int (.tmp 0))]) (.app 0 [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, lib.inc₂_link, trivial⟩) trivial
    (fun r _ h => .intro x₄ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((((isSInt32 x₄) ∧ ((0 ≤ x₄) ∧ (x₄ < 100))) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ (t0 = (x₄ + 1))) → ((isSInt32 t0) ∧ (t0 = (x₄ + 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₅_correct : next₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₅_fn, lib.inc₂_fn]) (.cons (.cons .nil lib.inc₂_body) next₅_body) (by simp)

/-- The contract of `next` on integers and lists, for the calls in the proofs by `vc`. -/
def next₅_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₄] => (isSInt32 x₄) ∧ ((0 ≤ x₄) ∧ (x₄ < 100))
    | _ => False
  post := fun
    | [.int x₄, .int «%result₆»] => (isSInt32 «%result₆») ∧ («%result₆» = (x₄ + 1))
    | _ => False

/-- `next₅_ispec` says what the contract of `next` says. -/
theorem next₅_link : next₅_ispec.Link next₅_fn.spec := by
  constructor
  · intro vs _ h
    simp only [next₅_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [next₅_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(next 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₅_fn, lib.inc₂_fn] (.app (.var ⟨5, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨5, "next"⟩, next₅_fn.clos), (⟨2, "lib::inc"⟩, lib.inc₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨5, "next"⟩, some 1), (⟨2, "lib::inc"⟩, none)] [some next₅_ispec, none]
    (.app 1 [(.int (.lit 3))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨next₅_link, trivial, trivial⟩) (fun _ _ => trivial)
  kernel_show ((isSInt32 (3 : Int)) ∧ ((0 ≤ (3 : Int)) ∧ ((3 : Int) < 100)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(next 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨5, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨5, "next"⟩, next₅_fn.clos), (⟨2, "lib::inc"⟩, lib.inc₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₅_fn, lib.inc₂_fn]) (.cons (.cons .nil lib.inc₂_body) next₅_body) (top1_wp μ)
