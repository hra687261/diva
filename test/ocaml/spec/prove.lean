import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let double x = ...`, with its contract. -/
def double₂_fn : RecFun where
  name := ⟨2, "double"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ ≤ 2000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₃ : Int), arg0 = .int x₀ ∧ res = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + x₀))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₂_body : double₂_fn.BodyOk .none [double₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun r₃ : Int => ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + x₀)))
    [(⟨2, "double"⟩, none)] [none] []
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩))) (.allTmp (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 4611686018427387903)))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ + x₀)) → (∀ t1 : Int, ((((-4611686018427387904 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (4611686018427387903 : Int)))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (x₀ + x₀)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₂_correct : double₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₂_fn]) (.cons .nil double₂_body) (by simp)

/-- `let quad x = ...`, with its contract. -/
def quad₅_fn : RecFun where
  name := ⟨5, "quad"⟩
  recursive := false
  x := ⟨4, "x"⟩
  body := (.app (.var ⟨2, "double"⟩) (.app (.var ⟨2, "double"⟩) (.var ⟨4, "x"⟩)))
  ρ := [(⟨2, "double"⟩, double₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₄ : Int), arg0 = .int x₄ ∧ ((-4611686018427387904) ≤ x₄) ∧ (x₄ ≤ 4611686018427387903) ∧ ((0 ≤ x₄) ∧ (x₄ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₄ : Int) (r₆ : Int), arg0 = .int x₄ ∧ res = .int r₆ ∧ ((-4611686018427387904) ≤ r₆) ∧ (r₆ ≤ 4611686018427387903) ∧ (r₆ ≥ 0)
      | _, _, _, _ => False }

/-- The contract of `double` on integers and lists, for the calls in the proofs by `vc`. -/
def double₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ ≤ 2000))
    | _ => False
  post := fun
    | [.int x₀, .int r₃] => ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + x₀))
    | _ => False

/-- `double₂_ispec` says what the contract of `double` says. -/
theorem double₂_link : double₂_ispec.Link double₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [double₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [double₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₅_body : quad₅_fn.BodyOk .none [quad₅_fn, double₂_fn] := by
  intro va μ ⟨x₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨4, "x"⟩] [] []
    (fun r₆ : Int => ((-4611686018427387904) ≤ r₆) ∧ (r₆ ≤ 4611686018427387903) ∧ (r₆ ≥ 0))
    [(⟨5, "quad"⟩, none), (⟨2, "double"⟩, some 1)] [none, some double₂_ispec] []
    (.and (.app 3 [(.int (.var ⟨4, "x"⟩))]) (.allTmp (.app 4 [(.int (.var ⟨4, "x"⟩)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.tmp 0))]) (.allTmp (.app 4 [(.int (.tmp 0)), (.int (.tmp 1))]) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, double₂_link, trivial⟩) trivial
    (fun r _ h => .intro x₄ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((((-4611686018427387904) ≤ x₄) ∧ (x₄ ≤ 4611686018427387903) ∧ ((0 ≤ x₄) ∧ (x₄ ≤ 2000))) ∧ (∀ t0 : Int, (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (x₄ + x₄))) → ((((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ ((0 ≤ t0) ∧ (t0 ≤ 2000))) ∧ (∀ t1 : Int, (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903) ∧ (t1 = (t0 + t0))) → (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903) ∧ (t1 ≥ 0)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₅_correct : quad₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₅_fn, double₂_fn]) (.cons (.cons .nil double₂_body) quad₅_body) (by simp)

/-- The contract of `quad` on integers and lists, for the calls in the proofs by `vc`. -/
def quad₅_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₄] => ((-4611686018427387904) ≤ x₄) ∧ (x₄ ≤ 4611686018427387903) ∧ ((0 ≤ x₄) ∧ (x₄ ≤ 1000))
    | _ => False
  post := fun
    | [.int x₄, .int r₆] => ((-4611686018427387904) ≤ r₆) ∧ (r₆ ≤ 4611686018427387903) ∧ (r₆ ≥ 0)
    | _ => False

/-- `quad₅_ispec` says what the contract of `quad` says. -/
theorem quad₅_link : quad₅_ispec.Link quad₅_fn.spec := by
  constructor
  · intro vs _ h
    simp only [quad₅_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [quad₅_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let _ = (quad 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [quad₅_fn, double₂_fn] (.letin ⟨7, "_"⟩ (.app (.var ⟨5, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨5, "quad"⟩, quad₅_fn.clos), (⟨2, "double"⟩, double₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨5, "quad"⟩, some 1), (⟨2, "double"⟩, none)] [some quad₅_ispec, none]
    (.app 1 [(.int (.lit 3))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨quad₅_link, trivial, trivial⟩) (fun _ _ => trivial)
  kernel_show (((-4611686018427387904) ≤ (3 : Int)) ∧ ((3 : Int) ≤ 4611686018427387903) ∧ ((0 ≤ (3 : Int)) ∧ ((3 : Int) ≤ 1000)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let _ = (quad 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨7, "_"⟩ (.app (.var ⟨5, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨5, "quad"⟩, quad₅_fn.clos), (⟨2, "double"⟩, double₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [quad₅_fn, double₂_fn]) (.cons (.cons .nil double₂_body) quad₅_body) (top1_wp μ)
