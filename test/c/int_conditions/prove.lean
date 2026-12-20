import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let inv d = ...`, with its contract. -/
def inv₂_fn : RecFun where
  name := ⟨2, "inv"⟩
  recursive := false
  x := ⟨0, "d"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.int 100) (.var ⟨0, "d"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (d₀ : Int), arg0 = .int d₀ ∧ (isSInt32 d₀) ∧ (d₀ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (d₀ : Int) (result₃ : Int), arg0 = .int d₀ ∧ res = .int result₃ ∧ (isSInt32 result₃)
      | _, _, _, _ => False }

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₂_body : inv₂_fn.BodyOk .none [inv₂_fn] := by
  intro va μ ⟨d₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "d"⟩] [] []
    (fun result₃ : Int => (isSInt32 result₃))
    [(⟨2, "inv"⟩, none)] [none] []
    (.and (.not (.eq (.var ⟨0, "d"⟩) (.lit 0))) (.allTmp (.eq (.tmp 0) (.div (.lit 100) (.var ⟨0, "d"⟩))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro d₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((¬ (d₀ = (0 : Int))) ∧ (∀ t0 : Int, (t0 = (Int.tdiv (100 : Int) d₀)) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ ((isSInt32 t0)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₂_correct : inv₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₂_fn]) (.cons .nil inv₂_body) (by simp)

/-- `let one z = ...`, with its contract. -/
def one₆_fn : RecFun where
  name := ⟨6, "one"⟩
  recursive := false
  x := ⟨4, "z"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨4, "z"⟩) (.int 1)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨2, "inv"⟩, inv₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (z₄ : Int), arg0 = .int z₄ ∧ (isSInt32 z₄) ∧ (¬ (z₄ ≠ 0))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (z₄ : Int) (result₇ : Int), arg0 = .int z₄ ∧ res = .int result₇ ∧ (isSInt32 result₇) ∧ (result₇ = 1)
      | _, _, _, _ => False }

/-- The proof obligation of `one`. If the proof fails, write one by hand. -/
theorem one₆_body : one₆_fn.BodyOk .none [one₆_fn, inv₂_fn] := by
  intro va μ ⟨z₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨4, "z"⟩] [] []
    (fun result₇ : Int => (isSInt32 result₇) ∧ (result₇ = 1))
    [(⟨6, "one"⟩, none), (⟨2, "inv"⟩, none)] [none, none] []
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨4, "z"⟩) (.lit 1))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro z₄ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (z₄ + (1 : Int))) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ ((isSInt32 t0) ∧ (t0 = 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `one` meets its contract: every call of `one` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem one₆_correct : one₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [one₆_fn, inv₂_fn]) (.cons (.cons .nil inv₂_body) one₆_body) (by simp)

/-- The contract of `one` on integers and lists, for the calls in the proofs by `vc`. -/
def one₆_ispec : Vc.IntSpec where
  pre := fun
    | [.int z₄] => (isSInt32 z₄) ∧ (¬ (z₄ ≠ 0))
    | _ => False
  post := fun
    | [.int z₄, .int result₇] => (isSInt32 result₇) ∧ (result₇ = 1)
    | _ => False

/-- `one₆_ispec` says what the contract of `one` says. -/
theorem one₆_link : one₆_ispec.Link one₆_fn.spec := by
  constructor
  · intro vs _ h
    simp only [one₆_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [one₆_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `inv` on integers and lists, for the calls in the proofs by `vc`. -/
def inv₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int d₀] => (isSInt32 d₀) ∧ (d₀ ≠ 0)
    | _ => False
  post := fun
    | [.int d₀, .int result₃] => (isSInt32 result₃)
    | _ => False

/-- `inv₂_ispec` says what the contract of `inv` says. -/
theorem inv₂_link : inv₂_ispec.Link inv₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [inv₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [inv₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let %r = ((one 0) + (inv 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [one₆_fn, inv₂_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨6, "one"⟩) (.int 0)) (.app (.var ⟨2, "inv"⟩) (.int 0))) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨6, "one"⟩, one₆_fn.clos), (⟨2, "inv"⟩, inv₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨6, "one"⟩, some 1), (⟨2, "inv"⟩, some 1)] [some one₆_ispec, some inv₂_ispec]
    (.and (.app 1 [(.int (.lit 0))]) (.allTmp (.app 2 [(.int (.lit 0)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.lit 0))]) (.allTmp (.app 4 [(.int (.lit 0)), (.int (.tmp 1))]) (.allTmp (.eq (.tmp 2) (.add (.tmp 0) (.tmp 1))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 2)) (.iff (.not (.eq (.tmp 3) (.lit 0))) (.le (.tmp 2) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 2))) (.iff (.not (.eq (.tmp 3) (.lit 0))) .ff))) (.not (.eq (.tmp 3) (.lit 0)))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨one₆_link, inv₂_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isSInt32 (0 : Int)) ∧ (¬ ((0 : Int) ≠ 0))) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ (t0 = 1)) → (((isSInt32 (0 : Int)) ∧ ((0 : Int) ≠ 0)) ∧ (∀ t1 : Int, ((isSInt32 t1)) → (∀ t2 : Int, (t2 = (t0 + t1)) → (∀ t3 : Int, ((((-2147483648 : Int) ≤ t2) → ((¬ (t3 = (0 : Int))) ↔ (t2 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t2)) → ((¬ (t3 = (0 : Int))) ↔ False))) → (¬ (t3 = (0 : Int)))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let %r = ((one 0) + (inv 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨6, "one"⟩) (.int 0)) (.app (.var ⟨2, "inv"⟩) (.int 0))) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨6, "one"⟩, one₆_fn.clos), (⟨2, "inv"⟩, inv₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [one₆_fn, inv₂_fn]) (.cons (.cons .nil inv₂_body) one₆_body) (top1_wp μ)
