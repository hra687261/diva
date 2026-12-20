import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let share a = ...`, with its contract. -/
def share₃_fn : RecFun where
  name := ⟨3, "share"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.int 100) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "a"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ (isSInt32 a₀) ∧ ((0 ≤ a₀) ∧ (a₀ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₀ : Int) (result₄ : Int), arg0 = .int a₀ ∧ res = .int result₄ ∧ (isSInt32 result₄) ∧ ((0 ≤ result₄) ∧ (result₄ ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `share`. If the proof fails, write one by hand. -/
theorem share₃_body : share₃_fn.BodyOk .none [share₃_fn] := by
  intro va μ ⟨a₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "a"⟩] [] []
    (fun result₄ : Int => (isSInt32 result₄) ∧ ((0 ≤ result₄) ∧ (result₄ ≤ 100)))
    [(⟨3, "share"⟩, none)] [none] []
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨0, "a"⟩) (.lit 1))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.and (.not (.eq (.tmp 0) (.lit 0))) (.allTmp (.eq (.tmp 2) (.div (.lit 100) (.tmp 0))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 2)) (.iff (.not (.eq (.tmp 3) (.lit 0))) (.le (.tmp 2) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 2))) (.iff (.not (.eq (.tmp 3) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 3) (.lit 0))) (.app 0 [(.int (.tmp 2))]))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro a₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (a₀ + (1 : Int))) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ ((¬ (t0 = (0 : Int))) ∧ (∀ t2 : Int, (t2 = (Int.tdiv (100 : Int) t0)) → (∀ t3 : Int, ((((-2147483648 : Int) ≤ t2) → ((¬ (t3 = (0 : Int))) ↔ (t2 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t2)) → ((¬ (t3 = (0 : Int))) ↔ False))) → ((¬ (t3 = (0 : Int))) ∧ ((isSInt32 t2) ∧ ((0 ≤ t2) ∧ (t2 ≤ 100)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `share` meets its contract: every call of `share` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem share₃_correct : share₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [share₃_fn]) (.cons .nil share₃_body) (by simp)

/-- The contract of `share` on integers and lists, for the calls in the proofs by `vc`. -/
def share₃_ispec : Vc.IntSpec where
  pre := fun
    | [.int a₀] => (isSInt32 a₀) ∧ ((0 ≤ a₀) ∧ (a₀ ≤ 100))
    | _ => False
  post := fun
    | [.int a₀, .int result₄] => (isSInt32 result₄) ∧ ((0 ≤ result₄) ∧ (result₄ ≤ 100))
    | _ => False

/-- `share₃_ispec` says what the contract of `share` says. -/
theorem share₃_link : share₃_ispec.Link share₃_fn.spec := by
  constructor
  · intro vs _ h
    simp only [share₃_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [share₃_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(share 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [share₃_fn] (.app (.var ⟨3, "share"⟩) (.int 3)) (fun _ _ => True) [(⟨3, "share"⟩, share₃_fn.clos)] μ := by
  apply Vc.vc_top [(⟨3, "share"⟩, some 1)] [some share₃_ispec]
    (.app 1 [(.int (.lit 3))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨share₃_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((isSInt32 (3 : Int)) ∧ ((0 ≤ (3 : Int)) ∧ ((3 : Int) ≤ 100)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(share 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨3, "share"⟩) (.int 3)) (fun _ _ => True) [(⟨3, "share"⟩, share₃_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [share₃_fn]) (.cons .nil share₃_body) (top1_wp μ)
