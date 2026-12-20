import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let to_i8 a = ...`, with its contract. -/
def to_i8₂_fn : RecFun where
  name := ⟨2, "to_i8"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.letin ⟨1, "%c"⟩ (.binop .mod (.binop .add (.binop .mod (.var ⟨0, "a"⟩) (.int 256)) (.int 256)) (.int 256)) (.ite (.binop .le (.var ⟨1, "%c"⟩) (.int 127)) (.var ⟨1, "%c"⟩) (.binop .sub (.var ⟨1, "%c"⟩) (.int 256))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ (isSInt32 a₀) ∧ ((a₀ ≥ 128) ∧ (a₀ < 256))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₀ : Int) («%result₃» : Int), arg0 = .int a₀ ∧ res = .int «%result₃» ∧ (isSInt8 «%result₃») ∧ («%result₃» = (a₀ - 256))
      | _, _, _, _ => False }

/-- The proof obligation of `to_i8`. If the proof fails, write one by hand. -/
theorem to_i8₂_body : to_i8₂_fn.BodyOk .none [to_i8₂_fn] := by
  intro va μ ⟨a₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "a"⟩] [] []
    (fun «%result₃» : Int => (isSInt8 «%result₃») ∧ («%result₃» = (a₀ - 256)))
    [(⟨2, "to_i8"⟩, none)] [none] []
    (.and (.not (.eq (.lit 256) (.lit 0))) (.and (.not (.eq (.lit 256) (.lit 0))) (.allTmp (.eq (.tmp 0) (.mod (.add (.mod (.var ⟨0, "a"⟩) (.lit 256)) (.lit 256)) (.lit 256))) (.allTmp (.and (.imp (.le (.tmp 0) (.lit 127)) (.eq (.tmp 1) (.tmp 0))) (.imp (.not (.le (.tmp 0) (.lit 127))) (.eq (.tmp 1) (.sub (.tmp 0) (.lit 256))))) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro a₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((¬ ((256 : Int) = (0 : Int))) ∧ ((¬ ((256 : Int) = (0 : Int))) ∧ (∀ t0 : Int, (t0 = (Int.tmod ((Int.tmod a₀ (256 : Int)) + (256 : Int)) (256 : Int))) → (∀ t1 : Int, (((t0 ≤ (127 : Int)) → (t1 = t0)) ∧ ((¬ (t0 ≤ (127 : Int))) → (t1 = (t0 - (256 : Int))))) → ((isSInt8 t1) ∧ (t1 = (a₀ - 256))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `to_i8` meets its contract: every call of `to_i8` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem to_i8₂_correct : to_i8₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [to_i8₂_fn]) (.cons .nil to_i8₂_body) (by simp)

/-- The contract of `to_i8` on integers and lists, for the calls in the proofs by `vc`. -/
def to_i8₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int a₀] => (isSInt32 a₀) ∧ ((a₀ ≥ 128) ∧ (a₀ < 256))
    | _ => False
  post := fun
    | [.int a₀, .int «%result₃»] => (isSInt8 «%result₃») ∧ («%result₃» = (a₀ - 256))
    | _ => False

/-- `to_i8₂_ispec` says what the contract of `to_i8` says. -/
theorem to_i8₂_link : to_i8₂_ispec.Link to_i8₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [to_i8₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [to_i8₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let %r = (0 - (to_i8 200)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [to_i8₂_fn] (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.app (.var ⟨2, "to_i8"⟩) (.int 200))) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨2, "to_i8"⟩, to_i8₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨2, "to_i8"⟩, some 1)] [some to_i8₂_ispec]
    (.and (.app 1 [(.int (.lit 200))]) (.allTmp (.app 2 [(.int (.lit 200)), (.int (.tmp 0))]) (.allTmp (.eq (.tmp 1) (.sub (.lit 0) (.tmp 0))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 1)) (.iff (.not (.eq (.tmp 2) (.lit 0))) (.le (.tmp 1) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 1))) (.iff (.not (.eq (.tmp 2) (.lit 0))) .ff))) (.not (.eq (.tmp 2) (.lit 0)))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨to_i8₂_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isSInt32 (200 : Int)) ∧ (((200 : Int) ≥ 128) ∧ ((200 : Int) < 256))) ∧ (∀ t0 : Int, ((isSInt8 t0) ∧ (t0 = ((200 : Int) - 256))) → (∀ t1 : Int, (t1 = ((0 : Int) - t0)) → (∀ t2 : Int, ((((-2147483648 : Int) ≤ t1) → ((¬ (t2 = (0 : Int))) ↔ (t1 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t1)) → ((¬ (t2 = (0 : Int))) ↔ False))) → (¬ (t2 = (0 : Int)))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let %r = (0 - (to_i8 200)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.app (.var ⟨2, "to_i8"⟩) (.int 200))) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨2, "to_i8"⟩, to_i8₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [to_i8₂_fn]) (.cons .nil to_i8₂_body) (top1_wp μ)
