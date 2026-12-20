import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next x = ...`, with its contract. -/
def next₂_fn : RecFun where
  name := ⟨2, "next"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀) ∧ ((x₀ - 1) ≤ 1000)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₃ : Int), arg0 = .int x₀ ∧ res = .int result₃ ∧ (isSInt32 result₃)
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₂_body : next₂_fn.BodyOk .none [next₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun result₃ : Int => (isSInt32 result₃))
    [(⟨2, "next"⟩, none)] [none] []
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.lit 1))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ + (1 : Int))) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ ((isSInt32 t0))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₂_correct : next₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₂_fn]) (.cons .nil next₂_body) (by simp)

/-- `let ratio d = ...`, with its contract. -/
def ratio₆_fn : RecFun where
  name := ⟨6, "ratio"⟩
  recursive := false
  x := ⟨4, "d"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.int 100) (.var ⟨4, "d"⟩)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨2, "next"⟩, next₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (d₄ : Int), arg0 = .int d₄ ∧ (isSInt32 d₄) ∧ (((0 - 8) ≤ d₄) ∧ (d₄ ≤ (0 - 2)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (d₄ : Int) (result₇ : Int), arg0 = .int d₄ ∧ res = .int result₇ ∧ (isSInt32 result₇)
      | _, _, _, _ => False }

/-- The proof obligation of `ratio`. If the proof fails, write one by hand. -/
theorem ratio₆_body : ratio₆_fn.BodyOk .none [ratio₆_fn, next₂_fn] := by
  intro va μ ⟨d₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨4, "d"⟩] [] []
    (fun result₇ : Int => (isSInt32 result₇))
    [(⟨6, "ratio"⟩, none), (⟨2, "next"⟩, none)] [none, none] []
    (.and (.not (.eq (.var ⟨4, "d"⟩) (.lit 0))) (.allTmp (.eq (.tmp 0) (.div (.lit 100) (.var ⟨4, "d"⟩))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro d₄ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((¬ (d₄ = (0 : Int))) ∧ (∀ t0 : Int, (t0 = (Int.tdiv (100 : Int) d₄)) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ ((isSInt32 t0)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `ratio` meets its contract: every call of `ratio` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ratio₆_correct : ratio₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ratio₆_fn, next₂_fn]) (.cons (.cons .nil next₂_body) ratio₆_body) (by simp)

/-- The contract of `ratio` on integers and lists, for the calls in the proofs by `vc`. -/
def ratio₆_ispec : Vc.IntSpec where
  pre := fun
    | [.int d₄] => (isSInt32 d₄) ∧ (((0 - 8) ≤ d₄) ∧ (d₄ ≤ (0 - 2)))
    | _ => False
  post := fun
    | [.int d₄, .int result₇] => (isSInt32 result₇)
    | _ => False

/-- `ratio₆_ispec` says what the contract of `ratio` says. -/
theorem ratio₆_link : ratio₆_ispec.Link ratio₆_fn.spec := by
  constructor
  · intro vs _ h
    simp only [ratio₆_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [ratio₆_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `next` on integers and lists, for the calls in the proofs by `vc`. -/
def next₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => (isSInt32 x₀) ∧ ((x₀ - 1) ≤ 1000)
    | _ => False
  post := fun
    | [.int x₀, .int result₃] => (isSInt32 result₃)
    | _ => False

/-- `next₂_ispec` says what the contract of `next` says. -/
theorem next₂_link : next₂_ispec.Link next₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [next₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [next₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let _ = (next 3) in (let _ = (ratio (let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in 0))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ratio₆_fn, next₂_fn] (.letin ⟨8, "_"⟩ (.app (.var ⟨2, "next"⟩) (.int 3)) (.letin ⟨10, "_"⟩ (.app (.var ⟨6, "ratio"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.int 0))) (fun _ _ => True) [(⟨6, "ratio"⟩, ratio₆_fn.clos), (⟨2, "next"⟩, next₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨6, "ratio"⟩, some 1), (⟨2, "next"⟩, some 1)] [some ratio₆_ispec, some next₂_ispec]
    (.and (.app 3 [(.int (.lit 3))]) (.allTmp (.app 4 [(.int (.lit 3)), (.int (.tmp 0))]) (.allTmp (.eq (.tmp 1) (.tmp 0)) (.allTmp (.eq (.tmp 2) (.sub (.lit 0) (.lit 3))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 2)) (.iff (.not (.eq (.tmp 3) (.lit 0))) (.le (.tmp 2) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 2))) (.iff (.not (.eq (.tmp 3) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 3) (.lit 0))) (.app 1 [(.int (.tmp 2))])))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨ratio₆_link, next₂_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isSInt32 (3 : Int)) ∧ (((3 : Int) - 1) ≤ 1000)) ∧ (∀ t0 : Int, ((isSInt32 t0)) → (∀ t1 : Int, (t1 = t0) → (∀ t2 : Int, (t2 = ((0 : Int) - (3 : Int))) → (∀ t3 : Int, ((((-2147483648 : Int) ≤ t2) → ((¬ (t3 = (0 : Int))) ↔ (t2 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t2)) → ((¬ (t3 = (0 : Int))) ↔ False))) → ((¬ (t3 = (0 : Int))) ∧ ((isSInt32 t2) ∧ (((0 - 8) ≤ t2) ∧ (t2 ≤ (0 - 2))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let _ = (next 3) in (let _ = (ratio (let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in 0))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨8, "_"⟩ (.app (.var ⟨2, "next"⟩) (.int 3)) (.letin ⟨10, "_"⟩ (.app (.var ⟨6, "ratio"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.int 0))) (fun _ _ => True) [(⟨6, "ratio"⟩, ratio₆_fn.clos), (⟨2, "next"⟩, next₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ratio₆_fn, next₂_fn]) (.cons (.cons .nil next₂_body) ratio₆_body) (top1_wp μ)
