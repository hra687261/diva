import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Mylib.Util.next x = ...`, with its contract. -/
def Mylib.Util.next₃_fn : RecFun where
  name := ⟨3, "Mylib.Util.next"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "x"⟩) (.var ⟨0, "Base.Consts.one"⟩)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "Base.Consts.one"⟩, (.int 1))]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁ : Int), arg0 = .int x₁ ∧ ((-4611686018427387904) ≤ x₁) ∧ (x₁ ≤ 4611686018427387903) ∧ ((0 ≤ x₁) ∧ (x₁ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁ : Int) (r₄ : Int), arg0 = .int x₁ ∧ res = .int r₄ ∧ ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ (r₄ = (x₁ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `Mylib.Util.next`. If the proof fails, write one by hand. -/
theorem Mylib.Util.next₃_body : Mylib.Util.next₃_fn.BodyOk .none [Mylib.Util.next₃_fn] := by
  intro va μ ⟨x₁, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨1, "x"⟩, ⟨0, "Base.Consts.one"⟩] [] []
    (fun r₄ : Int => ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ (r₄ = (x₁ + 1)))
    [(⟨3, "Mylib.Util.next"⟩, none)] [none] [] []
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨1, "x"⟩) (.var ⟨0, "Base.Consts.one"⟩))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.app 0 [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₁ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (let «Base.Consts.one₀» : Int := (1); (∀ t0 : Int, (t0 = (x₁ + «Base.Consts.one₀»)) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (x₁ + 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `Mylib.Util.next` meets its contract: every call of `Mylib.Util.next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Mylib.Util.next₃_correct : Mylib.Util.next₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Mylib.Util.next₃_fn]) (.cons .nil Mylib.Util.next₃_body) (by simp)

/-- `let Mylib.Calc.twice x = ...`, with its contract. -/
def Mylib.Calc.twice₆_fn : RecFun where
  name := ⟨6, "Mylib.Calc.twice"⟩
  recursive := false
  x := ⟨5, "x"⟩
  body := (.app (.var ⟨3, "Mylib.Util.next"⟩) (.app (.var ⟨3, "Mylib.Util.next"⟩) (.var ⟨5, "x"⟩)))
  ρ := [(⟨3, "Mylib.Util.next"⟩, Mylib.Util.next₃_fn.clos), (⟨0, "Base.Consts.one"⟩, (.int 1))]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₅ : Int), arg0 = .int x₅ ∧ ((-4611686018427387904) ≤ x₅) ∧ (x₅ ≤ 4611686018427387903) ∧ ((0 ≤ x₅) ∧ (x₅ < 50))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₅ : Int) (r₇ : Int), arg0 = .int x₅ ∧ res = .int r₇ ∧ ((-4611686018427387904) ≤ r₇) ∧ (r₇ ≤ 4611686018427387903) ∧ (r₇ = (x₅ + 2))
      | _, _, _, _ => False }

/-- The contract of `Mylib.Util.next` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def Mylib.Util.next₃_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₁] => ((-4611686018427387904) ≤ x₁) ∧ (x₁ ≤ 4611686018427387903) ∧ ((0 ≤ x₁) ∧ (x₁ < 100))
    | _ => False
  post := fun
    | [.int x₁, .int r₄] => ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ (r₄ = (x₁ + 1))
    | _ => False

/-- `Mylib.Util.next₃_ispec` says what the contract of `Mylib.Util.next` says. -/
theorem Mylib.Util.next₃_link : Mylib.Util.next₃_ispec.Link Mylib.Util.next₃_fn.spec := by
  constructor
  · intro vs _ h
    simp only [Mylib.Util.next₃_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [Mylib.Util.next₃_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `Mylib.Calc.twice`. If the proof fails, write one by hand. -/
theorem Mylib.Calc.twice₆_body : Mylib.Calc.twice₆_fn.BodyOk .none [Mylib.Calc.twice₆_fn, Mylib.Util.next₃_fn] := by
  intro va μ ⟨x₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨5, "x"⟩] [] []
    (fun r₇ : Int => ((-4611686018427387904) ≤ r₇) ∧ (r₇ ≤ 4611686018427387903) ∧ (r₇ = (x₅ + 2)))
    [(⟨6, "Mylib.Calc.twice"⟩, none), (⟨3, "Mylib.Util.next"⟩, some 1)] [none, some Mylib.Util.next₃_ispec] [] []
    (.and (.app 3 [(.int (.var ⟨5, "x"⟩))]) (.forallInt (.app 4 [(.int (.var ⟨5, "x"⟩)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.tmp 0))]) (.forallInt (.app 4 [(.int (.tmp 0)), (.int (.tmp 1))]) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, Mylib.Util.next₃_link, trivial⟩) trivial
    (fun r _ h => .intro x₅ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((((-4611686018427387904) ≤ x₅) ∧ (x₅ ≤ 4611686018427387903) ∧ ((0 ≤ x₅) ∧ (x₅ < 100))) ∧ (∀ t0 : Int, (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (x₅ + 1))) → ((((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ ((0 ≤ t0) ∧ (t0 < 100))) ∧ (∀ t1 : Int, (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903) ∧ (t1 = (t0 + 1))) → (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903) ∧ (t1 = (x₅ + 2))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `Mylib.Calc.twice` meets its contract: every call of `Mylib.Calc.twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Mylib.Calc.twice₆_correct : Mylib.Calc.twice₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Mylib.Calc.twice₆_fn, Mylib.Util.next₃_fn]) (.cons (.cons .nil Mylib.Util.next₃_body) Mylib.Calc.twice₆_body) (by simp)

/-- The contract of `Mylib.Calc.twice` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def Mylib.Calc.twice₆_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₅] => ((-4611686018427387904) ≤ x₅) ∧ (x₅ ≤ 4611686018427387903) ∧ ((0 ≤ x₅) ∧ (x₅ < 50))
    | _ => False
  post := fun
    | [.int x₅, .int r₇] => ((-4611686018427387904) ≤ r₇) ∧ (r₇ ≤ 4611686018427387903) ∧ (r₇ = (x₅ + 2))
    | _ => False

/-- `Mylib.Calc.twice₆_ispec` says what the contract of `Mylib.Calc.twice` says. -/
theorem Mylib.Calc.twice₆_link : Mylib.Calc.twice₆_ispec.Link Mylib.Calc.twice₆_fn.spec := by
  constructor
  · intro vs _ h
    simp only [Mylib.Calc.twice₆_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [Mylib.Calc.twice₆_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let _ = (Mylib.Calc.twice 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Mylib.Calc.twice₆_fn, Mylib.Util.next₃_fn] (.letin ⟨8, "_"⟩ (.app (.var ⟨6, "Mylib.Calc.twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨6, "Mylib.Calc.twice"⟩, Mylib.Calc.twice₆_fn.clos), (⟨3, "Mylib.Util.next"⟩, Mylib.Util.next₃_fn.clos), (⟨0, "Base.Consts.one"⟩, (.int 1))] μ := by
  apply Vc.vc_top [(⟨6, "Mylib.Calc.twice"⟩, some 1), (⟨3, "Mylib.Util.next"⟩, none)] [some Mylib.Calc.twice₆_ispec, none]
    (.app 1 [(.int (.lit 3))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨Mylib.Calc.twice₆_link, trivial, trivial⟩) (fun _ _ => trivial)
  kernel_show (((-4611686018427387904) ≤ (3 : Int)) ∧ ((3 : Int) ≤ 4611686018427387903) ∧ ((0 ≤ (3 : Int)) ∧ ((3 : Int) < 50)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let _ = (Mylib.Calc.twice 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨8, "_"⟩ (.app (.var ⟨6, "Mylib.Calc.twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨6, "Mylib.Calc.twice"⟩, Mylib.Calc.twice₆_fn.clos), (⟨3, "Mylib.Util.next"⟩, Mylib.Util.next₃_fn.clos), (⟨0, "Base.Consts.one"⟩, (.int 1))] μ :=
  Holds.of_wp (S := .none) (Γ := [Mylib.Calc.twice₆_fn, Mylib.Util.next₃_fn]) (.cons (.cons .nil Mylib.Util.next₃_body) Mylib.Calc.twice₆_body) (top1_wp μ)
