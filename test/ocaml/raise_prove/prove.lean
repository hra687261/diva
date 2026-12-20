import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next x = ...`, with its contract. -/
def next₃_fn : RecFun where
  name := ⟨3, "next"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.raise (.ctor ⟨1, "Negative"⟩ .unit)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₄ : Int), arg0 = .int x₀ ∧ res = .int result₄ ∧ ((-4611686018427387904) ≤ result₄) ∧ (result₄ ≤ 4611686018427387903) ∧ (result₄ = (x₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₃_body : next₃_fn.BodyOk .none [next₃_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun result₄ : Int => ((-4611686018427387904) ≤ result₄) ∧ (result₄ ≤ 4611686018427387903) ∧ (result₄ = (x₀ + 1)))
    [(⟨3, "next"⟩, none)] [none] []
    (.and (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.allTmp (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.lit 1)))) (.allTmp (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 4611686018427387903)))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff)))) (.and (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.not (.eq (.tmp 1) (.lit 0)))) (.app 0 [(.int (.tmp 0))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((¬ (x₀ < (0 : Int))) ∧ (∀ t0 : Int, ((¬ (x₀ < (0 : Int))) → (t0 = (x₀ + (1 : Int)))) → (∀ t1 : Int, ((¬ (x₀ < (0 : Int))) → ((((-4611686018427387904 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (4611686018427387903 : Int)))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False)))) → (((¬ (x₀ < (0 : Int))) → (¬ (t1 = (0 : Int)))) ∧ (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (x₀ + 1))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₃_correct : next₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₃_fn]) (.cons .nil next₃_body) (by simp)

/-- `let guarded x = ...`, with its contract. -/
def guarded₉_fn : RecFun where
  name := ⟨9, "guarded"⟩
  recursive := false
  x := ⟨5, "x"⟩
  body := (.tryw (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨5, "x"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) ⟨7, "%exn"⟩ (.ctorCase (.var ⟨7, "%exn"⟩) ⟨1, "Negative"⟩ ⟨8, "_"⟩ (.int 0) (.raise (.var ⟨7, "%exn"⟩))))
  ρ := [(⟨3, "next"⟩, next₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₅ : Int), arg0 = .int x₅ ∧ ((-4611686018427387904) ≤ x₅) ∧ (x₅ ≤ 4611686018427387903) ∧ ((0 ≤ x₅) ∧ (x₅ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₅ : Int) (result₁₀ : Int), arg0 = .int x₅ ∧ res = .int result₁₀ ∧ ((-4611686018427387904) ≤ result₁₀) ∧ (result₁₀ ≤ 4611686018427387903) ∧ (result₁₀ = (x₅ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `guarded`. If the proof fails, write one by hand. -/
theorem guarded₉_body : guarded₉_fn.BodyOk .none [guarded₉_fn, next₃_fn] := by
  intro va μ ⟨x₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨5, "x"⟩] [] []
    (fun result₁₀ : Int => ((-4611686018427387904) ≤ result₁₀) ∧ (result₁₀ ≤ 4611686018427387903) ∧ (result₁₀ = (x₅ + 1)))
    [(⟨9, "guarded"⟩, none), (⟨3, "next"⟩, none)] [none, none] []
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨5, "x"⟩) (.lit 1))) (.allTmp (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 4611686018427387903)))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₅ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₅ + (1 : Int))) → (∀ t1 : Int, ((((-4611686018427387904 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (4611686018427387903 : Int)))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (x₅ + 1)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `guarded` meets its contract: every call of `guarded` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem guarded₉_correct : guarded₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [guarded₉_fn, next₃_fn]) (.cons (.cons .nil next₃_body) guarded₉_body) (by simp)

/-- `let wrong x = ...`, with its contract. -/
def wrong₁₃_fn : RecFun where
  name := ⟨13, "wrong"⟩
  recursive := false
  x := ⟨11, "x"⟩
  body := (.ite (.binop .lt (.var ⟨11, "x"⟩) (.int 0)) (.raise (.ctor ⟨12, "Failure"⟩ .unit)) (.var ⟨11, "x"⟩))
  ρ := [(⟨9, "guarded"⟩, guarded₉_fn.clos), (⟨3, "next"⟩, next₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₁ : Int), arg0 = .int x₁₁ ∧ ((-4611686018427387904) ≤ x₁₁) ∧ (x₁₁ ≤ 4611686018427387903) ∧ (x₁₁ < 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₁ : Int) (result₁₄ : Int), arg0 = .int x₁₁ ∧ res = .int result₁₄ ∧ ((-4611686018427387904) ≤ result₁₄) ∧ (result₁₄ ≤ 4611686018427387903) ∧ (result₁₄ = x₁₁)
      | _, _, _, _ => False }

/-- The proof obligation of `wrong`. If the proof fails, write one by hand. -/
theorem wrong₁₃_body : wrong₁₃_fn.BodyOk .none [wrong₁₃_fn, guarded₉_fn, next₃_fn] := by
  intro va μ ⟨x₁₁, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨11, "x"⟩] [] []
    (fun result₁₄ : Int => ((-4611686018427387904) ≤ result₁₄) ∧ (result₁₄ ≤ 4611686018427387903) ∧ (result₁₄ = x₁₁))
    [(⟨13, "wrong"⟩, none), (⟨9, "guarded"⟩, none), (⟨3, "next"⟩, none)] [none, none, none] []
    (.and (.not (.lt (.var ⟨11, "x"⟩) (.lit 0))) (.app 0 [(.int (.var ⟨11, "x"⟩))]))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₁₁ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((¬ (x₁₁ < (0 : Int))) ∧ (((-4611686018427387904) ≤ x₁₁) ∧ (x₁₁ ≤ 4611686018427387903) ∧ (x₁₁ = x₁₁))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `wrong` meets its contract: every call of `wrong` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem wrong₁₃_correct : wrong₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [wrong₁₃_fn, guarded₉_fn, next₃_fn]) (.cons (.cons (.cons .nil next₃_body) guarded₉_body) wrong₁₃_body) (by simp)
