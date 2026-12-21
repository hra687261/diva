import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let f x = ...`, with its contract. -/
def f₈_fn : RecFun where
  name := ⟨8, "f"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨1, "a"⟩ (.alloc 0 (.int 3) (.int 0)) (.letin ⟨2, "_"⟩ (.set (.var ⟨1, "a"⟩) (.int 0) (.int 1)) (.letin ⟨3, "_"⟩ (.set (.var ⟨1, "a"⟩) (.int 1) (.int 2)) (.letin ⟨4, "_"⟩ (.set (.var ⟨1, "a"⟩) (.int 2) (.int 3)) (.letin ⟨5, "%i"⟩ (.int 1) (.letin ⟨6, "_"⟩ (.set (.var ⟨1, "a"⟩) (.var ⟨5, "%i"⟩) (.var ⟨0, "x"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.get (.var ⟨1, "a"⟩) (.int 0)) (.get (.var ⟨1, "a"⟩) (.int 1))) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₉ : Int), arg0 = .int x₀ ∧ res = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ = (1 + x₀))
      | _, _, _, _ => False }

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₈_body : f₈_fn.BodyOk .none [f₈_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun result₉ : Int => (isSInt32 result₉) ∧ (result₉ = (1 + x₀)))
    [(⟨8, "f"⟩, none)] [none] [] []
    (.and (.ok .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.forallVal (.gives .init (.alloc (.int (.lit 3)) (.int (.lit 0))) (.tmp 0)) (.and (.ok (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.and (.ok (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.and (.ok (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.forallInt (.eq (.tmp 1) (.lit 1)) (.and (.ok (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.and (.ok (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.get (.tmp 0) (.int (.lit 0)))) (.forallVal (.gives (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.get (.tmp 0) (.int (.lit 0))) (.tmp 2)) (.and (.ok (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.get (.tmp 0) (.int (.lit 1)))) (.forallVal (.gives (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.get (.tmp 0) (.int (.lit 1))) (.tmp 3)) (.and (.isInt (.tmp 2)) (.forallInt (.veq (.tmp 2) (.int (.tmp 4))) (.and (.isInt (.tmp 3)) (.forallInt (.veq (.tmp 3) (.int (.tmp 5))) (.forallInt (.eq (.tmp 6) (.add (.tmp 4) (.tmp 5))) (.and (.and (.le (.lit (-2147483648)) (.tmp 6)) (.le (.tmp 6) (.lit 2147483647))) (.app 0 [(.int (.tmp 6))]))))))))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((Outcome.isOk (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).1 = true) ∧ (∀ t0 : Value, ((allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).1 = .ok t0) → ((Outcome.isOk (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).1 = true) ∧ (∀ t1 : Int, (t1 = (1 : Int)) → ((Outcome.isOk (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).1 = true) ∧ ((Outcome.isOk (getV (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).2 t0 (Value.int (0 : Int))) = true) ∧ (∀ t2 : Value, ((getV (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).2 t0 (Value.int (0 : Int))) = .ok t2) → ((Outcome.isOk (getV (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).2 t0 (Value.int (1 : Int))) = true) ∧ (∀ t3 : Value, ((getV (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).2 t0 (Value.int (1 : Int))) = .ok t3) → ((Value.isInt t2 = true) ∧ (∀ t4 : Int, (t2 = (Value.int t4)) → ((Value.isInt t3 = true) ∧ (∀ t5 : Int, (t3 = (Value.int t5)) → (∀ t6 : Int, (t6 = (t4 + t5)) → ((((-2147483648 : Int) ≤ t6) ∧ (t6 ≤ (2147483647 : Int))) ∧ ((isSInt32 t6) ∧ (t6 = (1 + x₀)))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₈_correct : f₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₈_fn]) (.cons .nil f₈_body) (by simp)

/-- `let g i = ...`, with its contract. -/
def g₁₇_fn : RecFun where
  name := ⟨17, "g"⟩
  recursive := false
  x := ⟨10, "i"⟩
  body := (.letin ⟨11, "%set_a"⟩ (.alloc 1 (.int 3) (.bool false)) (.letin ⟨12, "a"⟩ (.alloc 2 (.int 3) (.int 0)) (.letin ⟨13, "%i"⟩ (.var ⟨10, "i"⟩) (.letin ⟨14, "_"⟩ (.set (.var ⟨12, "a"⟩) (.var ⟨13, "%i"⟩) (.int 7)) (.letin ⟨15, "_"⟩ (.set (.var ⟨11, "%set_a"⟩) (.var ⟨13, "%i"⟩) (.bool true)) (.letin ⟨16, "%i"⟩ (.var ⟨10, "i"⟩) (.letin ⟨-8, "%uninit"⟩ (.assert (.get (.var ⟨11, "%set_a"⟩) (.var ⟨16, "%i"⟩))) (.get (.var ⟨12, "a"⟩) (.var ⟨16, "%i"⟩)))))))))
  ρ := [(⟨8, "f"⟩, f₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (i₁₀ : Int), arg0 = .int i₁₀ ∧ (isSInt32 i₁₀) ∧ ((0 ≤ i₁₀) ∧ (i₁₀ < 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₁₀ : Int) (result₁₈ : Int), arg0 = .int i₁₀ ∧ res = .int result₁₈ ∧ (isSInt32 result₁₈) ∧ (result₁₈ = 7)
      | _, _, _, _ => False }

/-- The proof obligation of `g`. If the proof fails, write one by hand. -/
theorem g₁₇_body : g₁₇_fn.BodyOk .none [g₁₇_fn, f₈_fn] := by
  intro va μ ⟨i₁₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨10, "i"⟩] [] []
    (fun result₁₈ : Int => (isSInt32 result₁₈) ∧ (result₁₈ = 7))
    [(⟨17, "g"⟩, none), (⟨8, "f"⟩, none)] [none, none] [] []
    (.and (.ok .init (.alloc (.int (.lit 3)) (.bool (.lit 0)))) (.forallVal (.gives .init (.alloc (.int (.lit 3)) (.bool (.lit 0))) (.tmp 0)) (.and (.ok (.after .init (.alloc (.int (.lit 3)) (.bool (.lit 0)))) (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.forallVal (.gives (.after .init (.alloc (.int (.lit 3)) (.bool (.lit 0)))) (.alloc (.int (.lit 3)) (.int (.lit 0))) (.tmp 1)) (.forallInt (.eq (.tmp 2) (.var ⟨10, "i"⟩)) (.and (.ok (.after (.after .init (.alloc (.int (.lit 3)) (.bool (.lit 0)))) (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 1) (.int (.tmp 2)) (.int (.lit 7)))) (.and (.ok (.after (.after (.after .init (.alloc (.int (.lit 3)) (.bool (.lit 0)))) (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 1) (.int (.tmp 2)) (.int (.lit 7)))) (.set (.tmp 0) (.int (.tmp 2)) (.bool (.lit 1)))) (.forallInt (.eq (.tmp 3) (.var ⟨10, "i"⟩)) (.and (.ok (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.bool (.lit 0)))) (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 1) (.int (.tmp 2)) (.int (.lit 7)))) (.set (.tmp 0) (.int (.tmp 2)) (.bool (.lit 1)))) (.get (.tmp 0) (.int (.tmp 3)))) (.forallVal (.gives (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.bool (.lit 0)))) (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 1) (.int (.tmp 2)) (.int (.lit 7)))) (.set (.tmp 0) (.int (.tmp 2)) (.bool (.lit 1)))) (.get (.tmp 0) (.int (.tmp 3))) (.tmp 4)) (.and (.veq (.tmp 4) (.bool (.lit 1))) (.and (.ok (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.bool (.lit 0)))) (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 1) (.int (.tmp 2)) (.int (.lit 7)))) (.set (.tmp 0) (.int (.tmp 2)) (.bool (.lit 1)))) (.get (.tmp 1) (.int (.tmp 3)))) (.forallVal (.gives (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.bool (.lit 0)))) (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 1) (.int (.tmp 2)) (.int (.lit 7)))) (.set (.tmp 0) (.int (.tmp 2)) (.bool (.lit 1)))) (.get (.tmp 1) (.int (.tmp 3))) (.tmp 5)) (.and (.isInt (.tmp 5)) (.forallInt (.veq (.tmp 5) (.int (.tmp 6))) (.app 0 [(.int (.tmp 6))]))))))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro i₁₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((Outcome.isOk (allocV μ (Value.int (3 : Int)) (Value.bool (decide ((0 : Int) ≠ 0)))).1 = true) ∧ (∀ t0 : Value, ((allocV μ (Value.int (3 : Int)) (Value.bool (decide ((0 : Int) ≠ 0)))).1 = .ok t0) → ((Outcome.isOk (allocV (allocV μ (Value.int (3 : Int)) (Value.bool (decide ((0 : Int) ≠ 0)))).2 (Value.int (3 : Int)) (Value.int (0 : Int))).1 = true) ∧ (∀ t1 : Value, ((allocV (allocV μ (Value.int (3 : Int)) (Value.bool (decide ((0 : Int) ≠ 0)))).2 (Value.int (3 : Int)) (Value.int (0 : Int))).1 = .ok t1) → (∀ t2 : Int, (t2 = i₁₀) → ((Outcome.isOk (setV (allocV (allocV μ (Value.int (3 : Int)) (Value.bool (decide ((0 : Int) ≠ 0)))).2 (Value.int (3 : Int)) (Value.int (0 : Int))).2 t1 (Value.int t2) (Value.int (7 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (allocV (allocV μ (Value.int (3 : Int)) (Value.bool (decide ((0 : Int) ≠ 0)))).2 (Value.int (3 : Int)) (Value.int (0 : Int))).2 t1 (Value.int t2) (Value.int (7 : Int))).2 t0 (Value.int t2) (Value.bool (decide ((1 : Int) ≠ 0)))).1 = true) ∧ (∀ t3 : Int, (t3 = i₁₀) → ((Outcome.isOk (getV (setV (setV (allocV (allocV μ (Value.int (3 : Int)) (Value.bool (decide ((0 : Int) ≠ 0)))).2 (Value.int (3 : Int)) (Value.int (0 : Int))).2 t1 (Value.int t2) (Value.int (7 : Int))).2 t0 (Value.int t2) (Value.bool (decide ((1 : Int) ≠ 0)))).2 t0 (Value.int t3)) = true) ∧ (∀ t4 : Value, ((getV (setV (setV (allocV (allocV μ (Value.int (3 : Int)) (Value.bool (decide ((0 : Int) ≠ 0)))).2 (Value.int (3 : Int)) (Value.int (0 : Int))).2 t1 (Value.int t2) (Value.int (7 : Int))).2 t0 (Value.int t2) (Value.bool (decide ((1 : Int) ≠ 0)))).2 t0 (Value.int t3)) = .ok t4) → ((t4 = (Value.bool (decide ((1 : Int) ≠ 0)))) ∧ ((Outcome.isOk (getV (setV (setV (allocV (allocV μ (Value.int (3 : Int)) (Value.bool (decide ((0 : Int) ≠ 0)))).2 (Value.int (3 : Int)) (Value.int (0 : Int))).2 t1 (Value.int t2) (Value.int (7 : Int))).2 t0 (Value.int t2) (Value.bool (decide ((1 : Int) ≠ 0)))).2 t1 (Value.int t3)) = true) ∧ (∀ t5 : Value, ((getV (setV (setV (allocV (allocV μ (Value.int (3 : Int)) (Value.bool (decide ((0 : Int) ≠ 0)))).2 (Value.int (3 : Int)) (Value.int (0 : Int))).2 t1 (Value.int t2) (Value.int (7 : Int))).2 t0 (Value.int t2) (Value.bool (decide ((1 : Int) ≠ 0)))).2 t1 (Value.int t3)) = .ok t5) → ((Value.isInt t5 = true) ∧ (∀ t6 : Int, (t5 = (Value.int t6)) → ((isSInt32 t6) ∧ (t6 = 7))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `g` meets its contract: every call of `g` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem g₁₇_correct : g₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [g₁₇_fn, f₈_fn]) (.cons (.cons .nil f₈_body) g₁₇_body) (by simp)

/-- `let h i = ...`, with its contract. -/
def h₂₄_fn : RecFun where
  name := ⟨24, "h"⟩
  recursive := false
  x := ⟨19, "i"⟩
  body := (.letin ⟨20, "a"⟩ (.alloc 3 (.int 3) (.int 0)) (.letin ⟨21, "_"⟩ (.set (.var ⟨20, "a"⟩) (.int 0) (.int 0)) (.letin ⟨22, "_"⟩ (.set (.var ⟨20, "a"⟩) (.int 1) (.int 0)) (.letin ⟨23, "_"⟩ (.set (.var ⟨20, "a"⟩) (.int 2) (.int 0)) (.get (.var ⟨20, "a"⟩) (.var ⟨19, "i"⟩))))))
  ρ := [(⟨17, "g"⟩, g₁₇_fn.clos), (⟨8, "f"⟩, f₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (i₁₉ : Int), arg0 = .int i₁₉ ∧ (isSInt32 i₁₉) ∧ ((0 ≤ i₁₉) ∧ (i₁₉ ≤ 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₁₉ : Int) (result₂₅ : Int), arg0 = .int i₁₉ ∧ res = .int result₂₅ ∧ (isSInt32 result₂₅) ∧ (result₂₅ = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `h`. If the proof fails, write one by hand. -/
theorem h₂₄_body : h₂₄_fn.BodyOk .none [h₂₄_fn, g₁₇_fn, f₈_fn] := by
  intro va μ ⟨i₁₉, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨19, "i"⟩] [] []
    (fun result₂₅ : Int => (isSInt32 result₂₅) ∧ (result₂₅ = 0))
    [(⟨24, "h"⟩, none), (⟨17, "g"⟩, none), (⟨8, "f"⟩, none)] [none, none, none] [] []
    (.and (.ok .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.forallVal (.gives .init (.alloc (.int (.lit 3)) (.int (.lit 0))) (.tmp 0)) (.and (.ok (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.and (.ok (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 0)))) (.and (.ok (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 0)))) (.and (.ok (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 0)))) (.get (.tmp 0) (.int (.var ⟨19, "i"⟩)))) (.forallVal (.gives (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 0)))) (.get (.tmp 0) (.int (.var ⟨19, "i"⟩))) (.tmp 1)) (.and (.isInt (.tmp 1)) (.forallInt (.veq (.tmp 1) (.int (.tmp 2))) (.app 0 [(.int (.tmp 2))]))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro i₁₉ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((Outcome.isOk (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).1 = true) ∧ (∀ t0 : Value, ((allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).1 = .ok t0) → ((Outcome.isOk (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (0 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (0 : Int))).1 = true) ∧ ((Outcome.isOk (getV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (0 : Int))).2 t0 (Value.int i₁₉)) = true) ∧ (∀ t1 : Value, ((getV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (0 : Int))).2 t0 (Value.int i₁₉)) = .ok t1) → ((Value.isInt t1 = true) ∧ (∀ t2 : Int, (t1 = (Value.int t2)) → ((isSInt32 t2) ∧ (t2 = 0))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `h` meets its contract: every call of `h` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem h₂₄_correct : h₂₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [h₂₄_fn, g₁₇_fn, f₈_fn]) (.cons (.cons (.cons .nil f₈_body) g₁₇_body) h₂₄_body) (by simp)

/-- The contract of `h` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def h₂₄_ispec : Vc.IntSpec where
  pre := fun
    | [.int i₁₉] => (isSInt32 i₁₉) ∧ ((0 ≤ i₁₉) ∧ (i₁₉ ≤ 3))
    | _ => False
  post := fun
    | [.int i₁₉, .int result₂₅] => (isSInt32 result₂₅) ∧ (result₂₅ = 0)
    | _ => False

/-- `h₂₄_ispec` says what the contract of `h` says. -/
theorem h₂₄_link : h₂₄_ispec.Link h₂₄_fn.spec := by
  constructor
  · intro vs _ h
    simp only [h₂₄_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [h₂₄_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `g` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def g₁₇_ispec : Vc.IntSpec where
  pre := fun
    | [.int i₁₀] => (isSInt32 i₁₀) ∧ ((0 ≤ i₁₀) ∧ (i₁₀ < 3))
    | _ => False
  post := fun
    | [.int i₁₀, .int result₁₈] => (isSInt32 result₁₈) ∧ (result₁₈ = 7)
    | _ => False

/-- `g₁₇_ispec` says what the contract of `g` says. -/
theorem g₁₇_link : g₁₇_ispec.Link g₁₇_fn.spec := by
  constructor
  · intro vs _ h
    simp only [g₁₇_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [g₁₇_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `f` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def f₈_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
    | _ => False
  post := fun
    | [.int x₀, .int result₉] => (isSInt32 result₉) ∧ (result₉ = (1 + x₀))
    | _ => False

/-- `f₈_ispec` says what the contract of `f` says. -/
theorem f₈_link : f₈_ispec.Link f₈_fn.spec := by
  constructor
  · intro vs _ h
    simp only [f₈_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [f₈_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [h₂₄_fn, g₁₇_fn, f₈_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "f"⟩) (.int 1)) (.app (.var ⟨17, "g"⟩) (.int 2))) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨24, "h"⟩) (.int 0))) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨24, "h"⟩, h₂₄_fn.clos), (⟨17, "g"⟩, g₁₇_fn.clos), (⟨8, "f"⟩, f₈_fn.clos)] μ := by
  apply Vc.vc_top [(⟨24, "h"⟩, some 1), (⟨17, "g"⟩, some 1), (⟨8, "f"⟩, some 1)] [some h₂₄_ispec, some g₁₇_ispec, some f₈_ispec]
    (.and (.app 5 [(.int (.lit 1))]) (.forallInt (.app 6 [(.int (.lit 1)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.lit 2))]) (.forallInt (.app 4 [(.int (.lit 2)), (.int (.tmp 1))]) (.forallInt (.eq (.tmp 2) (.add (.tmp 0) (.tmp 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.and (.app 1 [(.int (.lit 0))]) (.forallInt (.app 2 [(.int (.lit 0)), (.int (.tmp 3))]) (.forallInt (.eq (.tmp 4) (.add (.tmp 2) (.tmp 3))) (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647))))))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨h₂₄_link, g₁₇_link, f₈_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isSInt32 (1 : Int)) ∧ ((0 ≤ (1 : Int)) ∧ ((1 : Int) < 100))) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ (t0 = (1 + (1 : Int)))) → (((isSInt32 (2 : Int)) ∧ ((0 ≤ (2 : Int)) ∧ ((2 : Int) < 3))) ∧ (∀ t1 : Int, ((isSInt32 t1) ∧ (t1 = 7)) → (∀ t2 : Int, (t2 = (t0 + t1)) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ (((isSInt32 (0 : Int)) ∧ ((0 ≤ (0 : Int)) ∧ ((0 : Int) ≤ 3))) ∧ (∀ t3 : Int, ((isSInt32 t3) ∧ (t3 = 0)) → (∀ t4 : Int, (t4 = (t2 + t3)) → (((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "f"⟩) (.int 1)) (.app (.var ⟨17, "g"⟩) (.int 2))) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨24, "h"⟩) (.int 0))) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨24, "h"⟩, h₂₄_fn.clos), (⟨17, "g"⟩, g₁₇_fn.clos), (⟨8, "f"⟩, f₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [h₂₄_fn, g₁₇_fn, f₈_fn]) (.cons (.cons (.cons .nil f₈_body) g₁₇_body) h₂₄_body) (top1_wp μ)
