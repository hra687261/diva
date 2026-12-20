import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let f x = ...`, with its contract. -/
def f₁₀_fn : RecFun where
  name := ⟨10, "f"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨5, "a"⟩ (.letin ⟨1, "%a"⟩ (.alloc 0 (.int 3) (.int 0)) (.letin ⟨2, "_"⟩ (.set (.var ⟨1, "%a"⟩) (.int 0) (.int 1)) (.letin ⟨3, "_"⟩ (.set (.var ⟨1, "%a"⟩) (.int 1) (.int 2)) (.letin ⟨4, "_"⟩ (.set (.var ⟨1, "%a"⟩) (.int 2) (.int 3)) (.var ⟨1, "%a"⟩))))) (.letin ⟨6, "%a"⟩ (.var ⟨5, "a"⟩) (.letin ⟨7, "%i"⟩ (.int 1) (.letin ⟨8, "_"⟩ (.set (.var ⟨6, "%a"⟩) (.var ⟨7, "%i"⟩) (.var ⟨0, "x"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.get (.var ⟨5, "a"⟩) (.int 0)) (.get (.var ⟨5, "a"⟩) (.int 1))) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt64 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) («%result₁₁» : Int), arg0 = .int x₀ ∧ res = .int «%result₁₁» ∧ (isSInt64 «%result₁₁») ∧ («%result₁₁» = (1 + x₀))
      | _, _, _, _ => False }

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₁₀_body : f₁₀_fn.BodyOk .none [f₁₀_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun «%result₁₁» : Int => (isSInt64 «%result₁₁») ∧ («%result₁₁» = (1 + x₀)))
    [(⟨10, "f"⟩, none)] [none] []
    (.and (.ok .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.allVal (.gives .init (.alloc (.int (.lit 3)) (.int (.lit 0))) (.tmp 0)) (.and (.ok (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.and (.ok (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.and (.ok (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.allTmp (.eq (.tmp 1) (.lit 1)) (.and (.ok (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.and (.ok (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.get (.tmp 0) (.int (.lit 0)))) (.allVal (.gives (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.get (.tmp 0) (.int (.lit 0))) (.tmp 2)) (.and (.ok (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.get (.tmp 0) (.int (.lit 1)))) (.allVal (.gives (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.get (.tmp 0) (.int (.lit 1))) (.tmp 3)) (.and (.isInt (.tmp 2)) (.allTmp (.veq (.tmp 2) (.int (.tmp 4))) (.and (.isInt (.tmp 3)) (.allTmp (.veq (.tmp 3) (.int (.tmp 5))) (.allTmp (.eq (.tmp 6) (.add (.tmp 4) (.tmp 5))) (.allTmp (.and (.imp (.le (.lit (-9223372036854775808)) (.tmp 6)) (.iff (.not (.eq (.tmp 7) (.lit 0))) (.le (.tmp 6) (.lit 9223372036854775807)))) (.imp (.not (.le (.lit (-9223372036854775808)) (.tmp 6))) (.iff (.not (.eq (.tmp 7) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 7) (.lit 0))) (.app 0 [(.int (.tmp 6))])))))))))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((Outcome.isOk (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).1 = true) ∧ (∀ t0 : Value, ((allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).1 = .ok t0) → ((Outcome.isOk (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).1 = true) ∧ (∀ t1 : Int, (t1 = (1 : Int)) → ((Outcome.isOk (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).1 = true) ∧ ((Outcome.isOk (getV (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).2 t0 (Value.int (0 : Int))) = true) ∧ (∀ t2 : Value, ((getV (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).2 t0 (Value.int (0 : Int))) = .ok t2) → ((Outcome.isOk (getV (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).2 t0 (Value.int (1 : Int))) = true) ∧ (∀ t3 : Value, ((getV (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).2 t0 (Value.int (1 : Int))) = .ok t3) → ((Value.isInt t2 = true) ∧ (∀ t4 : Int, (t2 = (Value.int t4)) → ((Value.isInt t3 = true) ∧ (∀ t5 : Int, (t3 = (Value.int t5)) → (∀ t6 : Int, (t6 = (t4 + t5)) → (∀ t7 : Int, ((((-9223372036854775808 : Int) ≤ t6) → ((¬ (t7 = (0 : Int))) ↔ (t6 ≤ (9223372036854775807 : Int)))) ∧ ((¬ ((-9223372036854775808 : Int) ≤ t6)) → ((¬ (t7 = (0 : Int))) ↔ False))) → ((¬ (t7 = (0 : Int))) ∧ ((isSInt64 t6) ∧ (t6 = (1 + x₀))))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₁₀_correct : f₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₁₀_fn]) (.cons .nil f₁₀_body) (by simp)

/-- `let g i = ...`, with its contract. -/
def g₂₄_fn : RecFun where
  name := ⟨24, "g"⟩
  recursive := false
  x := ⟨12, "i"⟩
  body := (.letin ⟨14, "s"⟩ (.letin ⟨13, "%n"⟩ (.int 3) (.record [(.alloc 1 (.var ⟨13, "%n"⟩) (.int 0)), (.int 0), (.var ⟨13, "%n"⟩), (.var ⟨13, "%n"⟩)])) (.letin ⟨15, "%s"⟩ (.var ⟨14, "s"⟩) (.letin ⟨16, "%i"⟩ (.var ⟨12, "i"⟩) (.letin ⟨17, "%l"⟩ (.field (.var ⟨15, "%s"⟩) 2) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨16, "%i"⟩)) (.binop .lt (.var ⟨16, "%i"⟩) (.var ⟨17, "%l"⟩)) (.bool false))) (.letin ⟨19, "_"⟩ (.set (.field (.var ⟨15, "%s"⟩) 0) (.binop .add (.field (.var ⟨15, "%s"⟩) 1) (.var ⟨16, "%i"⟩)) (.int 7)) (.letin ⟨20, "%s"⟩ (.var ⟨14, "s"⟩) (.letin ⟨21, "%i"⟩ (.var ⟨12, "i"⟩) (.letin ⟨22, "%l"⟩ (.field (.var ⟨20, "%s"⟩) 2) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨21, "%i"⟩)) (.binop .lt (.var ⟨21, "%i"⟩) (.var ⟨22, "%l"⟩)) (.bool false))) (.get (.field (.var ⟨20, "%s"⟩) 0) (.binop .add (.field (.var ⟨20, "%s"⟩) 1) (.var ⟨21, "%i"⟩)))))))))))))
  ρ := [(⟨10, "f"⟩, f₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (i₁₂ : Int), arg0 = .int i₁₂ ∧ (isSInt64 i₁₂) ∧ ((0 ≤ i₁₂) ∧ (i₁₂ < 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₁₂ : Int) («%result₂₅» : Int), arg0 = .int i₁₂ ∧ res = .int «%result₂₅» ∧ (isSInt64 «%result₂₅») ∧ («%result₂₅» = 7)
      | _, _, _, _ => False }

/-- The proof obligation of `g`. If the proof fails, write one by hand. -/
theorem g₂₄_body : g₂₄_fn.BodyOk .none [g₂₄_fn, f₁₀_fn] := by
  intro va μ ⟨i₁₂, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨12, "i"⟩] [] []
    (fun «%result₂₅» : Int => (isSInt64 «%result₂₅») ∧ («%result₂₅» = 7))
    [(⟨24, "g"⟩, none), (⟨10, "f"⟩, none)] [none, none] []
    (.allTmp (.eq (.tmp 0) (.lit 3)) (.and (.ok .init (.alloc (.int (.tmp 0)) (.int (.lit 0)))) (.allVal (.gives .init (.alloc (.int (.tmp 0)) (.int (.lit 0))) (.tmp 1)) (.allVal (.vgives (.record (.cons (.tmp 1) (.cons (.int (.lit 0)) (.cons (.int (.tmp 0)) (.cons (.int (.tmp 0)) .nil))))) (.tmp 2)) (.allTmp (.eq (.tmp 3) (.var ⟨12, "i"⟩)) (.and (.vok (.field 2 (.tmp 2))) (.allVal (.vgives (.field 2 (.tmp 2)) (.tmp 4)) (.and (.imp (.le (.lit 0) (.tmp 3)) (.isInt (.tmp 4))) (.allTmp (.imp (.le (.lit 0) (.tmp 3)) (.veq (.tmp 4) (.int (.tmp 5)))) (.allTmp (.and (.imp (.le (.lit 0) (.tmp 3)) (.iff (.not (.eq (.tmp 6) (.lit 0))) (.lt (.tmp 3) (.tmp 5)))) (.imp (.not (.le (.lit 0) (.tmp 3))) (.iff (.not (.eq (.tmp 6) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 6) (.lit 0))) (.and (.vok (.field 0 (.tmp 2))) (.allVal (.vgives (.field 0 (.tmp 2)) (.tmp 7)) (.and (.vok (.field 1 (.tmp 2))) (.allVal (.vgives (.field 1 (.tmp 2)) (.tmp 8)) (.and (.isInt (.tmp 8)) (.allTmp (.veq (.tmp 8) (.int (.tmp 9))) (.and (.ok (.after .init (.alloc (.int (.tmp 0)) (.int (.lit 0)))) (.set (.tmp 7) (.int (.add (.tmp 9) (.tmp 3))) (.int (.lit 7)))) (.allTmp (.eq (.tmp 10) (.var ⟨12, "i"⟩)) (.and (.vok (.field 2 (.tmp 2))) (.allVal (.vgives (.field 2 (.tmp 2)) (.tmp 11)) (.and (.imp (.le (.lit 0) (.tmp 10)) (.isInt (.tmp 11))) (.allTmp (.imp (.le (.lit 0) (.tmp 10)) (.veq (.tmp 11) (.int (.tmp 12)))) (.allTmp (.and (.imp (.le (.lit 0) (.tmp 10)) (.iff (.not (.eq (.tmp 13) (.lit 0))) (.lt (.tmp 10) (.tmp 12)))) (.imp (.not (.le (.lit 0) (.tmp 10))) (.iff (.not (.eq (.tmp 13) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 13) (.lit 0))) (.and (.vok (.field 0 (.tmp 2))) (.allVal (.vgives (.field 0 (.tmp 2)) (.tmp 14)) (.and (.vok (.field 1 (.tmp 2))) (.allVal (.vgives (.field 1 (.tmp 2)) (.tmp 15)) (.and (.isInt (.tmp 15)) (.allTmp (.veq (.tmp 15) (.int (.tmp 16))) (.and (.ok (.after (.after .init (.alloc (.int (.tmp 0)) (.int (.lit 0)))) (.set (.tmp 7) (.int (.add (.tmp 9) (.tmp 3))) (.int (.lit 7)))) (.get (.tmp 14) (.int (.add (.tmp 16) (.tmp 10))))) (.allVal (.gives (.after (.after .init (.alloc (.int (.tmp 0)) (.int (.lit 0)))) (.set (.tmp 7) (.int (.add (.tmp 9) (.tmp 3))) (.int (.lit 7)))) (.get (.tmp 14) (.int (.add (.tmp 16) (.tmp 10)))) (.tmp 17)) (.and (.isInt (.tmp 17)) (.allTmp (.veq (.tmp 17) (.int (.tmp 18))) (.app 0 [(.int (.tmp 18))]))))))))))))))))))))))))))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro i₁₂ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (3 : Int)) → ((Outcome.isOk (allocV μ (Value.int t0) (Value.int (0 : Int))).1 = true) ∧ (∀ t1 : Value, ((allocV μ (Value.int t0) (Value.int (0 : Int))).1 = .ok t1) → (∀ t2 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t1 (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int t0) (Value.cons (Value.int t0) Value.nil))))))) = .ok t2) → (∀ t3 : Int, (t3 = i₁₂) → ((Outcome.isOk (fieldV t2 2) = true) ∧ (∀ t4 : Value, ((fieldV t2 2) = .ok t4) → ((((0 : Int) ≤ t3) → (Value.isInt t4 = true)) ∧ (∀ t5 : Int, (((0 : Int) ≤ t3) → (t4 = (Value.int t5))) → (∀ t6 : Int, ((((0 : Int) ≤ t3) → ((¬ (t6 = (0 : Int))) ↔ (t3 < t5))) ∧ ((¬ ((0 : Int) ≤ t3)) → ((¬ (t6 = (0 : Int))) ↔ False))) → ((¬ (t6 = (0 : Int))) ∧ ((Outcome.isOk (fieldV t2 0) = true) ∧ (∀ t7 : Value, ((fieldV t2 0) = .ok t7) → ((Outcome.isOk (fieldV t2 1) = true) ∧ (∀ t8 : Value, ((fieldV t2 1) = .ok t8) → ((Value.isInt t8 = true) ∧ (∀ t9 : Int, (t8 = (Value.int t9)) → ((Outcome.isOk (setV (allocV μ (Value.int t0) (Value.int (0 : Int))).2 t7 (Value.int (t9 + t3)) (Value.int (7 : Int))).1 = true) ∧ (∀ t10 : Int, (t10 = i₁₂) → ((Outcome.isOk (fieldV t2 2) = true) ∧ (∀ t11 : Value, ((fieldV t2 2) = .ok t11) → ((((0 : Int) ≤ t10) → (Value.isInt t11 = true)) ∧ (∀ t12 : Int, (((0 : Int) ≤ t10) → (t11 = (Value.int t12))) → (∀ t13 : Int, ((((0 : Int) ≤ t10) → ((¬ (t13 = (0 : Int))) ↔ (t10 < t12))) ∧ ((¬ ((0 : Int) ≤ t10)) → ((¬ (t13 = (0 : Int))) ↔ False))) → ((¬ (t13 = (0 : Int))) ∧ ((Outcome.isOk (fieldV t2 0) = true) ∧ (∀ t14 : Value, ((fieldV t2 0) = .ok t14) → ((Outcome.isOk (fieldV t2 1) = true) ∧ (∀ t15 : Value, ((fieldV t2 1) = .ok t15) → ((Value.isInt t15 = true) ∧ (∀ t16 : Int, (t15 = (Value.int t16)) → ((Outcome.isOk (getV (setV (allocV μ (Value.int t0) (Value.int (0 : Int))).2 t7 (Value.int (t9 + t3)) (Value.int (7 : Int))).2 t14 (Value.int (t16 + t10))) = true) ∧ (∀ t17 : Value, ((getV (setV (allocV μ (Value.int t0) (Value.int (0 : Int))).2 t7 (Value.int (t9 + t3)) (Value.int (7 : Int))).2 t14 (Value.int (t16 + t10))) = .ok t17) → ((Value.isInt t17 = true) ∧ (∀ t18 : Int, (t17 = (Value.int t18)) → ((isSInt64 t18) ∧ (t18 = 7))))))))))))))))))))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `g` meets its contract: every call of `g` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem g₂₄_correct : g₂₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [g₂₄_fn, f₁₀_fn]) (.cons (.cons .nil f₁₀_body) g₂₄_body) (by simp)

/-- `let h i = ...`, with its contract. -/
def h₃₆_fn : RecFun where
  name := ⟨36, "h"⟩
  recursive := false
  x := ⟨26, "i"⟩
  body := (.letin ⟨31, "s"⟩ (.letin ⟨27, "%a"⟩ (.alloc 2 (.int 3) (.int 0)) (.record [(.letin ⟨28, "_"⟩ (.set (.var ⟨27, "%a"⟩) (.int 0) (.int 0)) (.letin ⟨29, "_"⟩ (.set (.var ⟨27, "%a"⟩) (.int 1) (.int 0)) (.letin ⟨30, "_"⟩ (.set (.var ⟨27, "%a"⟩) (.int 2) (.int 0)) (.var ⟨27, "%a"⟩)))), (.int 0), (.int 3), (.int 3)])) (.letin ⟨32, "%s"⟩ (.var ⟨31, "s"⟩) (.letin ⟨33, "%i"⟩ (.var ⟨26, "i"⟩) (.letin ⟨34, "%l"⟩ (.field (.var ⟨32, "%s"⟩) 2) (.letin ⟨35, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨33, "%i"⟩)) (.binop .lt (.var ⟨33, "%i"⟩) (.var ⟨34, "%l"⟩)) (.bool false))) (.get (.field (.var ⟨32, "%s"⟩) 0) (.binop .add (.field (.var ⟨32, "%s"⟩) 1) (.var ⟨33, "%i"⟩))))))))
  ρ := [(⟨24, "g"⟩, g₂₄_fn.clos), (⟨10, "f"⟩, f₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (i₂₆ : Int), arg0 = .int i₂₆ ∧ (isSInt64 i₂₆) ∧ ((0 ≤ i₂₆) ∧ (i₂₆ ≤ 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₂₆ : Int) («%result₃₇» : Int), arg0 = .int i₂₆ ∧ res = .int «%result₃₇» ∧ (isSInt64 «%result₃₇») ∧ («%result₃₇» = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `h`. If the proof fails, write one by hand. -/
theorem h₃₆_body : h₃₆_fn.BodyOk .none [h₃₆_fn, g₂₄_fn, f₁₀_fn] := by
  intro va μ ⟨i₂₆, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨26, "i"⟩] [] []
    (fun «%result₃₇» : Int => (isSInt64 «%result₃₇») ∧ («%result₃₇» = 0))
    [(⟨36, "h"⟩, none), (⟨24, "g"⟩, none), (⟨10, "f"⟩, none)] [none, none, none] []
    (.and (.ok .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.allVal (.gives .init (.alloc (.int (.lit 3)) (.int (.lit 0))) (.tmp 0)) (.and (.ok (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.and (.ok (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 0)))) (.and (.ok (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 0)))) (.allVal (.vgives (.record (.cons (.tmp 0) (.cons (.int (.lit 0)) (.cons (.int (.lit 3)) (.cons (.int (.lit 3)) .nil))))) (.tmp 1)) (.allTmp (.eq (.tmp 2) (.var ⟨26, "i"⟩)) (.and (.vok (.field 2 (.tmp 1))) (.allVal (.vgives (.field 2 (.tmp 1)) (.tmp 3)) (.and (.imp (.le (.lit 0) (.tmp 2)) (.isInt (.tmp 3))) (.allTmp (.imp (.le (.lit 0) (.tmp 2)) (.veq (.tmp 3) (.int (.tmp 4)))) (.allTmp (.and (.imp (.le (.lit 0) (.tmp 2)) (.iff (.not (.eq (.tmp 5) (.lit 0))) (.lt (.tmp 2) (.tmp 4)))) (.imp (.not (.le (.lit 0) (.tmp 2))) (.iff (.not (.eq (.tmp 5) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 5) (.lit 0))) (.and (.vok (.field 0 (.tmp 1))) (.allVal (.vgives (.field 0 (.tmp 1)) (.tmp 6)) (.and (.vok (.field 1 (.tmp 1))) (.allVal (.vgives (.field 1 (.tmp 1)) (.tmp 7)) (.and (.isInt (.tmp 7)) (.allTmp (.veq (.tmp 7) (.int (.tmp 8))) (.and (.ok (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 0)))) (.get (.tmp 6) (.int (.add (.tmp 8) (.tmp 2))))) (.allVal (.gives (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 0)))) (.get (.tmp 6) (.int (.add (.tmp 8) (.tmp 2)))) (.tmp 9)) (.and (.isInt (.tmp 9)) (.allTmp (.veq (.tmp 9) (.int (.tmp 10))) (.app 0 [(.int (.tmp 10))]))))))))))))))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro i₂₆ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((Outcome.isOk (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).1 = true) ∧ (∀ t0 : Value, ((allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).1 = .ok t0) → ((Outcome.isOk (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (0 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (0 : Int))).1 = true) ∧ (∀ t1 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (3 : Int)) (Value.cons (Value.int (3 : Int)) Value.nil))))))) = .ok t1) → (∀ t2 : Int, (t2 = i₂₆) → ((Outcome.isOk (fieldV t1 2) = true) ∧ (∀ t3 : Value, ((fieldV t1 2) = .ok t3) → ((((0 : Int) ≤ t2) → (Value.isInt t3 = true)) ∧ (∀ t4 : Int, (((0 : Int) ≤ t2) → (t3 = (Value.int t4))) → (∀ t5 : Int, ((((0 : Int) ≤ t2) → ((¬ (t5 = (0 : Int))) ↔ (t2 < t4))) ∧ ((¬ ((0 : Int) ≤ t2)) → ((¬ (t5 = (0 : Int))) ↔ False))) → ((¬ (t5 = (0 : Int))) ∧ ((Outcome.isOk (fieldV t1 0) = true) ∧ (∀ t6 : Value, ((fieldV t1 0) = .ok t6) → ((Outcome.isOk (fieldV t1 1) = true) ∧ (∀ t7 : Value, ((fieldV t1 1) = .ok t7) → ((Value.isInt t7 = true) ∧ (∀ t8 : Int, (t7 = (Value.int t8)) → ((Outcome.isOk (getV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (0 : Int))).2 t6 (Value.int (t8 + t2))) = true) ∧ (∀ t9 : Value, ((getV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (0 : Int))).2 t6 (Value.int (t8 + t2))) = .ok t9) → ((Value.isInt t9 = true) ∧ (∀ t10 : Int, (t9 = (Value.int t10)) → ((isSInt64 t10) ∧ (t10 = 0))))))))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `h` meets its contract: every call of `h` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem h₃₆_correct : h₃₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [h₃₆_fn, g₂₄_fn, f₁₀_fn]) (.cons (.cons (.cons .nil f₁₀_body) g₂₄_body) h₃₆_body) (by simp)

/-- The contract of `h` on integers and lists, for the calls in the proofs by `vc`. -/
def h₃₆_ispec : Vc.IntSpec where
  pre := fun
    | [.int i₂₆] => (isSInt64 i₂₆) ∧ ((0 ≤ i₂₆) ∧ (i₂₆ ≤ 3))
    | _ => False
  post := fun
    | [.int i₂₆, .int «%result₃₇»] => (isSInt64 «%result₃₇») ∧ («%result₃₇» = 0)
    | _ => False

/-- `h₃₆_ispec` says what the contract of `h` says. -/
theorem h₃₆_link : h₃₆_ispec.Link h₃₆_fn.spec := by
  constructor
  · intro vs _ h
    simp only [h₃₆_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [h₃₆_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `g` on integers and lists, for the calls in the proofs by `vc`. -/
def g₂₄_ispec : Vc.IntSpec where
  pre := fun
    | [.int i₁₂] => (isSInt64 i₁₂) ∧ ((0 ≤ i₁₂) ∧ (i₁₂ < 3))
    | _ => False
  post := fun
    | [.int i₁₂, .int «%result₂₅»] => (isSInt64 «%result₂₅») ∧ («%result₂₅» = 7)
    | _ => False

/-- `g₂₄_ispec` says what the contract of `g` says. -/
theorem g₂₄_link : g₂₄_ispec.Link g₂₄_fn.spec := by
  constructor
  · intro vs _ h
    simp only [g₂₄_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [g₂₄_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `f` on integers and lists, for the calls in the proofs by `vc`. -/
def f₁₀_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => (isSInt64 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
    | _ => False
  post := fun
    | [.int x₀, .int «%result₁₁»] => (isSInt64 «%result₁₁») ∧ («%result₁₁» = (1 + x₀))
    | _ => False

/-- `f₁₀_ispec` says what the contract of `f` says. -/
theorem f₁₀_link : f₁₀_ispec.Link f₁₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [f₁₀_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [f₁₀_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [h₃₆_fn, g₂₄_fn, f₁₀_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨10, "f"⟩) (.int 1)) (.app (.var ⟨24, "g"⟩) (.int 2))) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨36, "h"⟩) (.int 0))) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨36, "h"⟩, h₃₆_fn.clos), (⟨24, "g"⟩, g₂₄_fn.clos), (⟨10, "f"⟩, f₁₀_fn.clos)] μ := by
  apply Vc.vc_top [(⟨36, "h"⟩, some 1), (⟨24, "g"⟩, some 1), (⟨10, "f"⟩, some 1)] [some h₃₆_ispec, some g₂₄_ispec, some f₁₀_ispec]
    (.and (.app 5 [(.int (.lit 1))]) (.allTmp (.app 6 [(.int (.lit 1)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.lit 2))]) (.allTmp (.app 4 [(.int (.lit 2)), (.int (.tmp 1))]) (.allTmp (.eq (.tmp 2) (.add (.tmp 0) (.tmp 1))) (.allTmp (.and (.imp (.le (.lit (-9223372036854775808)) (.tmp 2)) (.iff (.not (.eq (.tmp 3) (.lit 0))) (.le (.tmp 2) (.lit 9223372036854775807)))) (.imp (.not (.le (.lit (-9223372036854775808)) (.tmp 2))) (.iff (.not (.eq (.tmp 3) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 3) (.lit 0))) (.and (.app 1 [(.int (.lit 0))]) (.allTmp (.app 2 [(.int (.lit 0)), (.int (.tmp 4))]) (.allTmp (.eq (.tmp 5) (.add (.tmp 2) (.tmp 4))) (.allTmp (.and (.imp (.le (.lit (-9223372036854775808)) (.tmp 5)) (.iff (.not (.eq (.tmp 6) (.lit 0))) (.le (.tmp 5) (.lit 9223372036854775807)))) (.imp (.not (.le (.lit (-9223372036854775808)) (.tmp 5))) (.iff (.not (.eq (.tmp 6) (.lit 0))) .ff))) (.not (.eq (.tmp 6) (.lit 0))))))))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨h₃₆_link, g₂₄_link, f₁₀_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isSInt64 (1 : Int)) ∧ ((0 ≤ (1 : Int)) ∧ ((1 : Int) < 100))) ∧ (∀ t0 : Int, ((isSInt64 t0) ∧ (t0 = (1 + (1 : Int)))) → (((isSInt64 (2 : Int)) ∧ ((0 ≤ (2 : Int)) ∧ ((2 : Int) < 3))) ∧ (∀ t1 : Int, ((isSInt64 t1) ∧ (t1 = 7)) → (∀ t2 : Int, (t2 = (t0 + t1)) → (∀ t3 : Int, ((((-9223372036854775808 : Int) ≤ t2) → ((¬ (t3 = (0 : Int))) ↔ (t2 ≤ (9223372036854775807 : Int)))) ∧ ((¬ ((-9223372036854775808 : Int) ≤ t2)) → ((¬ (t3 = (0 : Int))) ↔ False))) → ((¬ (t3 = (0 : Int))) ∧ (((isSInt64 (0 : Int)) ∧ ((0 ≤ (0 : Int)) ∧ ((0 : Int) ≤ 3))) ∧ (∀ t4 : Int, ((isSInt64 t4) ∧ (t4 = 0)) → (∀ t5 : Int, (t5 = (t2 + t4)) → (∀ t6 : Int, ((((-9223372036854775808 : Int) ≤ t5) → ((¬ (t6 = (0 : Int))) ↔ (t5 ≤ (9223372036854775807 : Int)))) ∧ ((¬ ((-9223372036854775808 : Int) ≤ t5)) → ((¬ (t6 = (0 : Int))) ↔ False))) → (¬ (t6 = (0 : Int))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨10, "f"⟩) (.int 1)) (.app (.var ⟨24, "g"⟩) (.int 2))) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨36, "h"⟩) (.int 0))) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨36, "h"⟩, h₃₆_fn.clos), (⟨24, "g"⟩, g₂₄_fn.clos), (⟨10, "f"⟩, f₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [h₃₆_fn, g₂₄_fn, f₁₀_fn]) (.cons (.cons (.cons .nil f₁₀_body) g₂₄_body) h₃₆_body) (top1_wp μ)
