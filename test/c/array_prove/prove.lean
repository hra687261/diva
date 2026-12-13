import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let f x = ...`, with its contract. -/
def f₁₄_fn : RecFun where
  name := ⟨14, "f"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.letin ⟨7, "a"⟩ (.alloc 0 (.int 3) (.int 0)) (.letin ⟨8, "_"⟩ (.set (.var ⟨7, "a"⟩) (.int 0) (.int 1)) (.letin ⟨9, "_"⟩ (.set (.var ⟨7, "a"⟩) (.int 1) (.int 2)) (.letin ⟨10, "_"⟩ (.set (.var ⟨7, "a"⟩) (.int 2) (.int 3)) (.letin ⟨12, "_"⟩ (.letin ⟨11, "%i"⟩ (.int 1) (.set (.var ⟨7, "a"⟩) (.var ⟨11, "%i"⟩) (.var ⟨6, "x"⟩))) (.letin ⟨4, "%r"⟩ (.binop .add (.get (.var ⟨7, "a"⟩) (.int 0)) (.get (.var ⟨7, "a"⟩) (.int 1))) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ (isSInt32 x₆) ∧ ((0 ≤ x₆) ∧ (x₆ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (result₁₅ : Int), arg0 = .int x₆ ∧ res = .int result₁₅ ∧ (isSInt32 result₁₅) ∧ (result₁₅ = (1 + x₆))
      | _, _, _, _ => False }

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₁₄_body : f₁₄_fn.BodyOk .none [f₁₄_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [f₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₁₄_correct : f₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₁₄_fn]) (.cons .nil f₁₄_body) (by simp)

/-- `let g i = ...`, with its contract. -/
def g₂₀_fn : RecFun where
  name := ⟨20, "g"⟩
  recursive := false
  x := ⟨16, "i"⟩
  body := (.letin ⟨17, "a"⟩ (.alloc 1 (.int 3) (.int 0)) (.letin ⟨19, "_"⟩ (.letin ⟨18, "%i"⟩ (.var ⟨16, "i"⟩) (.set (.var ⟨17, "a"⟩) (.var ⟨18, "%i"⟩) (.int 7))) (.get (.var ⟨17, "a"⟩) (.var ⟨16, "i"⟩))))
  ρ := [(⟨14, "f"⟩, f₁₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (i₁₆ : Int), arg0 = .int i₁₆ ∧ (isSInt32 i₁₆) ∧ ((0 ≤ i₁₆) ∧ (i₁₆ < 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₁₆ : Int) (result₂₁ : Int), arg0 = .int i₁₆ ∧ res = .int result₂₁ ∧ (isSInt32 result₂₁) ∧ (result₂₁ = 7)
      | _, _, _, _ => False }

/-- The proof obligation of `g`. If the proof fails, write one by hand. -/
theorem g₂₀_body : g₂₀_fn.BodyOk .none [g₂₀_fn, f₁₄_fn] := by
  intro va μ ⟨i₁₆, hva, hpre⟩
  subst hva
  simp [g₂₀_fn, f₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `g` meets its contract: every call of `g` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem g₂₀_correct : g₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [g₂₀_fn, f₁₄_fn]) (.cons (.cons .nil f₁₄_body) g₂₀_body) (by simp)

/-- `let h i = ...`, with its contract. -/
def h₂₇_fn : RecFun where
  name := ⟨27, "h"⟩
  recursive := false
  x := ⟨22, "i"⟩
  body := (.letin ⟨23, "a"⟩ (.alloc 2 (.int 3) (.int 0)) (.letin ⟨24, "_"⟩ (.set (.var ⟨23, "a"⟩) (.int 0) (.int 0)) (.letin ⟨25, "_"⟩ (.set (.var ⟨23, "a"⟩) (.int 1) (.int 0)) (.letin ⟨26, "_"⟩ (.set (.var ⟨23, "a"⟩) (.int 2) (.int 0)) (.get (.var ⟨23, "a"⟩) (.var ⟨22, "i"⟩))))))
  ρ := [(⟨20, "g"⟩, g₂₀_fn.clos), (⟨14, "f"⟩, f₁₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (i₂₂ : Int), arg0 = .int i₂₂ ∧ (isSInt32 i₂₂) ∧ ((0 ≤ i₂₂) ∧ (i₂₂ ≤ 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₂₂ : Int) (result₂₈ : Int), arg0 = .int i₂₂ ∧ res = .int result₂₈ ∧ (isSInt32 result₂₈) ∧ (result₂₈ = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `h`. If the proof fails, write one by hand. -/
theorem h₂₇_body : h₂₇_fn.BodyOk .none [h₂₇_fn, g₂₀_fn, f₁₄_fn] := by
  intro va μ ⟨i₂₂, hva, hpre⟩
  subst hva
  simp [h₂₇_fn, g₂₀_fn, f₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `h` meets its contract: every call of `h` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem h₂₇_correct : h₂₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [h₂₇_fn, g₂₀_fn, f₁₄_fn]) (.cons (.cons (.cons .nil f₁₄_body) g₂₀_body) h₂₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [h₂₇_fn, g₂₀_fn, f₁₄_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨14, "f"⟩) (.int 1)) (.app (.var ⟨20, "g"⟩) (.int 2))) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨27, "h"⟩) (.int 0))) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨27, "h"⟩, h₂₇_fn.clos), (⟨20, "g"⟩, g₂₀_fn.clos), (⟨14, "f"⟩, f₁₄_fn.clos)] μ := by
  simp [h₂₇_fn, g₂₀_fn, f₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨14, "f"⟩) (.int 1)) (.app (.var ⟨20, "g"⟩) (.int 2))) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨27, "h"⟩) (.int 0))) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨27, "h"⟩, h₂₇_fn.clos), (⟨20, "g"⟩, g₂₀_fn.clos), (⟨14, "f"⟩, f₁₄_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [h₂₇_fn, g₂₀_fn, f₁₄_fn]) (.cons (.cons (.cons .nil f₁₄_body) g₂₀_body) h₂₇_body) (top1_wp μ)
