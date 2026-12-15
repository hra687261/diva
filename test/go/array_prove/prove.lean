import Diva.Verify.Wp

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
  simp [f₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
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
  simp [g₂₄_fn, f₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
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
  simp [h₃₆_fn, g₂₄_fn, f₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `h` meets its contract: every call of `h` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem h₃₆_correct : h₃₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [h₃₆_fn, g₂₄_fn, f₁₀_fn]) (.cons (.cons (.cons .nil f₁₀_body) g₂₄_body) h₃₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [h₃₆_fn, g₂₄_fn, f₁₀_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨10, "f"⟩) (.int 1)) (.app (.var ⟨24, "g"⟩) (.int 2))) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨36, "h"⟩) (.int 0))) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨36, "h"⟩, h₃₆_fn.clos), (⟨24, "g"⟩, g₂₄_fn.clos), (⟨10, "f"⟩, f₁₀_fn.clos)] μ := by
  simp [h₃₆_fn, g₂₄_fn, f₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨10, "f"⟩) (.int 1)) (.app (.var ⟨24, "g"⟩) (.int 2))) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨36, "h"⟩) (.int 0))) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨36, "h"⟩, h₃₆_fn.clos), (⟨24, "g"⟩, g₂₄_fn.clos), (⟨10, "f"⟩, f₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [h₃₆_fn, g₂₄_fn, f₁₀_fn]) (.cons (.cons (.cons .nil f₁₀_body) g₂₄_body) h₃₆_body) (top1_wp μ)
