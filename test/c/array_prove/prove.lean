import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let f x = ...`, with its contract. -/
def f₁₆_fn : RecFun where
  name := ⟨16, "f"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨9, "a"⟩ (.alloc 0 (.int 3) (.int 0)) (.letin ⟨10, "_"⟩ (.set (.var ⟨9, "a"⟩) (.int 0) (.int 1)) (.letin ⟨11, "_"⟩ (.set (.var ⟨9, "a"⟩) (.int 1) (.int 2)) (.letin ⟨12, "_"⟩ (.set (.var ⟨9, "a"⟩) (.int 2) (.int 3)) (.letin ⟨14, "_"⟩ (.letin ⟨13, "%i"⟩ (.int 1) (.set (.var ⟨9, "a"⟩) (.var ⟨13, "%i"⟩) (.var ⟨8, "x"⟩))) (.letin ⟨4, "%r"⟩ (.binop .add (.get (.var ⟨9, "a"⟩) (.int 0)) (.get (.var ⟨9, "a"⟩) (.int 1))) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (isSInt32 x₈) ∧ ((0 ≤ x₈) ∧ (x₈ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (result₁₇ : Int), arg0 = .int x₈ ∧ res = .int result₁₇ ∧ (isSInt32 result₁₇) ∧ (result₁₇ = (1 + x₈))
      | _, _, _, _ => False }

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₁₆_body : f₁₆_fn.BodyOk .none [f₁₆_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [f₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₁₆_correct : f₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₁₆_fn]) (.cons .nil f₁₆_body) (by simp)

/-- `let g i = ...`, with its contract. -/
def g₂₂_fn : RecFun where
  name := ⟨22, "g"⟩
  recursive := false
  x := ⟨18, "i"⟩
  body := (.letin ⟨19, "a"⟩ (.alloc 1 (.int 3) (.int 0)) (.letin ⟨21, "_"⟩ (.letin ⟨20, "%i"⟩ (.var ⟨18, "i"⟩) (.set (.var ⟨19, "a"⟩) (.var ⟨20, "%i"⟩) (.int 7))) (.get (.var ⟨19, "a"⟩) (.var ⟨18, "i"⟩))))
  ρ := [(⟨16, "f"⟩, f₁₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (i₁₈ : Int), arg0 = .int i₁₈ ∧ (isSInt32 i₁₈) ∧ ((0 ≤ i₁₈) ∧ (i₁₈ < 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₁₈ : Int) (result₂₃ : Int), arg0 = .int i₁₈ ∧ res = .int result₂₃ ∧ (isSInt32 result₂₃) ∧ (result₂₃ = 7)
      | _, _, _, _ => False }

/-- The proof obligation of `g`. If the proof fails, write one by hand. -/
theorem g₂₂_body : g₂₂_fn.BodyOk .none [g₂₂_fn, f₁₆_fn] := by
  intro va μ ⟨i₁₈, hva, hpre⟩
  subst hva
  simp [g₂₂_fn, f₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `g` meets its contract: every call of `g` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem g₂₂_correct : g₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [g₂₂_fn, f₁₆_fn]) (.cons (.cons .nil f₁₆_body) g₂₂_body) (by simp)

/-- `let h i = ...`, with its contract. -/
def h₂₉_fn : RecFun where
  name := ⟨29, "h"⟩
  recursive := false
  x := ⟨24, "i"⟩
  body := (.letin ⟨25, "a"⟩ (.alloc 2 (.int 3) (.int 0)) (.letin ⟨26, "_"⟩ (.set (.var ⟨25, "a"⟩) (.int 0) (.int 0)) (.letin ⟨27, "_"⟩ (.set (.var ⟨25, "a"⟩) (.int 1) (.int 0)) (.letin ⟨28, "_"⟩ (.set (.var ⟨25, "a"⟩) (.int 2) (.int 0)) (.get (.var ⟨25, "a"⟩) (.var ⟨24, "i"⟩))))))
  ρ := [(⟨22, "g"⟩, g₂₂_fn.clos), (⟨16, "f"⟩, f₁₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (i₂₄ : Int), arg0 = .int i₂₄ ∧ (isSInt32 i₂₄) ∧ ((0 ≤ i₂₄) ∧ (i₂₄ ≤ 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₂₄ : Int) (result₃₀ : Int), arg0 = .int i₂₄ ∧ res = .int result₃₀ ∧ (isSInt32 result₃₀) ∧ (result₃₀ = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `h`. If the proof fails, write one by hand. -/
theorem h₂₉_body : h₂₉_fn.BodyOk .none [h₂₉_fn, g₂₂_fn, f₁₆_fn] := by
  intro va μ ⟨i₂₄, hva, hpre⟩
  subst hva
  simp [h₂₉_fn, g₂₂_fn, f₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `h` meets its contract: every call of `h` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem h₂₉_correct : h₂₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [h₂₉_fn, g₂₂_fn, f₁₆_fn]) (.cons (.cons (.cons .nil f₁₆_body) g₂₂_body) h₂₉_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [h₂₉_fn, g₂₂_fn, f₁₆_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨16, "f"⟩) (.int 1)) (.app (.var ⟨22, "g"⟩) (.int 2))) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨29, "h"⟩) (.int 0))) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨29, "h"⟩, h₂₉_fn.clos), (⟨22, "g"⟩, g₂₂_fn.clos), (⟨16, "f"⟩, f₁₆_fn.clos)] μ := by
  simp [h₂₉_fn, g₂₂_fn, f₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨16, "f"⟩) (.int 1)) (.app (.var ⟨22, "g"⟩) (.int 2))) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨29, "h"⟩) (.int 0))) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨29, "h"⟩, h₂₉_fn.clos), (⟨22, "g"⟩, g₂₂_fn.clos), (⟨16, "f"⟩, f₁₆_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [h₂₉_fn, g₂₂_fn, f₁₆_fn]) (.cons (.cons (.cons .nil f₁₆_body) g₂₂_body) h₂₉_body) (top1_wp μ)
