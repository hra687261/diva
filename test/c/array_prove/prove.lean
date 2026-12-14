import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let f x = ...`, with its contract. -/
def f₁₅_fn : RecFun where
  name := ⟨15, "f"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letin ⟨8, "a"⟩ (.alloc 0 (.int 3) (.int 0)) (.letin ⟨9, "_"⟩ (.set (.var ⟨8, "a"⟩) (.int 0) (.int 1)) (.letin ⟨10, "_"⟩ (.set (.var ⟨8, "a"⟩) (.int 1) (.int 2)) (.letin ⟨11, "_"⟩ (.set (.var ⟨8, "a"⟩) (.int 2) (.int 3)) (.letin ⟨13, "_"⟩ (.letin ⟨12, "%i"⟩ (.int 1) (.set (.var ⟨8, "a"⟩) (.var ⟨12, "%i"⟩) (.var ⟨7, "x"⟩))) (.letin ⟨4, "%r"⟩ (.binop .add (.get (.var ⟨8, "a"⟩) (.int 0)) (.get (.var ⟨8, "a"⟩) (.int 1))) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ (isSInt32 x₇) ∧ ((0 ≤ x₇) ∧ (x₇ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (result₁₆ : Int), arg0 = .int x₇ ∧ res = .int result₁₆ ∧ (isSInt32 result₁₆) ∧ (result₁₆ = (1 + x₇))
      | _, _, _, _ => False }

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₁₅_body : f₁₅_fn.BodyOk .none [f₁₅_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [f₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₁₅_correct : f₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₁₅_fn]) (.cons .nil f₁₅_body) (by simp)

/-- `let g i = ...`, with its contract. -/
def g₂₁_fn : RecFun where
  name := ⟨21, "g"⟩
  recursive := false
  x := ⟨17, "i"⟩
  body := (.letin ⟨18, "a"⟩ (.alloc 1 (.int 3) (.int 0)) (.letin ⟨20, "_"⟩ (.letin ⟨19, "%i"⟩ (.var ⟨17, "i"⟩) (.set (.var ⟨18, "a"⟩) (.var ⟨19, "%i"⟩) (.int 7))) (.get (.var ⟨18, "a"⟩) (.var ⟨17, "i"⟩))))
  ρ := [(⟨15, "f"⟩, f₁₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (i₁₇ : Int), arg0 = .int i₁₇ ∧ (isSInt32 i₁₇) ∧ ((0 ≤ i₁₇) ∧ (i₁₇ < 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₁₇ : Int) (result₂₂ : Int), arg0 = .int i₁₇ ∧ res = .int result₂₂ ∧ (isSInt32 result₂₂) ∧ (result₂₂ = 7)
      | _, _, _, _ => False }

/-- The proof obligation of `g`. If the proof fails, write one by hand. -/
theorem g₂₁_body : g₂₁_fn.BodyOk .none [g₂₁_fn, f₁₅_fn] := by
  intro va μ ⟨i₁₇, hva, hpre⟩
  subst hva
  simp [g₂₁_fn, f₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `g` meets its contract: every call of `g` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem g₂₁_correct : g₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [g₂₁_fn, f₁₅_fn]) (.cons (.cons .nil f₁₅_body) g₂₁_body) (by simp)

/-- `let h i = ...`, with its contract. -/
def h₂₈_fn : RecFun where
  name := ⟨28, "h"⟩
  recursive := false
  x := ⟨23, "i"⟩
  body := (.letin ⟨24, "a"⟩ (.alloc 2 (.int 3) (.int 0)) (.letin ⟨25, "_"⟩ (.set (.var ⟨24, "a"⟩) (.int 0) (.int 0)) (.letin ⟨26, "_"⟩ (.set (.var ⟨24, "a"⟩) (.int 1) (.int 0)) (.letin ⟨27, "_"⟩ (.set (.var ⟨24, "a"⟩) (.int 2) (.int 0)) (.get (.var ⟨24, "a"⟩) (.var ⟨23, "i"⟩))))))
  ρ := [(⟨21, "g"⟩, g₂₁_fn.clos), (⟨15, "f"⟩, f₁₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (i₂₃ : Int), arg0 = .int i₂₃ ∧ (isSInt32 i₂₃) ∧ ((0 ≤ i₂₃) ∧ (i₂₃ ≤ 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₂₃ : Int) (result₂₉ : Int), arg0 = .int i₂₃ ∧ res = .int result₂₉ ∧ (isSInt32 result₂₉) ∧ (result₂₉ = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `h`. If the proof fails, write one by hand. -/
theorem h₂₈_body : h₂₈_fn.BodyOk .none [h₂₈_fn, g₂₁_fn, f₁₅_fn] := by
  intro va μ ⟨i₂₃, hva, hpre⟩
  subst hva
  simp [h₂₈_fn, g₂₁_fn, f₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `h` meets its contract: every call of `h` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem h₂₈_correct : h₂₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [h₂₈_fn, g₂₁_fn, f₁₅_fn]) (.cons (.cons (.cons .nil f₁₅_body) g₂₁_body) h₂₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [h₂₈_fn, g₂₁_fn, f₁₅_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨15, "f"⟩) (.int 1)) (.app (.var ⟨21, "g"⟩) (.int 2))) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨28, "h"⟩) (.int 0))) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨28, "h"⟩, h₂₈_fn.clos), (⟨21, "g"⟩, g₂₁_fn.clos), (⟨15, "f"⟩, f₁₅_fn.clos)] μ := by
  simp [h₂₈_fn, g₂₁_fn, f₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨15, "f"⟩) (.int 1)) (.app (.var ⟨21, "g"⟩) (.int 2))) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨28, "h"⟩) (.int 0))) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨28, "h"⟩, h₂₈_fn.clos), (⟨21, "g"⟩, g₂₁_fn.clos), (⟨15, "f"⟩, f₁₅_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [h₂₈_fn, g₂₁_fn, f₁₅_fn]) (.cons (.cons (.cons .nil f₁₅_body) g₂₁_body) h₂₈_body) (top1_wp μ)
