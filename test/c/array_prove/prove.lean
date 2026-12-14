import Diva.Verify.Wp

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
  simp [f₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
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
  simp [g₁₇_fn, f₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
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
  simp [h₂₄_fn, g₁₇_fn, f₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `h` meets its contract: every call of `h` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem h₂₄_correct : h₂₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [h₂₄_fn, g₁₇_fn, f₈_fn]) (.cons (.cons (.cons .nil f₈_body) g₁₇_body) h₂₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [h₂₄_fn, g₁₇_fn, f₈_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "f"⟩) (.int 1)) (.app (.var ⟨17, "g"⟩) (.int 2))) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨24, "h"⟩) (.int 0))) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨24, "h"⟩, h₂₄_fn.clos), (⟨17, "g"⟩, g₁₇_fn.clos), (⟨8, "f"⟩, f₈_fn.clos)] μ := by
  simp [h₂₄_fn, g₁₇_fn, f₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "f"⟩) (.int 1)) (.app (.var ⟨17, "g"⟩) (.int 2))) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨24, "h"⟩) (.int 0))) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨24, "h"⟩, h₂₄_fn.clos), (⟨17, "g"⟩, g₁₇_fn.clos), (⟨8, "f"⟩, f₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [h₂₄_fn, g₁₇_fn, f₈_fn]) (.cons (.cons (.cons .nil f₈_body) g₁₇_body) h₂₄_body) (top1_wp μ)
