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
  body := (.letin ⟨1, "a"⟩ (.alloc 0 (.int 3) (.int 0)) (.letin ⟨2, "_"⟩ (.set (.var ⟨1, "a"⟩) (.int 0) (.int 1)) (.letin ⟨3, "_"⟩ (.set (.var ⟨1, "a"⟩) (.int 1) (.int 2)) (.letin ⟨4, "_"⟩ (.set (.var ⟨1, "a"⟩) (.int 2) (.int 3)) (.letin ⟨6, "_"⟩ (.letin ⟨5, "%i"⟩ (.int 1) (.set (.var ⟨1, "a"⟩) (.var ⟨5, "%i"⟩) (.var ⟨0, "x"⟩))) (.letin ⟨-5, "%r"⟩ (.binop .add (.get (.var ⟨1, "a"⟩) (.int 0)) (.get (.var ⟨1, "a"⟩) (.int 1))) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))))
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
def g₁₄_fn : RecFun where
  name := ⟨14, "g"⟩
  recursive := false
  x := ⟨10, "i"⟩
  body := (.letin ⟨11, "a"⟩ (.alloc 1 (.int 3) (.int 0)) (.letin ⟨13, "_"⟩ (.letin ⟨12, "%i"⟩ (.var ⟨10, "i"⟩) (.set (.var ⟨11, "a"⟩) (.var ⟨12, "%i"⟩) (.int 7))) (.get (.var ⟨11, "a"⟩) (.var ⟨10, "i"⟩))))
  ρ := [(⟨8, "f"⟩, f₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (i₁₀ : Int), arg0 = .int i₁₀ ∧ (isSInt32 i₁₀) ∧ ((0 ≤ i₁₀) ∧ (i₁₀ < 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₁₀ : Int) (result₁₅ : Int), arg0 = .int i₁₀ ∧ res = .int result₁₅ ∧ (isSInt32 result₁₅) ∧ (result₁₅ = 7)
      | _, _, _, _ => False }

/-- The proof obligation of `g`. If the proof fails, write one by hand. -/
theorem g₁₄_body : g₁₄_fn.BodyOk .none [g₁₄_fn, f₈_fn] := by
  intro va μ ⟨i₁₀, hva, hpre⟩
  subst hva
  simp [g₁₄_fn, f₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `g` meets its contract: every call of `g` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem g₁₄_correct : g₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [g₁₄_fn, f₈_fn]) (.cons (.cons .nil f₈_body) g₁₄_body) (by simp)

/-- `let h i = ...`, with its contract. -/
def h₂₁_fn : RecFun where
  name := ⟨21, "h"⟩
  recursive := false
  x := ⟨16, "i"⟩
  body := (.letin ⟨17, "a"⟩ (.alloc 2 (.int 3) (.int 0)) (.letin ⟨18, "_"⟩ (.set (.var ⟨17, "a"⟩) (.int 0) (.int 0)) (.letin ⟨19, "_"⟩ (.set (.var ⟨17, "a"⟩) (.int 1) (.int 0)) (.letin ⟨20, "_"⟩ (.set (.var ⟨17, "a"⟩) (.int 2) (.int 0)) (.get (.var ⟨17, "a"⟩) (.var ⟨16, "i"⟩))))))
  ρ := [(⟨14, "g"⟩, g₁₄_fn.clos), (⟨8, "f"⟩, f₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (i₁₆ : Int), arg0 = .int i₁₆ ∧ (isSInt32 i₁₆) ∧ ((0 ≤ i₁₆) ∧ (i₁₆ ≤ 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₁₆ : Int) (result₂₂ : Int), arg0 = .int i₁₆ ∧ res = .int result₂₂ ∧ (isSInt32 result₂₂) ∧ (result₂₂ = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `h`. If the proof fails, write one by hand. -/
theorem h₂₁_body : h₂₁_fn.BodyOk .none [h₂₁_fn, g₁₄_fn, f₈_fn] := by
  intro va μ ⟨i₁₆, hva, hpre⟩
  subst hva
  simp [h₂₁_fn, g₁₄_fn, f₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `h` meets its contract: every call of `h` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem h₂₁_correct : h₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [h₂₁_fn, g₁₄_fn, f₈_fn]) (.cons (.cons (.cons .nil f₈_body) g₁₄_body) h₂₁_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [h₂₁_fn, g₁₄_fn, f₈_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "f"⟩) (.int 1)) (.app (.var ⟨14, "g"⟩) (.int 2))) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨21, "h"⟩) (.int 0))) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨21, "h"⟩, h₂₁_fn.clos), (⟨14, "g"⟩, g₁₄_fn.clos), (⟨8, "f"⟩, f₈_fn.clos)] μ := by
  simp [h₂₁_fn, g₁₄_fn, f₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "f"⟩) (.int 1)) (.app (.var ⟨14, "g"⟩) (.int 2))) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨21, "h"⟩) (.int 0))) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨21, "h"⟩, h₂₁_fn.clos), (⟨14, "g"⟩, g₁₄_fn.clos), (⟨8, "f"⟩, f₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [h₂₁_fn, g₁₄_fn, f₈_fn]) (.cons (.cons (.cons .nil f₈_body) g₁₄_body) h₂₁_body) (top1_wp μ)
