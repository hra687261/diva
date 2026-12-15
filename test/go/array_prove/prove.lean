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
def g₂₂_fn : RecFun where
  name := ⟨22, "g"⟩
  recursive := false
  x := ⟨12, "i"⟩
  body := (.letin ⟨14, "s"⟩ (.letin ⟨13, "%n"⟩ (.int 3) (.record [(.alloc 1 (.var ⟨13, "%n"⟩) (.int 0)), (.int 0), (.var ⟨13, "%n"⟩), (.var ⟨13, "%n"⟩)])) (.letin ⟨15, "%s"⟩ (.var ⟨14, "s"⟩) (.letin ⟨16, "%i"⟩ (.var ⟨12, "i"⟩) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨16, "%i"⟩)) (.binop .lt (.var ⟨16, "%i"⟩) (.field (.var ⟨15, "%s"⟩) 2)) (.bool false))) (.letin ⟨18, "_"⟩ (.set (.field (.var ⟨15, "%s"⟩) 0) (.binop .add (.field (.var ⟨15, "%s"⟩) 1) (.var ⟨16, "%i"⟩)) (.int 7)) (.letin ⟨19, "%s"⟩ (.var ⟨14, "s"⟩) (.letin ⟨20, "%i"⟩ (.var ⟨12, "i"⟩) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨20, "%i"⟩)) (.binop .lt (.var ⟨20, "%i"⟩) (.field (.var ⟨19, "%s"⟩) 2)) (.bool false))) (.get (.field (.var ⟨19, "%s"⟩) 0) (.binop .add (.field (.var ⟨19, "%s"⟩) 1) (.var ⟨20, "%i"⟩)))))))))))
  ρ := [(⟨10, "f"⟩, f₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (i₁₂ : Int), arg0 = .int i₁₂ ∧ (isSInt64 i₁₂) ∧ ((0 ≤ i₁₂) ∧ (i₁₂ < 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₁₂ : Int) («%result₂₃» : Int), arg0 = .int i₁₂ ∧ res = .int «%result₂₃» ∧ (isSInt64 «%result₂₃») ∧ («%result₂₃» = 7)
      | _, _, _, _ => False }

/-- The proof obligation of `g`. If the proof fails, write one by hand. -/
theorem g₂₂_body : g₂₂_fn.BodyOk .none [g₂₂_fn, f₁₀_fn] := by
  intro va μ ⟨i₁₂, hva, hpre⟩
  subst hva
  simp [g₂₂_fn, f₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `g` meets its contract: every call of `g` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem g₂₂_correct : g₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [g₂₂_fn, f₁₀_fn]) (.cons (.cons .nil f₁₀_body) g₂₂_body) (by simp)

/-- `let h i = ...`, with its contract. -/
def h₃₃_fn : RecFun where
  name := ⟨33, "h"⟩
  recursive := false
  x := ⟨24, "i"⟩
  body := (.letin ⟨29, "s"⟩ (.letin ⟨25, "%a"⟩ (.alloc 2 (.int 3) (.int 0)) (.record [(.letin ⟨26, "_"⟩ (.set (.var ⟨25, "%a"⟩) (.int 0) (.int 0)) (.letin ⟨27, "_"⟩ (.set (.var ⟨25, "%a"⟩) (.int 1) (.int 0)) (.letin ⟨28, "_"⟩ (.set (.var ⟨25, "%a"⟩) (.int 2) (.int 0)) (.var ⟨25, "%a"⟩)))), (.int 0), (.int 3), (.int 3)])) (.letin ⟨30, "%s"⟩ (.var ⟨29, "s"⟩) (.letin ⟨31, "%i"⟩ (.var ⟨24, "i"⟩) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨31, "%i"⟩)) (.binop .lt (.var ⟨31, "%i"⟩) (.field (.var ⟨30, "%s"⟩) 2)) (.bool false))) (.get (.field (.var ⟨30, "%s"⟩) 0) (.binop .add (.field (.var ⟨30, "%s"⟩) 1) (.var ⟨31, "%i"⟩)))))))
  ρ := [(⟨22, "g"⟩, g₂₂_fn.clos), (⟨10, "f"⟩, f₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (i₂₄ : Int), arg0 = .int i₂₄ ∧ (isSInt64 i₂₄) ∧ ((0 ≤ i₂₄) ∧ (i₂₄ ≤ 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₂₄ : Int) («%result₃₄» : Int), arg0 = .int i₂₄ ∧ res = .int «%result₃₄» ∧ (isSInt64 «%result₃₄») ∧ («%result₃₄» = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `h`. If the proof fails, write one by hand. -/
theorem h₃₃_body : h₃₃_fn.BodyOk .none [h₃₃_fn, g₂₂_fn, f₁₀_fn] := by
  intro va μ ⟨i₂₄, hva, hpre⟩
  subst hva
  simp [h₃₃_fn, g₂₂_fn, f₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `h` meets its contract: every call of `h` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem h₃₃_correct : h₃₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [h₃₃_fn, g₂₂_fn, f₁₀_fn]) (.cons (.cons (.cons .nil f₁₀_body) g₂₂_body) h₃₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [h₃₃_fn, g₂₂_fn, f₁₀_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨10, "f"⟩) (.int 1)) (.app (.var ⟨22, "g"⟩) (.int 2))) (.letin ⟨35, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨33, "h"⟩) (.int 0))) (.letin ⟨36, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨33, "h"⟩, h₃₃_fn.clos), (⟨22, "g"⟩, g₂₂_fn.clos), (⟨10, "f"⟩, f₁₀_fn.clos)] μ := by
  simp [h₃₃_fn, g₂₂_fn, f₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨10, "f"⟩) (.int 1)) (.app (.var ⟨22, "g"⟩) (.int 2))) (.letin ⟨35, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨33, "h"⟩) (.int 0))) (.letin ⟨36, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨33, "h"⟩, h₃₃_fn.clos), (⟨22, "g"⟩, g₂₂_fn.clos), (⟨10, "f"⟩, f₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [h₃₃_fn, g₂₂_fn, f₁₀_fn]) (.cons (.cons (.cons .nil f₁₀_body) g₂₂_body) h₃₃_body) (top1_wp μ)
