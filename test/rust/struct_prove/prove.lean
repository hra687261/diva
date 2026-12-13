import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let sum a = ...`, with its contract. -/
def sum₂₂_fn : RecFun where
  name := ⟨22, "sum"⟩
  recursive := false
  x := ⟨6, "a"⟩
  body := (.letin ⟨8, "p"⟩ (.ctor ⟨7, "%2"⟩ (.cons (.var ⟨6, "a"⟩) (.cons (.int 2) .nil))) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.ctorCase (.var ⟨8, "p"⟩) ⟨7, "%2"⟩ ⟨9, "%l"⟩ (.matchList (.var ⟨9, "%l"⟩) (.assert (.bool false)) ⟨10, "%h"⟩ ⟨11, "_"⟩ (.var ⟨10, "%h"⟩)) (.assert (.bool false))) (.ctorCase (.var ⟨8, "p"⟩) ⟨7, "%2"⟩ ⟨12, "%l"⟩ (.matchList (.var ⟨12, "%l"⟩) (.assert (.bool false)) ⟨13, "%h"⟩ ⟨14, "_"⟩ (.var ⟨13, "%h"⟩)) (.assert (.bool false)))) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.ctorCase (.var ⟨8, "p"⟩) ⟨7, "%2"⟩ ⟨16, "%l"⟩ (.matchList (.var ⟨16, "%l"⟩) (.assert (.bool false)) ⟨17, "_"⟩ ⟨18, "%t"⟩ (.matchList (.var ⟨18, "%t"⟩) (.assert (.bool false)) ⟨19, "%h"⟩ ⟨20, "_"⟩ (.var ⟨19, "%h"⟩))) (.assert (.bool false)))) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₆ : Int), arg0 = .int a₆ ∧ (isSInt32 a₆) ∧ ((a₆ > 0) ∧ (a₆ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₆ : Int) («%result₂₃» : Int), arg0 = .int a₆ ∧ res = .int «%result₂₃» ∧ (isSInt32 «%result₂₃») ∧ («%result₂₃» = ((2 * a₆) + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₂₂_body : sum₂₂_fn.BodyOk .none [sum₂₂_fn] := by
  intro va μ ⟨a₆, hva, hpre⟩
  subst hva
  simp [sum₂₂_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₂₂_correct : sum₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₂₂_fn]) (.cons .nil sum₂₂_body) (by simp)

/-- `let bump a = ...`, with its contract. -/
def bump₃₉_fn : RecFun where
  name := ⟨39, "bump"⟩
  recursive := false
  x := ⟨24, "a"⟩
  body := (.letin ⟨25, "q"⟩ (.ctor ⟨7, "%2"⟩ (.cons (.var ⟨24, "a"⟩) (.cons (.int 1) .nil))) (.letin ⟨35, "q"⟩ (.ctor ⟨7, "%2"⟩ (.cons (.letin ⟨4, "%r"⟩ (.binop .add (.ctorCase (.var ⟨25, "q"⟩) ⟨7, "%2"⟩ ⟨26, "%l"⟩ (.matchList (.var ⟨26, "%l"⟩) (.assert (.bool false)) ⟨27, "%h"⟩ ⟨28, "_"⟩ (.var ⟨27, "%h"⟩)) (.assert (.bool false))) (.int 1)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.cons (.ctorCase (.var ⟨25, "q"⟩) ⟨7, "%2"⟩ ⟨30, "%l"⟩ (.matchList (.var ⟨30, "%l"⟩) (.assert (.bool false)) ⟨31, "_"⟩ ⟨32, "%t"⟩ (.matchList (.var ⟨32, "%t"⟩) (.assert (.bool false)) ⟨33, "%h"⟩ ⟨34, "_"⟩ (.var ⟨33, "%h"⟩))) (.assert (.bool false))) .nil))) (.ctorCase (.var ⟨35, "q"⟩) ⟨7, "%2"⟩ ⟨36, "%l"⟩ (.matchList (.var ⟨36, "%l"⟩) (.assert (.bool false)) ⟨37, "%h"⟩ ⟨38, "_"⟩ (.var ⟨37, "%h"⟩)) (.assert (.bool false)))))
  ρ := [(⟨22, "sum"⟩, sum₂₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₂₄ : Int), arg0 = .int a₂₄ ∧ (isSInt32 a₂₄) ∧ ((a₂₄ > 0) ∧ (a₂₄ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₂₄ : Int) («%result₄₀» : Int), arg0 = .int a₂₄ ∧ res = .int «%result₄₀» ∧ (isSInt32 «%result₄₀») ∧ («%result₄₀» = (a₂₄ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₃₉_body : bump₃₉_fn.BodyOk .none [bump₃₉_fn, sum₂₂_fn] := by
  intro va μ ⟨a₂₄, hva, hpre⟩
  subst hva
  simp [bump₃₉_fn, sum₂₂_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₃₉_correct : bump₃₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump₃₉_fn, sum₂₂_fn]) (.cons (.cons .nil sum₂₂_body) bump₃₉_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((sum 10) + (bump 1)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [bump₃₉_fn, sum₂₂_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨22, "sum"⟩) (.int 10)) (.app (.var ⟨39, "bump"⟩) (.int 1))) (.letin ⟨41, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨39, "bump"⟩, bump₃₉_fn.clos), (⟨22, "sum"⟩, sum₂₂_fn.clos)] μ := by
  simp [bump₃₉_fn, sum₂₂_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((sum 10) + (bump 1)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨22, "sum"⟩) (.int 10)) (.app (.var ⟨39, "bump"⟩) (.int 1))) (.letin ⟨41, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨39, "bump"⟩, bump₃₉_fn.clos), (⟨22, "sum"⟩, sum₂₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [bump₃₉_fn, sum₂₂_fn]) (.cons (.cons .nil sum₂₂_body) bump₃₉_body) (top1_wp μ)
