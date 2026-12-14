import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let line_comments y = ...`, with its contract. -/
def line_comments₁₀_fn : RecFun where
  name := ⟨10, "line_comments"⟩
  recursive := false
  x := ⟨8, "y"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 10) (.var ⟨8, "y"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (y₈ : Int), arg0 = .int y₈ ∧ (isSInt32 y₈) ∧ (y₈ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (y₈ : Int) (result₁₁ : Int), arg0 = .int y₈ ∧ res = .int result₁₁ ∧ (isSInt32 result₁₁) ∧ (result₁₁ = (10 / y₈))
      | _, _, _, _ => False }

/-- The proof obligation of `line_comments`. If the proof fails, write one by hand. -/
theorem line_comments₁₀_body : line_comments₁₀_fn.BodyOk .none [line_comments₁₀_fn] := by
  intro va μ ⟨y₈, hva, hpre⟩
  subst hva
  simp [line_comments₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `line_comments` meets its contract: every call of `line_comments` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem line_comments₁₀_correct : line_comments₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [line_comments₁₀_fn]) (.cons .nil line_comments₁₀_body) (by simp)

/-- `let comment_after z = ...`, with its contract. -/
def comment_after₁₄_fn : RecFun where
  name := ⟨14, "comment_after"⟩
  recursive := false
  x := ⟨12, "z"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 10) (.var ⟨12, "z"⟩)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨10, "line_comments"⟩, line_comments₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (z₁₂ : Int), arg0 = .int z₁₂ ∧ (isSInt32 z₁₂) ∧ (z₁₂ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (z₁₂ : Int) (result₁₅ : Int), arg0 = .int z₁₂ ∧ res = .int result₁₅ ∧ (isSInt32 result₁₅)
      | _, _, _, _ => False }

/-- The proof obligation of `comment_after`. If the proof fails, write one by hand. -/
theorem comment_after₁₄_body : comment_after₁₄_fn.BodyOk .none [comment_after₁₄_fn, line_comments₁₀_fn] := by
  intro va μ ⟨z₁₂, hva, hpre⟩
  subst hva
  simp [comment_after₁₄_fn, line_comments₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `comment_after` meets its contract: every call of `comment_after` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem comment_after₁₄_correct : comment_after₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [comment_after₁₄_fn, line_comments₁₀_fn]) (.cons (.cons .nil line_comments₁₀_body) comment_after₁₄_body) (by simp)

/-- `let on_prototype x = ...`, with its contract. -/
def on_prototype₁₈_fn : RecFun where
  name := ⟨18, "on_prototype"⟩
  recursive := false
  x := ⟨16, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 10) (.var ⟨16, "x"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨14, "comment_after"⟩, comment_after₁₄_fn.clos), (⟨10, "line_comments"⟩, line_comments₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₆ : Int), arg0 = .int x₁₆ ∧ (isSInt32 x₁₆) ∧ (x₁₆ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₆ : Int) (result₁₉ : Int), arg0 = .int x₁₆ ∧ res = .int result₁₉ ∧ (isSInt32 result₁₉)
      | _, _, _, _ => False }

/-- The proof obligation of `on_prototype`. If the proof fails, write one by hand. -/
theorem on_prototype₁₈_body : on_prototype₁₈_fn.BodyOk .none [on_prototype₁₈_fn, comment_after₁₄_fn, line_comments₁₀_fn] := by
  intro va μ ⟨x₁₆, hva, hpre⟩
  subst hva
  simp [on_prototype₁₈_fn, comment_after₁₄_fn, line_comments₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `on_prototype` meets its contract: every call of `on_prototype` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem on_prototype₁₈_correct : on_prototype₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [on_prototype₁₈_fn, comment_after₁₄_fn, line_comments₁₀_fn]) (.cons (.cons (.cons .nil line_comments₁₀_body) comment_after₁₄_body) on_prototype₁₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((on_prototype 0) + (line_comments 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (comment_after 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [on_prototype₁₈_fn, comment_after₁₄_fn, line_comments₁₀_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨18, "on_prototype"⟩) (.int 0)) (.app (.var ⟨10, "line_comments"⟩) (.int 0))) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨14, "comment_after"⟩) (.int 0))) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨18, "on_prototype"⟩, on_prototype₁₈_fn.clos), (⟨14, "comment_after"⟩, comment_after₁₄_fn.clos), (⟨10, "line_comments"⟩, line_comments₁₀_fn.clos)] μ := by
  simp [on_prototype₁₈_fn, comment_after₁₄_fn, line_comments₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((on_prototype 0) + (line_comments 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (comment_after 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨18, "on_prototype"⟩) (.int 0)) (.app (.var ⟨10, "line_comments"⟩) (.int 0))) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨14, "comment_after"⟩) (.int 0))) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨18, "on_prototype"⟩, on_prototype₁₈_fn.clos), (⟨14, "comment_after"⟩, comment_after₁₄_fn.clos), (⟨10, "line_comments"⟩, line_comments₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [on_prototype₁₈_fn, comment_after₁₄_fn, line_comments₁₀_fn]) (.cons (.cons (.cons .nil line_comments₁₀_body) comment_after₁₄_body) on_prototype₁₈_body) (top1_wp μ)
