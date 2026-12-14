import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let line_comments y = ...`, with its contract. -/
def line_comments₉_fn : RecFun where
  name := ⟨9, "line_comments"⟩
  recursive := false
  x := ⟨7, "y"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 10) (.var ⟨7, "y"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (y₇ : Int), arg0 = .int y₇ ∧ (isSInt32 y₇) ∧ (y₇ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (y₇ : Int) (result₁₀ : Int), arg0 = .int y₇ ∧ res = .int result₁₀ ∧ (isSInt32 result₁₀) ∧ (result₁₀ = (10 / y₇))
      | _, _, _, _ => False }

/-- The proof obligation of `line_comments`. If the proof fails, write one by hand. -/
theorem line_comments₉_body : line_comments₉_fn.BodyOk .none [line_comments₉_fn] := by
  intro va μ ⟨y₇, hva, hpre⟩
  subst hva
  simp [line_comments₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `line_comments` meets its contract: every call of `line_comments` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem line_comments₉_correct : line_comments₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [line_comments₉_fn]) (.cons .nil line_comments₉_body) (by simp)

/-- `let comment_after z = ...`, with its contract. -/
def comment_after₁₃_fn : RecFun where
  name := ⟨13, "comment_after"⟩
  recursive := false
  x := ⟨11, "z"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 10) (.var ⟨11, "z"⟩)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨9, "line_comments"⟩, line_comments₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (z₁₁ : Int), arg0 = .int z₁₁ ∧ (isSInt32 z₁₁) ∧ (z₁₁ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (z₁₁ : Int) (result₁₄ : Int), arg0 = .int z₁₁ ∧ res = .int result₁₄ ∧ (isSInt32 result₁₄)
      | _, _, _, _ => False }

/-- The proof obligation of `comment_after`. If the proof fails, write one by hand. -/
theorem comment_after₁₃_body : comment_after₁₃_fn.BodyOk .none [comment_after₁₃_fn, line_comments₉_fn] := by
  intro va μ ⟨z₁₁, hva, hpre⟩
  subst hva
  simp [comment_after₁₃_fn, line_comments₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `comment_after` meets its contract: every call of `comment_after` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem comment_after₁₃_correct : comment_after₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [comment_after₁₃_fn, line_comments₉_fn]) (.cons (.cons .nil line_comments₉_body) comment_after₁₃_body) (by simp)

/-- `let on_prototype x = ...`, with its contract. -/
def on_prototype₁₇_fn : RecFun where
  name := ⟨17, "on_prototype"⟩
  recursive := false
  x := ⟨15, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 10) (.var ⟨15, "x"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨13, "comment_after"⟩, comment_after₁₃_fn.clos), (⟨9, "line_comments"⟩, line_comments₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₅ : Int), arg0 = .int x₁₅ ∧ (isSInt32 x₁₅) ∧ (x₁₅ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₅ : Int) (result₁₈ : Int), arg0 = .int x₁₅ ∧ res = .int result₁₈ ∧ (isSInt32 result₁₈)
      | _, _, _, _ => False }

/-- The proof obligation of `on_prototype`. If the proof fails, write one by hand. -/
theorem on_prototype₁₇_body : on_prototype₁₇_fn.BodyOk .none [on_prototype₁₇_fn, comment_after₁₃_fn, line_comments₉_fn] := by
  intro va μ ⟨x₁₅, hva, hpre⟩
  subst hva
  simp [on_prototype₁₇_fn, comment_after₁₃_fn, line_comments₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `on_prototype` meets its contract: every call of `on_prototype` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem on_prototype₁₇_correct : on_prototype₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [on_prototype₁₇_fn, comment_after₁₃_fn, line_comments₉_fn]) (.cons (.cons (.cons .nil line_comments₉_body) comment_after₁₃_body) on_prototype₁₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((on_prototype 0) + (line_comments 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (comment_after 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [on_prototype₁₇_fn, comment_after₁₃_fn, line_comments₉_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨17, "on_prototype"⟩) (.int 0)) (.app (.var ⟨9, "line_comments"⟩) (.int 0))) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨13, "comment_after"⟩) (.int 0))) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨17, "on_prototype"⟩, on_prototype₁₇_fn.clos), (⟨13, "comment_after"⟩, comment_after₁₃_fn.clos), (⟨9, "line_comments"⟩, line_comments₉_fn.clos)] μ := by
  simp [on_prototype₁₇_fn, comment_after₁₃_fn, line_comments₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((on_prototype 0) + (line_comments 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (comment_after 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨17, "on_prototype"⟩) (.int 0)) (.app (.var ⟨9, "line_comments"⟩) (.int 0))) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨13, "comment_after"⟩) (.int 0))) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨17, "on_prototype"⟩, on_prototype₁₇_fn.clos), (⟨13, "comment_after"⟩, comment_after₁₃_fn.clos), (⟨9, "line_comments"⟩, line_comments₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [on_prototype₁₇_fn, comment_after₁₃_fn, line_comments₉_fn]) (.cons (.cons (.cons .nil line_comments₉_body) comment_after₁₃_body) on_prototype₁₇_body) (top1_wp μ)
