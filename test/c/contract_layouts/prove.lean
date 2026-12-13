import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let line_comments y = ...`, with its contract. -/
def line_comments₈_fn : RecFun where
  name := ⟨8, "line_comments"⟩
  recursive := false
  x := ⟨6, "y"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 10) (.var ⟨6, "y"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (y₆ : Int), arg0 = .int y₆ ∧ (isSInt32 y₆) ∧ (y₆ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (y₆ : Int) (result₉ : Int), arg0 = .int y₆ ∧ res = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ = (10 / y₆))
      | _, _, _, _ => False }

/-- The proof obligation of `line_comments`. If the proof fails, write one by hand. -/
theorem line_comments₈_body : line_comments₈_fn.BodyOk .none [line_comments₈_fn] := by
  intro va μ ⟨y₆, hva, hpre⟩
  subst hva
  simp [line_comments₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `line_comments` meets its contract: every call of `line_comments` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem line_comments₈_correct : line_comments₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [line_comments₈_fn]) (.cons .nil line_comments₈_body) (by simp)

/-- `let comment_after z = ...`, with its contract. -/
def comment_after₁₂_fn : RecFun where
  name := ⟨12, "comment_after"⟩
  recursive := false
  x := ⟨10, "z"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 10) (.var ⟨10, "z"⟩)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨8, "line_comments"⟩, line_comments₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (z₁₀ : Int), arg0 = .int z₁₀ ∧ (isSInt32 z₁₀) ∧ (z₁₀ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (z₁₀ : Int) (result₁₃ : Int), arg0 = .int z₁₀ ∧ res = .int result₁₃ ∧ (isSInt32 result₁₃)
      | _, _, _, _ => False }

/-- The proof obligation of `comment_after`. If the proof fails, write one by hand. -/
theorem comment_after₁₂_body : comment_after₁₂_fn.BodyOk .none [comment_after₁₂_fn, line_comments₈_fn] := by
  intro va μ ⟨z₁₀, hva, hpre⟩
  subst hva
  simp [comment_after₁₂_fn, line_comments₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `comment_after` meets its contract: every call of `comment_after` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem comment_after₁₂_correct : comment_after₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [comment_after₁₂_fn, line_comments₈_fn]) (.cons (.cons .nil line_comments₈_body) comment_after₁₂_body) (by simp)

/-- `let on_prototype x = ...`, with its contract. -/
def on_prototype₁₆_fn : RecFun where
  name := ⟨16, "on_prototype"⟩
  recursive := false
  x := ⟨14, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 10) (.var ⟨14, "x"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨12, "comment_after"⟩, comment_after₁₂_fn.clos), (⟨8, "line_comments"⟩, line_comments₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₄ : Int), arg0 = .int x₁₄ ∧ (isSInt32 x₁₄) ∧ (x₁₄ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₄ : Int) (result₁₇ : Int), arg0 = .int x₁₄ ∧ res = .int result₁₇ ∧ (isSInt32 result₁₇)
      | _, _, _, _ => False }

/-- The proof obligation of `on_prototype`. If the proof fails, write one by hand. -/
theorem on_prototype₁₆_body : on_prototype₁₆_fn.BodyOk .none [on_prototype₁₆_fn, comment_after₁₂_fn, line_comments₈_fn] := by
  intro va μ ⟨x₁₄, hva, hpre⟩
  subst hva
  simp [on_prototype₁₆_fn, comment_after₁₂_fn, line_comments₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `on_prototype` meets its contract: every call of `on_prototype` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem on_prototype₁₆_correct : on_prototype₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [on_prototype₁₆_fn, comment_after₁₂_fn, line_comments₈_fn]) (.cons (.cons (.cons .nil line_comments₈_body) comment_after₁₂_body) on_prototype₁₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((on_prototype 0) + (line_comments 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (comment_after 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [on_prototype₁₆_fn, comment_after₁₂_fn, line_comments₈_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨16, "on_prototype"⟩) (.int 0)) (.app (.var ⟨8, "line_comments"⟩) (.int 0))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨12, "comment_after"⟩) (.int 0))) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨16, "on_prototype"⟩, on_prototype₁₆_fn.clos), (⟨12, "comment_after"⟩, comment_after₁₂_fn.clos), (⟨8, "line_comments"⟩, line_comments₈_fn.clos)] μ := by
  simp [on_prototype₁₆_fn, comment_after₁₂_fn, line_comments₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((on_prototype 0) + (line_comments 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (comment_after 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨16, "on_prototype"⟩) (.int 0)) (.app (.var ⟨8, "line_comments"⟩) (.int 0))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨12, "comment_after"⟩) (.int 0))) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨16, "on_prototype"⟩, on_prototype₁₆_fn.clos), (⟨12, "comment_after"⟩, comment_after₁₂_fn.clos), (⟨8, "line_comments"⟩, line_comments₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [on_prototype₁₆_fn, comment_after₁₂_fn, line_comments₈_fn]) (.cons (.cons (.cons .nil line_comments₈_body) comment_after₁₂_body) on_prototype₁₆_body) (top1_wp μ)
