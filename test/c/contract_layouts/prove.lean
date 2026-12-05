import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let line_comments y = ...`, with its contract. -/
def line_comments_fn : RecFun where
  name := "line_comments"
  f := none
  x := "y"
  body := (.letin "%r" (.binop .div (.int 10) (.var "y")) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (y : Int), arg₀ = .int y ∧ (isSInt32 y) ∧ (y > 0)
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (y : Int) (result : Int), arg₀ = .int y ∧ res₀ = .int result ∧ (isSInt32 result) ∧ (result = (10 / y))
      | _, _, _, _ => False }

/-- The proof obligation of `line_comments`. If the proof fails, write one by hand. -/
theorem line_comments_body : line_comments_fn.BodyOk .none [] := by
  intro va μ ⟨y, hva, hpre⟩
  subst hva
  simp [line_comments_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `line_comments` meets its contract: every call of `line_comments` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem line_comments_correct : line_comments_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, line_comments_body⟩

/-- `let comment_after z = ...`, with its contract. -/
def comment_after_fn : RecFun where
  name := "comment_after"
  f := none
  x := "z"
  body := (.letin "%r" (.binop .div (.int 10) (.var "z")) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))
  ρ := [("line_comments", line_comments_fn.clos)]
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (z : Int), arg₀ = .int z ∧ (isSInt32 z) ∧ (z > 0)
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (z : Int) (result : Int), arg₀ = .int z ∧ res₀ = .int result ∧ (isSInt32 result)
      | _, _, _, _ => False }

/-- The proof obligation of `comment_after`. If the proof fails, write one by hand. -/
theorem comment_after_body : comment_after_fn.BodyOk .none [line_comments_fn] := by
  intro va μ ⟨z, hva, hpre⟩
  subst hva
  simp [comment_after_fn, line_comments_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `comment_after` meets its contract: every call of `comment_after` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem comment_after_correct : comment_after_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [line_comments_fn]) ⟨⟨trivial, line_comments_body⟩, comment_after_body⟩

/-- `let on_prototype x = ...`, with its contract. -/
def on_prototype_fn : RecFun where
  name := "on_prototype"
  f := none
  x := "x"
  body := (.letin "%r" (.binop .div (.int 10) (.var "x")) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))
  ρ := [("comment_after", comment_after_fn.clos), ("line_comments", line_comments_fn.clos)]
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (x : Int), arg₀ = .int x ∧ (isSInt32 x) ∧ (x > 0)
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (x : Int) (result : Int), arg₀ = .int x ∧ res₀ = .int result ∧ (isSInt32 result)
      | _, _, _, _ => False }

/-- The proof obligation of `on_prototype`. If the proof fails, write one by hand. -/
theorem on_prototype_body : on_prototype_fn.BodyOk .none [comment_after_fn, line_comments_fn] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [on_prototype_fn, comment_after_fn, line_comments_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `on_prototype` meets its contract: every call of `on_prototype` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem on_prototype_correct : on_prototype_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [comment_after_fn, line_comments_fn]) ⟨⟨⟨trivial, line_comments_body⟩, comment_after_body⟩, on_prototype_body⟩

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((on_prototype 0) + (line_comments 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (comment_after 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [on_prototype_fn, comment_after_fn, line_comments_fn] (.letin "%r" (.binop .add (.letin "%r" (.binop .add (.app (.var "on_prototype") (.int 0)) (.app (.var "line_comments") (.int 0))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "comment_after") (.int 0))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (fun _ _ => True) [("on_prototype", on_prototype_fn.clos), ("comment_after", comment_after_fn.clos), ("line_comments", line_comments_fn.clos)] μ := by
  simp [on_prototype_fn, comment_after_fn, line_comments_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((on_prototype 0) + (line_comments 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (comment_after 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin "%r" (.binop .add (.letin "%r" (.binop .add (.app (.var "on_prototype") (.int 0)) (.app (.var "line_comments") (.int 0))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "comment_after") (.int 0))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (fun _ _ => True) [("on_prototype", on_prototype_fn.clos), ("comment_after", comment_after_fn.clos), ("line_comments", line_comments_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [on_prototype_fn, comment_after_fn, line_comments_fn]) ⟨⟨⟨trivial, line_comments_body⟩, comment_after_body⟩, on_prototype_body⟩ (top1_wp μ)
