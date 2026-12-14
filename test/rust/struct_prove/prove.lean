import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let sum a = ...`, with its contract. -/
def sum₄_fn : RecFun where
  name := ⟨4, "sum"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.letin ⟨1, "p"⟩ (.record [(.var ⟨0, "a"⟩), (.int 2)]) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨1, "p"⟩) 0) (.field (.var ⟨1, "p"⟩) 0)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨1, "p"⟩) 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ (isSInt32 a₀) ∧ ((a₀ > 0) ∧ (a₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₀ : Int) («%result₅» : Int), arg0 = .int a₀ ∧ res = .int «%result₅» ∧ (isSInt32 «%result₅») ∧ («%result₅» = ((2 * a₀) + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₄_body : sum₄_fn.BodyOk .none [sum₄_fn] := by
  intro va μ ⟨a₀, hva, hpre⟩
  subst hva
  simp [sum₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₄_correct : sum₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₄_fn]) (.cons .nil sum₄_body) (by simp)

/-- `let bump a = ...`, with its contract. -/
def bump₁₀_fn : RecFun where
  name := ⟨10, "bump"⟩
  recursive := false
  x := ⟨6, "a"⟩
  body := (.letin ⟨7, "q"⟩ (.record [(.var ⟨6, "a"⟩), (.int 1)]) (.letin ⟨9, "q"⟩ (.setField (.var ⟨7, "q"⟩) 0 (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨7, "q"⟩) 0) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.field (.var ⟨9, "q"⟩) 0)))
  ρ := [(⟨4, "sum"⟩, sum₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₆ : Int), arg0 = .int a₆ ∧ (isSInt32 a₆) ∧ ((a₆ > 0) ∧ (a₆ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₆ : Int) («%result₁₁» : Int), arg0 = .int a₆ ∧ res = .int «%result₁₁» ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = (a₆ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₁₀_body : bump₁₀_fn.BodyOk .none [bump₁₀_fn, sum₄_fn] := by
  intro va μ ⟨a₆, hva, hpre⟩
  subst hva
  simp [bump₁₀_fn, sum₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₁₀_correct : bump₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump₁₀_fn, sum₄_fn]) (.cons (.cons .nil sum₄_body) bump₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((sum 10) + (bump 1)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [bump₁₀_fn, sum₄_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨4, "sum"⟩) (.int 10)) (.app (.var ⟨10, "bump"⟩) (.int 1))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨10, "bump"⟩, bump₁₀_fn.clos), (⟨4, "sum"⟩, sum₄_fn.clos)] μ := by
  simp [bump₁₀_fn, sum₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((sum 10) + (bump 1)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨4, "sum"⟩) (.int 10)) (.app (.var ⟨10, "bump"⟩) (.int 1))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨10, "bump"⟩, bump₁₀_fn.clos), (⟨4, "sum"⟩, sum₄_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [bump₁₀_fn, sum₄_fn]) (.cons (.cons .nil sum₄_body) bump₁₀_body) (top1_wp μ)
