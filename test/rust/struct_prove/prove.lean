import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let sum a = ...`, with its contract. -/
def sum₁₀_fn : RecFun where
  name := ⟨10, "sum"⟩
  recursive := false
  x := ⟨6, "a"⟩
  body := (.letin ⟨7, "p"⟩ (.record (.cons (.var ⟨6, "a"⟩) (.cons (.int 2) .nil))) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨7, "p"⟩) 0) (.field (.var ⟨7, "p"⟩) 0)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨7, "p"⟩) 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₆ : Int), arg0 = .int a₆ ∧ (isSInt32 a₆) ∧ ((a₆ > 0) ∧ (a₆ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₆ : Int) («%result₁₁» : Int), arg0 = .int a₆ ∧ res = .int «%result₁₁» ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = ((2 * a₆) + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₁₀_body : sum₁₀_fn.BodyOk .none [sum₁₀_fn] := by
  intro va μ ⟨a₆, hva, hpre⟩
  subst hva
  simp [sum₁₀_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₁₀_correct : sum₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₁₀_fn]) (.cons .nil sum₁₀_body) (by simp)

/-- `let bump a = ...`, with its contract. -/
def bump₁₆_fn : RecFun where
  name := ⟨16, "bump"⟩
  recursive := false
  x := ⟨12, "a"⟩
  body := (.letin ⟨13, "q"⟩ (.record (.cons (.var ⟨12, "a"⟩) (.cons (.int 1) .nil))) (.letin ⟨15, "q"⟩ (.setField (.var ⟨13, "q"⟩) 0 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨13, "q"⟩) 0) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.field (.var ⟨15, "q"⟩) 0)))
  ρ := [(⟨10, "sum"⟩, sum₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₂ : Int), arg0 = .int a₁₂ ∧ (isSInt32 a₁₂) ∧ ((a₁₂ > 0) ∧ (a₁₂ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₂ : Int) («%result₁₇» : Int), arg0 = .int a₁₂ ∧ res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ («%result₁₇» = (a₁₂ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₁₆_body : bump₁₆_fn.BodyOk .none [bump₁₆_fn, sum₁₀_fn] := by
  intro va μ ⟨a₁₂, hva, hpre⟩
  subst hva
  simp [bump₁₆_fn, sum₁₀_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₁₆_correct : bump₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump₁₆_fn, sum₁₀_fn]) (.cons (.cons .nil sum₁₀_body) bump₁₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((sum 10) + (bump 1)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [bump₁₆_fn, sum₁₀_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨10, "sum"⟩) (.int 10)) (.app (.var ⟨16, "bump"⟩) (.int 1))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨16, "bump"⟩, bump₁₆_fn.clos), (⟨10, "sum"⟩, sum₁₀_fn.clos)] μ := by
  simp [bump₁₆_fn, sum₁₀_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((sum 10) + (bump 1)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨10, "sum"⟩) (.int 10)) (.app (.var ⟨16, "bump"⟩) (.int 1))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨16, "bump"⟩, bump₁₆_fn.clos), (⟨10, "sum"⟩, sum₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [bump₁₆_fn, sum₁₀_fn]) (.cons (.cons .nil sum₁₀_body) bump₁₆_body) (top1_wp μ)
