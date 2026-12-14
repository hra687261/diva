import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let sum a = ...`, with its contract. -/
def sum₁₁_fn : RecFun where
  name := ⟨11, "sum"⟩
  recursive := false
  x := ⟨7, "a"⟩
  body := (.letin ⟨8, "p"⟩ (.record [(.var ⟨7, "a"⟩), (.int 2)]) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨8, "p"⟩) 0) (.field (.var ⟨8, "p"⟩) 0)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨8, "p"⟩) 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₇ : Int), arg0 = .int a₇ ∧ (isSInt32 a₇) ∧ ((a₇ > 0) ∧ (a₇ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₇ : Int) («%result₁₂» : Int), arg0 = .int a₇ ∧ res = .int «%result₁₂» ∧ (isSInt32 «%result₁₂») ∧ («%result₁₂» = ((2 * a₇) + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₁₁_body : sum₁₁_fn.BodyOk .none [sum₁₁_fn] := by
  intro va μ ⟨a₇, hva, hpre⟩
  subst hva
  simp [sum₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₁₁_correct : sum₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₁₁_fn]) (.cons .nil sum₁₁_body) (by simp)

/-- `let bump a = ...`, with its contract. -/
def bump₁₇_fn : RecFun where
  name := ⟨17, "bump"⟩
  recursive := false
  x := ⟨13, "a"⟩
  body := (.letin ⟨14, "q"⟩ (.record [(.var ⟨13, "a"⟩), (.int 1)]) (.letin ⟨16, "q"⟩ (.setField (.var ⟨14, "q"⟩) 0 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨14, "q"⟩) 0) (.int 1)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.field (.var ⟨16, "q"⟩) 0)))
  ρ := [(⟨11, "sum"⟩, sum₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₃ : Int), arg0 = .int a₁₃ ∧ (isSInt32 a₁₃) ∧ ((a₁₃ > 0) ∧ (a₁₃ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₃ : Int) («%result₁₈» : Int), arg0 = .int a₁₃ ∧ res = .int «%result₁₈» ∧ (isSInt32 «%result₁₈») ∧ («%result₁₈» = (a₁₃ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₁₇_body : bump₁₇_fn.BodyOk .none [bump₁₇_fn, sum₁₁_fn] := by
  intro va μ ⟨a₁₃, hva, hpre⟩
  subst hva
  simp [bump₁₇_fn, sum₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₁₇_correct : bump₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump₁₇_fn, sum₁₁_fn]) (.cons (.cons .nil sum₁₁_body) bump₁₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((sum 10) + (bump 1)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [bump₁₇_fn, sum₁₁_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨11, "sum"⟩) (.int 10)) (.app (.var ⟨17, "bump"⟩) (.int 1))) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨17, "bump"⟩, bump₁₇_fn.clos), (⟨11, "sum"⟩, sum₁₁_fn.clos)] μ := by
  simp [bump₁₇_fn, sum₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((sum 10) + (bump 1)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨11, "sum"⟩) (.int 10)) (.app (.var ⟨17, "bump"⟩) (.int 1))) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨17, "bump"⟩, bump₁₇_fn.clos), (⟨11, "sum"⟩, sum₁₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [bump₁₇_fn, sum₁₁_fn]) (.cons (.cons .nil sum₁₁_body) bump₁₇_body) (top1_wp μ)
