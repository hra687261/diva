import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let sum a = ...`, with its contract. -/
def sum₁₂_fn : RecFun where
  name := ⟨12, "sum"⟩
  recursive := false
  x := ⟨8, "a"⟩
  body := (.letin ⟨9, "p"⟩ (.record [(.var ⟨8, "a"⟩), (.int 2)]) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨9, "p"⟩) 0) (.field (.var ⟨9, "p"⟩) 0)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨9, "p"⟩) 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₈ : Int), arg0 = .int a₈ ∧ (isSInt32 a₈) ∧ ((a₈ > 0) ∧ (a₈ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₈ : Int) («%result₁₃» : Int), arg0 = .int a₈ ∧ res = .int «%result₁₃» ∧ (isSInt32 «%result₁₃») ∧ («%result₁₃» = ((2 * a₈) + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₁₂_body : sum₁₂_fn.BodyOk .none [sum₁₂_fn] := by
  intro va μ ⟨a₈, hva, hpre⟩
  subst hva
  simp [sum₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₁₂_correct : sum₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₁₂_fn]) (.cons .nil sum₁₂_body) (by simp)

/-- `let bump a = ...`, with its contract. -/
def bump₁₈_fn : RecFun where
  name := ⟨18, "bump"⟩
  recursive := false
  x := ⟨14, "a"⟩
  body := (.letin ⟨15, "q"⟩ (.record [(.var ⟨14, "a"⟩), (.int 1)]) (.letin ⟨17, "q"⟩ (.setField (.var ⟨15, "q"⟩) 0 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨15, "q"⟩) 0) (.int 1)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.field (.var ⟨17, "q"⟩) 0)))
  ρ := [(⟨12, "sum"⟩, sum₁₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₄ : Int), arg0 = .int a₁₄ ∧ (isSInt32 a₁₄) ∧ ((a₁₄ > 0) ∧ (a₁₄ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₄ : Int) («%result₁₉» : Int), arg0 = .int a₁₄ ∧ res = .int «%result₁₉» ∧ (isSInt32 «%result₁₉») ∧ («%result₁₉» = (a₁₄ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₁₈_body : bump₁₈_fn.BodyOk .none [bump₁₈_fn, sum₁₂_fn] := by
  intro va μ ⟨a₁₄, hva, hpre⟩
  subst hva
  simp [bump₁₈_fn, sum₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₁₈_correct : bump₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump₁₈_fn, sum₁₂_fn]) (.cons (.cons .nil sum₁₂_body) bump₁₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((sum 10) + (bump 1)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [bump₁₈_fn, sum₁₂_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨12, "sum"⟩) (.int 10)) (.app (.var ⟨18, "bump"⟩) (.int 1))) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨18, "bump"⟩, bump₁₈_fn.clos), (⟨12, "sum"⟩, sum₁₂_fn.clos)] μ := by
  simp [bump₁₈_fn, sum₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((sum 10) + (bump 1)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨12, "sum"⟩) (.int 10)) (.app (.var ⟨18, "bump"⟩) (.int 1))) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨18, "bump"⟩, bump₁₈_fn.clos), (⟨12, "sum"⟩, sum₁₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [bump₁₈_fn, sum₁₂_fn]) (.cons (.cons .nil sum₁₂_body) bump₁₈_body) (top1_wp μ)
