import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let swap p = ...`, with its contract. -/
def swap₉_fn : RecFun where
  name := ⟨9, "swap"⟩
  recursive := false
  x := ⟨7, "p"⟩
  body := (.letin ⟨8, "q"⟩ (.record [(.field (.var ⟨7, "p"⟩) 1), (.field (.var ⟨7, "p"⟩) 0)]) (.var ⟨8, "q"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₇_0 : Int) (p₇_1 : Int), arg0 = .record [.int p₇_0, .int p₇_1] ∧ isSInt32 p₇_0 ∧ isSInt32 p₇_1 ∧ (((0 ≤ p₇_0) ∧ (p₇_0 ≤ 10)) ∧ ((0 ≤ p₇_1) ∧ (p₇_1 ≤ 10)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₇_0 : Int) (p₇_1 : Int) (result₁₀_0 : Int) (result₁₀_1 : Int), arg0 = .record [.int p₇_0, .int p₇_1] ∧ res = .record [.int result₁₀_0, .int result₁₀_1] ∧ isSInt32 p₇_0 ∧ isSInt32 p₇_1 ∧ isSInt32 result₁₀_0 ∧ isSInt32 result₁₀_1 ∧ ((result₁₀_1 = p₇_0) ∧ (result₁₀_0 = p₇_1))
      | _, _, _, _ => False }

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₉_body : swap₉_fn.BodyOk .none [swap₉_fn] := by
  intro va μ ⟨p₇_0, p₇_1, hva, hpre⟩
  subst hva
  simp [swap₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₉_correct : swap₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swap₉_fn]) (.cons .nil swap₉_body) (by simp)

/-- The proof obligation of the top-level expression `(let p = {1; 2} in (let q = (swap p) in (let %r = ((let %r = (q.1 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [swap₉_fn] (.letin ⟨11, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨12, "q"⟩ (.app (.var ⟨9, "swap"⟩) (.var ⟨11, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨12, "q"⟩) 1) (.int 10)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨12, "q"⟩) 0)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨9, "swap"⟩, swap₉_fn.clos)] μ := by
  simp [swap₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let p = {1; 2} in (let q = (swap p) in (let %r = ((let %r = (q.1 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨11, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨12, "q"⟩ (.app (.var ⟨9, "swap"⟩) (.var ⟨11, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨12, "q"⟩) 1) (.int 10)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨12, "q"⟩) 0)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨9, "swap"⟩, swap₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [swap₉_fn]) (.cons .nil swap₉_body) (top1_wp μ)
