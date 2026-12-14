import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let swap p = ...`, with its contract. -/
def swap₁₀_fn : RecFun where
  name := ⟨10, "swap"⟩
  recursive := false
  x := ⟨8, "p"⟩
  body := (.letin ⟨9, "q"⟩ (.record [(.field (.var ⟨8, "p"⟩) 1), (.field (.var ⟨8, "p"⟩) 0)]) (.var ⟨9, "q"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₈_0 : Int) (p₈_1 : Int), arg0 = .record [.int p₈_0, .int p₈_1] ∧ isSInt32 p₈_0 ∧ isSInt32 p₈_1 ∧ (((0 ≤ p₈_0) ∧ (p₈_0 ≤ 10)) ∧ ((0 ≤ p₈_1) ∧ (p₈_1 ≤ 10)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₈_0 : Int) (p₈_1 : Int) (result₁₁_0 : Int) (result₁₁_1 : Int), arg0 = .record [.int p₈_0, .int p₈_1] ∧ res = .record [.int result₁₁_0, .int result₁₁_1] ∧ isSInt32 p₈_0 ∧ isSInt32 p₈_1 ∧ isSInt32 result₁₁_0 ∧ isSInt32 result₁₁_1 ∧ ((result₁₁_1 = p₈_0) ∧ (result₁₁_0 = p₈_1))
      | _, _, _, _ => False }

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₁₀_body : swap₁₀_fn.BodyOk .none [swap₁₀_fn] := by
  intro va μ ⟨p₈_0, p₈_1, hva, hpre⟩
  subst hva
  simp [swap₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₁₀_correct : swap₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swap₁₀_fn]) (.cons .nil swap₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(let p = {1; 2} in (let q = (swap p) in (let %r = ((let %r = (q.1 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [swap₁₀_fn] (.letin ⟨12, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨13, "q"⟩ (.app (.var ⟨10, "swap"⟩) (.var ⟨12, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨13, "q"⟩) 1) (.int 10)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨13, "q"⟩) 0)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨10, "swap"⟩, swap₁₀_fn.clos)] μ := by
  simp [swap₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let p = {1; 2} in (let q = (swap p) in (let %r = ((let %r = (q.1 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨12, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨13, "q"⟩ (.app (.var ⟨10, "swap"⟩) (.var ⟨12, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨13, "q"⟩) 1) (.int 10)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨13, "q"⟩) 0)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨10, "swap"⟩, swap₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [swap₁₀_fn]) (.cons .nil swap₁₀_body) (top1_wp μ)
