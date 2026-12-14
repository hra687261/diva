import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let swap p = ...`, with its contract. -/
def swap₂_fn : RecFun where
  name := ⟨2, "swap"⟩
  recursive := false
  x := ⟨0, "p"⟩
  body := (.letin ⟨1, "q"⟩ (.record [(.field (.var ⟨0, "p"⟩) 1), (.field (.var ⟨0, "p"⟩) 0)]) (.var ⟨1, "q"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₀_0 : Int) (p₀_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ (((0 ≤ p₀_0) ∧ (p₀_0 ≤ 10)) ∧ ((0 ≤ p₀_1) ∧ (p₀_1 ≤ 10)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₀_0 : Int) (p₀_1 : Int) (result₃_0 : Int) (result₃_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ res = .record [.int result₃_0, .int result₃_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ isSInt32 result₃_0 ∧ isSInt32 result₃_1 ∧ ((result₃_1 = p₀_0) ∧ (result₃_0 = p₀_1))
      | _, _, _, _ => False }

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₂_body : swap₂_fn.BodyOk .none [swap₂_fn] := by
  intro va μ ⟨p₀_0, p₀_1, hva, hpre⟩
  subst hva
  simp [swap₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₂_correct : swap₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swap₂_fn]) (.cons .nil swap₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let p = {1; 2} in (let q = (swap p) in (let %r = ((let %r = (q.1 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [swap₂_fn] (.letin ⟨4, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨5, "q"⟩ (.app (.var ⟨2, "swap"⟩) (.var ⟨4, "p"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨5, "q"⟩) 1) (.int 10)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨5, "q"⟩) 0)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨2, "swap"⟩, swap₂_fn.clos)] μ := by
  simp [swap₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let p = {1; 2} in (let q = (swap p) in (let %r = ((let %r = (q.1 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨5, "q"⟩ (.app (.var ⟨2, "swap"⟩) (.var ⟨4, "p"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨5, "q"⟩) 1) (.int 10)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨5, "q"⟩) 0)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨2, "swap"⟩, swap₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [swap₂_fn]) (.cons .nil swap₂_body) (top1_wp μ)
