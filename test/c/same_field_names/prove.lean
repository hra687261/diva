import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let swap p = ...`, with its contract. -/
def swap₈_fn : RecFun where
  name := ⟨8, "swap"⟩
  recursive := false
  x := ⟨6, "p"⟩
  body := (.letin ⟨7, "q"⟩ (.record (.cons (.field (.var ⟨6, "p"⟩) 1) (.cons (.field (.var ⟨6, "p"⟩) 0) .nil))) (.var ⟨7, "q"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₆_0 : Int) (p₆_1 : Int), arg0 = .record [.int p₆_0, .int p₆_1] ∧ isSInt32 p₆_0 ∧ isSInt32 p₆_1 ∧ (((0 ≤ p₆_0) ∧ (p₆_0 ≤ 10)) ∧ ((0 ≤ p₆_1) ∧ (p₆_1 ≤ 10)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₆_0 : Int) (p₆_1 : Int) (result₉_0 : Int) (result₉_1 : Int), arg0 = .record [.int p₆_0, .int p₆_1] ∧ res = .record [.int result₉_0, .int result₉_1] ∧ isSInt32 p₆_0 ∧ isSInt32 p₆_1 ∧ isSInt32 result₉_0 ∧ isSInt32 result₉_1 ∧ ((result₉_1 = p₆_0) ∧ (result₉_0 = p₆_1))
      | _, _, _, _ => False }

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₈_body : swap₈_fn.BodyOk .none [swap₈_fn] := by
  intro va μ ⟨p₆_0, p₆_1, hva, hpre⟩
  subst hva
  simp [swap₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₈_correct : swap₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swap₈_fn]) (.cons .nil swap₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let p = {1; 2} in (let q = (swap p) in (let %r = ((let %r = (q.1 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [swap₈_fn] (.letin ⟨10, "p"⟩ (.record (.cons (.int 1) (.cons (.int 2) .nil))) (.letin ⟨11, "q"⟩ (.app (.var ⟨8, "swap"⟩) (.var ⟨10, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨11, "q"⟩) 1) (.int 10)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨11, "q"⟩) 0)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨8, "swap"⟩, swap₈_fn.clos)] μ := by
  simp [swap₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let p = {1; 2} in (let q = (swap p) in (let %r = ((let %r = (q.1 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨10, "p"⟩ (.record (.cons (.int 1) (.cons (.int 2) .nil))) (.letin ⟨11, "q"⟩ (.app (.var ⟨8, "swap"⟩) (.var ⟨10, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨11, "q"⟩) 1) (.int 10)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨11, "q"⟩) 0)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨8, "swap"⟩, swap₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [swap₈_fn]) (.cons .nil swap₈_body) (top1_wp μ)
