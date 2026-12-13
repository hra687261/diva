import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let swap p = ...`, with its contract. -/
def swap₉_fn : RecFun where
  name := ⟨9, "swap"⟩
  recursive := false
  x := ⟨6, "p"⟩
  body := (.letin ⟨7, "%t2"⟩ (.field (.var ⟨6, "p"⟩) 0) (.letin ⟨8, "%t1"⟩ (.field (.var ⟨6, "p"⟩) 1) (.record (.cons (.var ⟨8, "%t1"⟩) (.cons (.var ⟨7, "%t2"⟩) .nil)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₆_0 : Int) (p₆_1 : Int), arg0 = .record [.int p₆_0, .int p₆_1] ∧ ((0 ≤ p₆_0) ∧ ((p₆_0 ≤ 100) ∧ ((0 ≤ p₆_1) ∧ (p₆_1 ≤ 100))))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₆_0 : Int) (p₆_1 : Int) (r₁₀_0 : Int) (r₁₀_1 : Int), arg0 = .record [.int p₆_0, .int p₆_1] ∧ res = .record [.int r₁₀_0, .int r₁₀_1] ∧ ((r₁₀_0 = p₆_1) ∧ (r₁₀_1 = p₆_0))
      | _, _, _, _ => False }

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₉_body : swap₉_fn.BodyOk .none [swap₉_fn] := by
  intro va μ ⟨p₆_0, p₆_1, hva, hpre⟩
  subst hva
  simp [swap₉_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₉_correct : swap₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swap₉_fn]) (.cons .nil swap₉_body) (by simp)

/-- `let height s = ...`, with its contract. -/
def height₁₅_fn : RecFun where
  name := ⟨15, "height"⟩
  recursive := false
  x := ⟨11, "s"⟩
  body := (.letin ⟨12, "%t4"⟩ (.field (.field (.var ⟨11, "s"⟩) 0) 1) (.letin ⟨13, "%t3"⟩ (.field (.field (.var ⟨11, "s"⟩) 1) 1) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨13, "%t3"⟩) (.var ⟨12, "%t4"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := [(⟨9, "swap"⟩, swap₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (s₁₁_0_0 : Int) (s₁₁_0_1 : Int) (s₁₁_1_0 : Int) (s₁₁_1_1 : Int), arg0 = .record [.record [.int s₁₁_0_0, .int s₁₁_0_1], .record [.int s₁₁_1_0, .int s₁₁_1_1]] ∧ ((0 ≤ s₁₁_0_1) ∧ ((s₁₁_0_1 ≤ s₁₁_1_1) ∧ (s₁₁_1_1 ≤ 100)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₁₁_0_0 : Int) (s₁₁_0_1 : Int) (s₁₁_1_0 : Int) (s₁₁_1_1 : Int) (r₁₆ : Int), arg0 = .record [.record [.int s₁₁_0_0, .int s₁₁_0_1], .record [.int s₁₁_1_0, .int s₁₁_1_1]] ∧ res = .int r₁₆ ∧ ((-4611686018427387904) ≤ r₁₆) ∧ (r₁₆ ≤ 4611686018427387903) ∧ (r₁₆ = (s₁₁_1_1 - s₁₁_0_1))
      | _, _, _, _ => False }

/-- The proof obligation of `height`. If the proof fails, write one by hand. -/
theorem height₁₅_body : height₁₅_fn.BodyOk .none [height₁₅_fn, swap₉_fn] := by
  intro va μ ⟨s₁₁_0_0, s₁₁_0_1, s₁₁_1_0, s₁₁_1_1, hva, hpre⟩
  subst hva
  simp [height₁₅_fn, swap₉_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `height` meets its contract: every call of `height` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem height₁₅_correct : height₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [height₁₅_fn, swap₉_fn]) (.cons (.cons .nil swap₉_body) height₁₅_body) (by simp)

/-- The proof obligation of the top-level expression `(let q = (swap {1; 2}) in (let _ = (let %t8 = (height {q; {0; 5}}) in (let %t7 = (let %t6 = q.1 in (let %t5 = (let %r = (q.0 * 10) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)) in (let %r = (%t5 + %t6) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t7 + %t8) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [height₁₅_fn, swap₉_fn] (.letin ⟨17, "q"⟩ (.app (.var ⟨9, "swap"⟩) (.record (.cons (.int 1) (.cons (.int 2) .nil)))) (.letin ⟨25, "_"⟩ (.letin ⟨18, "%t8"⟩ (.app (.var ⟨15, "height"⟩) (.record (.cons (.var ⟨17, "q"⟩) (.cons (.record (.cons (.int 0) (.cons (.int 5) .nil))) .nil)))) (.letin ⟨23, "%t7"⟩ (.letin ⟨19, "%t6"⟩ (.field (.var ⟨17, "q"⟩) 1) (.letin ⟨21, "%t5"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨17, "q"⟩) 0) (.int 10)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨21, "%t5"⟩) (.var ⟨19, "%t6"⟩)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨23, "%t7"⟩) (.var ⟨18, "%t8"⟩)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit)) (fun _ _ => True) [(⟨15, "height"⟩, height₁₅_fn.clos), (⟨9, "swap"⟩, swap₉_fn.clos)] μ := by
  simp [height₁₅_fn, swap₉_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let q = (swap {1; 2}) in (let _ = (let %t8 = (height {q; {0; 5}}) in (let %t7 = (let %t6 = q.1 in (let %t5 = (let %r = (q.0 * 10) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)) in (let %r = (%t5 + %t6) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t7 + %t8) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨17, "q"⟩ (.app (.var ⟨9, "swap"⟩) (.record (.cons (.int 1) (.cons (.int 2) .nil)))) (.letin ⟨25, "_"⟩ (.letin ⟨18, "%t8"⟩ (.app (.var ⟨15, "height"⟩) (.record (.cons (.var ⟨17, "q"⟩) (.cons (.record (.cons (.int 0) (.cons (.int 5) .nil))) .nil)))) (.letin ⟨23, "%t7"⟩ (.letin ⟨19, "%t6"⟩ (.field (.var ⟨17, "q"⟩) 1) (.letin ⟨21, "%t5"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨17, "q"⟩) 0) (.int 10)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨21, "%t5"⟩) (.var ⟨19, "%t6"⟩)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨23, "%t7"⟩) (.var ⟨18, "%t8"⟩)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit)) (fun _ _ => True) [(⟨15, "height"⟩, height₁₅_fn.clos), (⟨9, "swap"⟩, swap₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [height₁₅_fn, swap₉_fn]) (.cons (.cons .nil swap₉_body) height₁₅_body) (top1_wp μ)
