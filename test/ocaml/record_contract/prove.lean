import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let swap p = ...`, with its contract. -/
def swap₃_fn : RecFun where
  name := ⟨3, "swap"⟩
  recursive := false
  x := ⟨0, "p"⟩
  body := (.letin ⟨1, "%t2"⟩ (.field (.var ⟨0, "p"⟩) 0) (.letin ⟨2, "%t1"⟩ (.field (.var ⟨0, "p"⟩) 1) (.record [(.var ⟨2, "%t1"⟩), (.var ⟨1, "%t2"⟩)])))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₀_0 : Int) (p₀_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ ((0 ≤ p₀_0) ∧ ((p₀_0 ≤ 100) ∧ ((0 ≤ p₀_1) ∧ (p₀_1 ≤ 100))))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₀_0 : Int) (p₀_1 : Int) (r₄_0 : Int) (r₄_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ res = .record [.int r₄_0, .int r₄_1] ∧ ((r₄_0 = p₀_1) ∧ (r₄_1 = p₀_0))
      | _, _, _, _ => False }

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₃_body : swap₃_fn.BodyOk .none [swap₃_fn] := by
  intro va μ ⟨p₀_0, p₀_1, hva, hpre⟩
  subst hva
  simp [swap₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₃_correct : swap₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swap₃_fn]) (.cons .nil swap₃_body) (by simp)

/-- `let height s = ...`, with its contract. -/
def height₉_fn : RecFun where
  name := ⟨9, "height"⟩
  recursive := false
  x := ⟨5, "s"⟩
  body := (.letin ⟨6, "%t4"⟩ (.field (.field (.var ⟨5, "s"⟩) 0) 1) (.letin ⟨7, "%t3"⟩ (.field (.field (.var ⟨5, "s"⟩) 1) 1) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨7, "%t3"⟩) (.var ⟨6, "%t4"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := [(⟨3, "swap"⟩, swap₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (s₅_0_0 : Int) (s₅_0_1 : Int) (s₅_1_0 : Int) (s₅_1_1 : Int), arg0 = .record [.record [.int s₅_0_0, .int s₅_0_1], .record [.int s₅_1_0, .int s₅_1_1]] ∧ ((0 ≤ s₅_0_1) ∧ ((s₅_0_1 ≤ s₅_1_1) ∧ (s₅_1_1 ≤ 100)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₅_0_0 : Int) (s₅_0_1 : Int) (s₅_1_0 : Int) (s₅_1_1 : Int) (r₁₀ : Int), arg0 = .record [.record [.int s₅_0_0, .int s₅_0_1], .record [.int s₅_1_0, .int s₅_1_1]] ∧ res = .int r₁₀ ∧ ((-4611686018427387904) ≤ r₁₀) ∧ (r₁₀ ≤ 4611686018427387903) ∧ (r₁₀ = (s₅_1_1 - s₅_0_1))
      | _, _, _, _ => False }

/-- The proof obligation of `height`. If the proof fails, write one by hand. -/
theorem height₉_body : height₉_fn.BodyOk .none [height₉_fn, swap₃_fn] := by
  intro va μ ⟨s₅_0_0, s₅_0_1, s₅_1_0, s₅_1_1, hva, hpre⟩
  subst hva
  simp [height₉_fn, swap₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `height` meets its contract: every call of `height` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem height₉_correct : height₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [height₉_fn, swap₃_fn]) (.cons (.cons .nil swap₃_body) height₉_body) (by simp)

/-- The proof obligation of the top-level expression `(let q = (swap {1; 2}) in (let _ = (let %t8 = (height {q; {0; 5}}) in (let %t7 = (let %t6 = q.1 in (let %t5 = (let %r = (q.0 * 10) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)) in (let %r = (%t5 + %t6) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t7 + %t8) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [height₉_fn, swap₃_fn] (.letin ⟨11, "q"⟩ (.app (.var ⟨3, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨19, "_"⟩ (.letin ⟨12, "%t8"⟩ (.app (.var ⟨9, "height"⟩) (.record [(.var ⟨11, "q"⟩), (.record [(.int 0), (.int 5)])])) (.letin ⟨17, "%t7"⟩ (.letin ⟨13, "%t6"⟩ (.field (.var ⟨11, "q"⟩) 1) (.letin ⟨15, "%t5"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨11, "q"⟩) 0) (.int 10)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "%t5"⟩) (.var ⟨13, "%t6"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨17, "%t7"⟩) (.var ⟨12, "%t8"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit)) (fun _ _ => True) [(⟨9, "height"⟩, height₉_fn.clos), (⟨3, "swap"⟩, swap₃_fn.clos)] μ := by
  simp [height₉_fn, swap₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let q = (swap {1; 2}) in (let _ = (let %t8 = (height {q; {0; 5}}) in (let %t7 = (let %t6 = q.1 in (let %t5 = (let %r = (q.0 * 10) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)) in (let %r = (%t5 + %t6) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t7 + %t8) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨11, "q"⟩ (.app (.var ⟨3, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨19, "_"⟩ (.letin ⟨12, "%t8"⟩ (.app (.var ⟨9, "height"⟩) (.record [(.var ⟨11, "q"⟩), (.record [(.int 0), (.int 5)])])) (.letin ⟨17, "%t7"⟩ (.letin ⟨13, "%t6"⟩ (.field (.var ⟨11, "q"⟩) 1) (.letin ⟨15, "%t5"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨11, "q"⟩) 0) (.int 10)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "%t5"⟩) (.var ⟨13, "%t6"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨17, "%t7"⟩) (.var ⟨12, "%t8"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit)) (fun _ _ => True) [(⟨9, "height"⟩, height₉_fn.clos), (⟨3, "swap"⟩, swap₃_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [height₉_fn, swap₃_fn]) (.cons (.cons .nil swap₃_body) height₉_body) (top1_wp μ)
