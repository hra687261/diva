import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let swap p = ...`, with its contract. -/
def swap₁₁_fn : RecFun where
  name := ⟨11, "swap"⟩
  recursive := false
  x := ⟨8, "p"⟩
  body := (.letin ⟨9, "%t2"⟩ (.field (.var ⟨8, "p"⟩) 0) (.letin ⟨10, "%t1"⟩ (.field (.var ⟨8, "p"⟩) 1) (.record [(.var ⟨10, "%t1"⟩), (.var ⟨9, "%t2"⟩)])))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₈_0 : Int) (p₈_1 : Int), arg0 = .record [.int p₈_0, .int p₈_1] ∧ ((0 ≤ p₈_0) ∧ ((p₈_0 ≤ 100) ∧ ((0 ≤ p₈_1) ∧ (p₈_1 ≤ 100))))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₈_0 : Int) (p₈_1 : Int) (r₁₂_0 : Int) (r₁₂_1 : Int), arg0 = .record [.int p₈_0, .int p₈_1] ∧ res = .record [.int r₁₂_0, .int r₁₂_1] ∧ ((r₁₂_0 = p₈_1) ∧ (r₁₂_1 = p₈_0))
      | _, _, _, _ => False }

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₁₁_body : swap₁₁_fn.BodyOk .none [swap₁₁_fn] := by
  intro va μ ⟨p₈_0, p₈_1, hva, hpre⟩
  subst hva
  simp [swap₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₁₁_correct : swap₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swap₁₁_fn]) (.cons .nil swap₁₁_body) (by simp)

/-- `let height s = ...`, with its contract. -/
def height₁₇_fn : RecFun where
  name := ⟨17, "height"⟩
  recursive := false
  x := ⟨13, "s"⟩
  body := (.letin ⟨14, "%t4"⟩ (.field (.field (.var ⟨13, "s"⟩) 0) 1) (.letin ⟨15, "%t3"⟩ (.field (.field (.var ⟨13, "s"⟩) 1) 1) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨15, "%t3"⟩) (.var ⟨14, "%t4"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := [(⟨11, "swap"⟩, swap₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (s₁₃_0_0 : Int) (s₁₃_0_1 : Int) (s₁₃_1_0 : Int) (s₁₃_1_1 : Int), arg0 = .record [.record [.int s₁₃_0_0, .int s₁₃_0_1], .record [.int s₁₃_1_0, .int s₁₃_1_1]] ∧ ((0 ≤ s₁₃_0_1) ∧ ((s₁₃_0_1 ≤ s₁₃_1_1) ∧ (s₁₃_1_1 ≤ 100)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₁₃_0_0 : Int) (s₁₃_0_1 : Int) (s₁₃_1_0 : Int) (s₁₃_1_1 : Int) (r₁₈ : Int), arg0 = .record [.record [.int s₁₃_0_0, .int s₁₃_0_1], .record [.int s₁₃_1_0, .int s₁₃_1_1]] ∧ res = .int r₁₈ ∧ ((-4611686018427387904) ≤ r₁₈) ∧ (r₁₈ ≤ 4611686018427387903) ∧ (r₁₈ = (s₁₃_1_1 - s₁₃_0_1))
      | _, _, _, _ => False }

/-- The proof obligation of `height`. If the proof fails, write one by hand. -/
theorem height₁₇_body : height₁₇_fn.BodyOk .none [height₁₇_fn, swap₁₁_fn] := by
  intro va μ ⟨s₁₃_0_0, s₁₃_0_1, s₁₃_1_0, s₁₃_1_1, hva, hpre⟩
  subst hva
  simp [height₁₇_fn, swap₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `height` meets its contract: every call of `height` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem height₁₇_correct : height₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [height₁₇_fn, swap₁₁_fn]) (.cons (.cons .nil swap₁₁_body) height₁₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let q = (swap {1; 2}) in (let _ = (let %t8 = (height {q; {0; 5}}) in (let %t7 = (let %t6 = q.1 in (let %t5 = (let %r = (q.0 * 10) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)) in (let %r = (%t5 + %t6) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t7 + %t8) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [height₁₇_fn, swap₁₁_fn] (.letin ⟨19, "q"⟩ (.app (.var ⟨11, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨27, "_"⟩ (.letin ⟨20, "%t8"⟩ (.app (.var ⟨17, "height"⟩) (.record [(.var ⟨19, "q"⟩), (.record [(.int 0), (.int 5)])])) (.letin ⟨25, "%t7"⟩ (.letin ⟨21, "%t6"⟩ (.field (.var ⟨19, "q"⟩) 1) (.letin ⟨23, "%t5"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨19, "q"⟩) 0) (.int 10)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨23, "%t5"⟩) (.var ⟨21, "%t6"⟩)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨25, "%t7"⟩) (.var ⟨20, "%t8"⟩)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit)) (fun _ _ => True) [(⟨17, "height"⟩, height₁₇_fn.clos), (⟨11, "swap"⟩, swap₁₁_fn.clos)] μ := by
  simp [height₁₇_fn, swap₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let q = (swap {1; 2}) in (let _ = (let %t8 = (height {q; {0; 5}}) in (let %t7 = (let %t6 = q.1 in (let %t5 = (let %r = (q.0 * 10) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)) in (let %r = (%t5 + %t6) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t7 + %t8) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨19, "q"⟩ (.app (.var ⟨11, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨27, "_"⟩ (.letin ⟨20, "%t8"⟩ (.app (.var ⟨17, "height"⟩) (.record [(.var ⟨19, "q"⟩), (.record [(.int 0), (.int 5)])])) (.letin ⟨25, "%t7"⟩ (.letin ⟨21, "%t6"⟩ (.field (.var ⟨19, "q"⟩) 1) (.letin ⟨23, "%t5"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨19, "q"⟩) 0) (.int 10)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨23, "%t5"⟩) (.var ⟨21, "%t6"⟩)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨25, "%t7"⟩) (.var ⟨20, "%t8"⟩)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit)) (fun _ _ => True) [(⟨17, "height"⟩, height₁₇_fn.clos), (⟨11, "swap"⟩, swap₁₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [height₁₇_fn, swap₁₁_fn]) (.cons (.cons .nil swap₁₁_body) height₁₇_body) (top1_wp μ)
