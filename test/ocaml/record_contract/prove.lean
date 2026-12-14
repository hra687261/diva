import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let swap p = ...`, with its contract. -/
def swap₁₀_fn : RecFun where
  name := ⟨10, "swap"⟩
  recursive := false
  x := ⟨7, "p"⟩
  body := (.letin ⟨8, "%t2"⟩ (.field (.var ⟨7, "p"⟩) 0) (.letin ⟨9, "%t1"⟩ (.field (.var ⟨7, "p"⟩) 1) (.record [(.var ⟨9, "%t1"⟩), (.var ⟨8, "%t2"⟩)])))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₇_0 : Int) (p₇_1 : Int), arg0 = .record [.int p₇_0, .int p₇_1] ∧ ((0 ≤ p₇_0) ∧ ((p₇_0 ≤ 100) ∧ ((0 ≤ p₇_1) ∧ (p₇_1 ≤ 100))))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₇_0 : Int) (p₇_1 : Int) (r₁₁_0 : Int) (r₁₁_1 : Int), arg0 = .record [.int p₇_0, .int p₇_1] ∧ res = .record [.int r₁₁_0, .int r₁₁_1] ∧ ((r₁₁_0 = p₇_1) ∧ (r₁₁_1 = p₇_0))
      | _, _, _, _ => False }

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₁₀_body : swap₁₀_fn.BodyOk .none [swap₁₀_fn] := by
  intro va μ ⟨p₇_0, p₇_1, hva, hpre⟩
  subst hva
  simp [swap₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₁₀_correct : swap₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swap₁₀_fn]) (.cons .nil swap₁₀_body) (by simp)

/-- `let height s = ...`, with its contract. -/
def height₁₆_fn : RecFun where
  name := ⟨16, "height"⟩
  recursive := false
  x := ⟨12, "s"⟩
  body := (.letin ⟨13, "%t4"⟩ (.field (.field (.var ⟨12, "s"⟩) 0) 1) (.letin ⟨14, "%t3"⟩ (.field (.field (.var ⟨12, "s"⟩) 1) 1) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨14, "%t3"⟩) (.var ⟨13, "%t4"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := [(⟨10, "swap"⟩, swap₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (s₁₂_0_0 : Int) (s₁₂_0_1 : Int) (s₁₂_1_0 : Int) (s₁₂_1_1 : Int), arg0 = .record [.record [.int s₁₂_0_0, .int s₁₂_0_1], .record [.int s₁₂_1_0, .int s₁₂_1_1]] ∧ ((0 ≤ s₁₂_0_1) ∧ ((s₁₂_0_1 ≤ s₁₂_1_1) ∧ (s₁₂_1_1 ≤ 100)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₁₂_0_0 : Int) (s₁₂_0_1 : Int) (s₁₂_1_0 : Int) (s₁₂_1_1 : Int) (r₁₇ : Int), arg0 = .record [.record [.int s₁₂_0_0, .int s₁₂_0_1], .record [.int s₁₂_1_0, .int s₁₂_1_1]] ∧ res = .int r₁₇ ∧ ((-4611686018427387904) ≤ r₁₇) ∧ (r₁₇ ≤ 4611686018427387903) ∧ (r₁₇ = (s₁₂_1_1 - s₁₂_0_1))
      | _, _, _, _ => False }

/-- The proof obligation of `height`. If the proof fails, write one by hand. -/
theorem height₁₆_body : height₁₆_fn.BodyOk .none [height₁₆_fn, swap₁₀_fn] := by
  intro va μ ⟨s₁₂_0_0, s₁₂_0_1, s₁₂_1_0, s₁₂_1_1, hva, hpre⟩
  subst hva
  simp [height₁₆_fn, swap₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `height` meets its contract: every call of `height` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem height₁₆_correct : height₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [height₁₆_fn, swap₁₀_fn]) (.cons (.cons .nil swap₁₀_body) height₁₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let q = (swap {1; 2}) in (let _ = (let %t8 = (height {q; {0; 5}}) in (let %t7 = (let %t6 = q.1 in (let %t5 = (let %r = (q.0 * 10) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)) in (let %r = (%t5 + %t6) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t7 + %t8) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [height₁₆_fn, swap₁₀_fn] (.letin ⟨18, "q"⟩ (.app (.var ⟨10, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨26, "_"⟩ (.letin ⟨19, "%t8"⟩ (.app (.var ⟨16, "height"⟩) (.record [(.var ⟨18, "q"⟩), (.record [(.int 0), (.int 5)])])) (.letin ⟨24, "%t7"⟩ (.letin ⟨20, "%t6"⟩ (.field (.var ⟨18, "q"⟩) 1) (.letin ⟨22, "%t5"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨18, "q"⟩) 0) (.int 10)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨22, "%t5"⟩) (.var ⟨20, "%t6"⟩)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨24, "%t7"⟩) (.var ⟨19, "%t8"⟩)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit)) (fun _ _ => True) [(⟨16, "height"⟩, height₁₆_fn.clos), (⟨10, "swap"⟩, swap₁₀_fn.clos)] μ := by
  simp [height₁₆_fn, swap₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let q = (swap {1; 2}) in (let _ = (let %t8 = (height {q; {0; 5}}) in (let %t7 = (let %t6 = q.1 in (let %t5 = (let %r = (q.0 * 10) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)) in (let %r = (%t5 + %t6) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t7 + %t8) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨18, "q"⟩ (.app (.var ⟨10, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨26, "_"⟩ (.letin ⟨19, "%t8"⟩ (.app (.var ⟨16, "height"⟩) (.record [(.var ⟨18, "q"⟩), (.record [(.int 0), (.int 5)])])) (.letin ⟨24, "%t7"⟩ (.letin ⟨20, "%t6"⟩ (.field (.var ⟨18, "q"⟩) 1) (.letin ⟨22, "%t5"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨18, "q"⟩) 0) (.int 10)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨22, "%t5"⟩) (.var ⟨20, "%t6"⟩)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨24, "%t7"⟩) (.var ⟨19, "%t8"⟩)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit)) (fun _ _ => True) [(⟨16, "height"⟩, height₁₆_fn.clos), (⟨10, "swap"⟩, swap₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [height₁₆_fn, swap₁₀_fn]) (.cons (.cons .nil swap₁₀_body) height₁₆_body) (top1_wp μ)
