import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `swap`. -/
def swap₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (p₀_0 : Int) (p₀_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ (isSInt 63) p₀_0 ∧ (isSInt 63) p₀_1 ∧ ((0 ≤ p₀_0) ∧ ((p₀_0 ≤ 100) ∧ ((0 ≤ p₀_1) ∧ (p₀_1 ≤ 100))))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₀_0 : Int) (p₀_1 : Int) (r₄_0 : Int) (r₄_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ res = .record [.int r₄_0, .int r₄_1] ∧ (isSInt 63) p₀_0 ∧ (isSInt 63) p₀_1 ∧ (isSInt 63) r₄_0 ∧ (isSInt 63) r₄_1 ∧ ((r₄_0 = p₀_1) ∧ (r₄_1 = p₀_0))
      | _, _, _, _ => False }

/-- `let swap p = ...`, with its contract. -/
def swap₃_fn : RecFun where
  name := ⟨3, "swap"⟩
  recursive := false
  x := ⟨0, "p"⟩
  body := (.letin ⟨1, "%t2"⟩ (.field (.var ⟨0, "p"⟩) 0) (.letin ⟨2, "%t1"⟩ (.field (.var ⟨0, "p"⟩) 1) (.record [(.var ⟨2, "%t1"⟩), (.var ⟨1, "%t2"⟩)])))
  ρ := []
  spec := swap₃_spec

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₃_body : swap₃_fn.BodyOk .none [swap₃_fn] := by
  intro p₀ μ ⟨p₀_0, p₀_1, hva, hr0, hr1, hpre⟩
  apply Vc.vc_body [(⟨0, "p"⟩, .val)] []
    (fun (r₄_v : Value) (μ' : Store) => ∃ (r₄_0 : Int) (r₄_1 : Int), r₄_v = .record [.int r₄_0, .int r₄_1] ∧ (isSInt 63) r₄_0 ∧ (isSInt 63) r₄_1 ∧ ((r₄_0 = p₀_1) ∧ (r₄_1 = p₀_0)))
    [(⟨3, "swap"⟩, none)] [] [] false
    (.and (.vok (.field 0 (.var ⟨0, "p"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨0, "p"⟩)) (.tmp 0)) (.and (.vok (.field 1 (.var ⟨0, "p"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨0, "p"⟩)) (.tmp 1)) (.forall_ .val (.vgives (.record (.cons (.tmp 1) (.cons (.tmp 0) .nil))) (.tmp 2)) (.post .init [(.tmp 2)]))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₄_0, r₄_1, hres, hq0, hq1, h⟩ => .intro p₀_0 (.intro p₀_1 (.intro r₄_0 (.intro r₄_1 (⟨hva, hres, hr0, hr1, hq0, hq1, h⟩)))))
  kernel_show (((Outcome.isOk (fieldV p₀ 0) = true) ∧ (∀ t0 : Value, ((fieldV p₀ 0) = .ok t0) → ((Outcome.isOk (fieldV p₀ 1) = true) ∧ (∀ t1 : Value, ((fieldV p₀ 1) = .ok t1) → (∀ t2 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t1 (Value.cons t0 Value.nil))))) = .ok t2) → (∃ (r₄_0 : Int) (r₄_1 : Int), t2 = .record [.int r₄_0, .int r₄_1] ∧ (isSInt 63) r₄_0 ∧ (isSInt 63) r₄_1 ∧ ((r₄_0 = p₀_1) ∧ (r₄_1 = p₀_0)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₃_correct : swap₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swap₃_fn]) (.cons .nil swap₃_body) (by simp)

/-- The contract of `height`. -/
def height₉_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (s₅_0_0 : Int) (s₅_0_1 : Int) (s₅_1_0 : Int) (s₅_1_1 : Int), arg0 = .record [.record [.int s₅_0_0, .int s₅_0_1], .record [.int s₅_1_0, .int s₅_1_1]] ∧ (isSInt 63) s₅_0_0 ∧ (isSInt 63) s₅_0_1 ∧ (isSInt 63) s₅_1_0 ∧ (isSInt 63) s₅_1_1 ∧ ((0 ≤ s₅_0_1) ∧ ((s₅_0_1 ≤ s₅_1_1) ∧ (s₅_1_1 ≤ 100)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₅_0_0 : Int) (s₅_0_1 : Int) (s₅_1_0 : Int) (s₅_1_1 : Int) (r₁₀ : Int), arg0 = .record [.record [.int s₅_0_0, .int s₅_0_1], .record [.int s₅_1_0, .int s₅_1_1]] ∧ res = .int r₁₀ ∧ (isSInt 63) s₅_0_0 ∧ (isSInt 63) s₅_0_1 ∧ (isSInt 63) s₅_1_0 ∧ (isSInt 63) s₅_1_1 ∧ ((isSInt 63) r₁₀) ∧ (r₁₀ = (s₅_1_1 - s₅_0_1))
      | _, _, _, _ => False }

/-- `let height s = ...`, with its contract. -/
def height₉_fn : RecFun where
  name := ⟨9, "height"⟩
  recursive := false
  x := ⟨5, "s"⟩
  body := (.letin ⟨6, "%t4"⟩ (.field (.field (.var ⟨5, "s"⟩) 0) 1) (.letin ⟨7, "%t3"⟩ (.field (.field (.var ⟨5, "s"⟩) 1) 1) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨7, "%t3"⟩) (.var ⟨6, "%t4"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := [(⟨3, "swap"⟩, swap₃_fn.clos)]
  spec := height₉_spec

/-- The result of `height` is an integer. -/
theorem height₉_gives : height₉_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [height₉_spec] at h
  split at h
  · obtain ⟨_, _, _, _, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `height`. If the proof fails, write one by hand. -/
theorem height₉_body : height₉_fn.BodyOk .none [height₉_fn, swap₃_fn] := by
  intro s₅ μ ⟨s₅_0_0, s₅_0_1, s₅_1_0, s₅_1_1, hva, hr0, hr1, hr2, hr3, hpre⟩
  apply Vc.vc_body [(⟨5, "s"⟩, .val)] []
    (fun (r₁₀_v : Value) (μ' : Store) => ∃ (r₁₀ : Int), r₁₀_v = .int r₁₀ ∧ ((isSInt 63) r₁₀) ∧ (r₁₀ = (s₅_1_1 - s₅_0_1)))
    [(⟨9, "height"⟩, none), (⟨3, "swap"⟩, none)] [] [] true
    (.and (.vok (.field 0 (.var ⟨5, "s"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨5, "s"⟩)) (.tmp 0)) (.and (.vok (.field 1 (.tmp 0))) (.forall_ .val (.vgives (.field 1 (.tmp 0)) (.tmp 1)) (.and (.vok (.field 1 (.var ⟨5, "s"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨5, "s"⟩)) (.tmp 2)) (.and (.vok (.field 1 (.tmp 2))) (.forall_ .val (.vgives (.field 1 (.tmp 2)) (.tmp 3)) (.and (.isInt (.tmp 3)) (.forall_ .int (.veq (.tmp 3) (.int (.tmp 4))) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 5))) (.forall_ .int (.eq (.tmp 6) (.sub (.tmp 4) (.tmp 5))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 6)) (.le (.tmp 6) (.lit 4611686018427387903))) (.post .init [(.int (.tmp 6))])))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₁₀, hres, h⟩ => .intro s₅_0_0 (.intro s₅_0_1 (.intro s₅_1_0 (.intro s₅_1_1 (.intro r₁₀ (⟨hva, hres, hr0, hr1, hr2, hr3, h⟩))))))
  kernel_show (((Outcome.isOk (fieldV s₅ 0) = true) ∧ (∀ t0 : Value, ((fieldV s₅ 0) = .ok t0) → ((Outcome.isOk (fieldV t0 1) = true) ∧ (∀ t1 : Value, ((fieldV t0 1) = .ok t1) → ((Outcome.isOk (fieldV s₅ 1) = true) ∧ (∀ t2 : Value, ((fieldV s₅ 1) = .ok t2) → ((Outcome.isOk (fieldV t2 1) = true) ∧ (∀ t3 : Value, ((fieldV t2 1) = .ok t3) → ((Value.isInt t3 = true) ∧ (∀ t4 : Int, (t3 = (Value.int t4)) → ((Value.isInt t1 = true) ∧ (∀ t5 : Int, (t1 = (Value.int t5)) → (∀ t6 : Int, (t6 = (t4 - t5)) → ((((-4611686018427387904 : Int) ≤ t6) ∧ (t6 ≤ (4611686018427387903 : Int))) ∧ (∃ (r₁₀ : Int), (Value.int t6) = .int r₁₀ ∧ ((isSInt 63) r₁₀) ∧ (r₁₀ = (s₅_1_1 - s₅_0_1))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 hr2 hr3 ⊢
  all_goals split_omega

/-- `height` meets its contract: every call of `height` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem height₉_correct : height₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [height₉_fn, swap₃_fn]) (.cons (.cons .nil swap₃_body) height₉_body) (by simp)

/-- The proof obligation of the top-level expression `(let q = (swap {1; 2}) in (let _ = (let %t8 = (height {q; {0; 5}}) in (let %t7 = (let %t6 = q.1 in (let %t5 = (let %r = (q.0 * 10) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)) in (let %r = (%t5 + %t6) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t7 + %t8) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [height₉_fn, swap₃_fn] (.letin ⟨11, "q"⟩ (.app (.var ⟨3, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨19, "_"⟩ (.letin ⟨12, "%t8"⟩ (.app (.var ⟨9, "height"⟩) (.record [(.var ⟨11, "q"⟩), (.record [(.int 0), (.int 5)])])) (.letin ⟨17, "%t7"⟩ (.letin ⟨13, "%t6"⟩ (.field (.var ⟨11, "q"⟩) 1) (.letin ⟨15, "%t5"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨11, "q"⟩) 0) (.int 10)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "%t5"⟩) (.var ⟨13, "%t6"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨17, "%t7"⟩) (.var ⟨12, "%t8"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit)) (fun _ _ => True) [(⟨9, "height"⟩, height₉_fn.clos), (⟨3, "swap"⟩, swap₃_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨9, "height"⟩, some ⟨1, [], .int⟩), (⟨3, "swap"⟩, some ⟨1, [], .val⟩)] [] []
    (.forall_ .val (.vgives (.record (.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))) (.tmp 0)) (.and (.pre ⟨3, "swap"⟩ [(.tmp 0)] .init) (.forall_ .val .tt (.forall_ .store (.postOf ⟨3, "swap"⟩ [(.tmp 0)] .init (.tmp 1) (.tmp 2)) (.forall_ .val (.vgives (.record (.cons (.int (.lit 0)) (.cons (.int (.lit 5)) .nil))) (.tmp 3)) (.forall_ .val (.vgives (.record (.cons (.tmp 1) (.cons (.tmp 3) .nil))) (.tmp 4)) (.and (.pre ⟨9, "height"⟩ [(.tmp 4)] (.tmp 2)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨9, "height"⟩ [(.tmp 4)] (.tmp 2) (.int (.tmp 5)) (.tmp 6)) (.forall_ .int (.eq (.tmp 7) (.tmp 5)) (.and (.vok (.field 1 (.tmp 1))) (.forall_ .val (.vgives (.field 1 (.tmp 1)) (.tmp 8)) (.and (.vok (.field 0 (.tmp 1))) (.forall_ .val (.vgives (.field 0 (.tmp 1)) (.tmp 9)) (.and (.isInt (.tmp 9)) (.forall_ .int (.veq (.tmp 9) (.int (.tmp 10))) (.forall_ .int (.eq (.tmp 11) (.mul (.tmp 10) (.lit 10))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 11)) (.le (.tmp 11) (.lit 4611686018427387903))) (.forall_ .int (.eq (.tmp 12) (.tmp 11)) (.and (.isInt (.tmp 8)) (.forall_ .int (.veq (.tmp 8) (.int (.tmp 13))) (.forall_ .int (.eq (.tmp 14) (.add (.tmp 12) (.tmp 13))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 14)) (.le (.tmp 14) (.lit 4611686018427387903))) (.forall_ .int (.eq (.tmp 15) (.tmp 14)) (.forall_ .int (.eq (.tmp 16) (.add (.tmp 15) (.tmp 7))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 16)) (.le (.tmp 16) (.lit 4611686018427387903))) (.forall_ .int (.eq (.tmp 17) (.tmp 16)) (.post (.tmp 6) []))))))))))))))))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, height₉_gives⟩, rfl, ⟨rfl, rfl, rfl, trivial⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show (∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil))))) = .ok t0) → ((swap₃_spec.pre [t0] (μ)) ∧ (∀ t1 : Value, True → (∀ t2 : Store, (swap₃_spec.post [t0] (μ) t1 (t2)) → (∀ t3 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (5 : Int)) Value.nil))))) = .ok t3) → (∀ t4 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t1 (Value.cons t3 Value.nil))))) = .ok t4) → ((height₉_spec.pre [t4] (t2)) ∧ (∀ t5 : Int, True → (∀ t6 : Store, (height₉_spec.post [t4] (t2) (Value.int t5) (t6)) → (∀ t7 : Int, (t7 = t5) → ((Outcome.isOk (fieldV t1 1) = true) ∧ (∀ t8 : Value, ((fieldV t1 1) = .ok t8) → ((Outcome.isOk (fieldV t1 0) = true) ∧ (∀ t9 : Value, ((fieldV t1 0) = .ok t9) → ((Value.isInt t9 = true) ∧ (∀ t10 : Int, (t9 = (Value.int t10)) → (∀ t11 : Int, (t11 = (t10 * (10 : Int))) → ((((-4611686018427387904 : Int) ≤ t11) ∧ (t11 ≤ (4611686018427387903 : Int))) ∧ (∀ t12 : Int, (t12 = t11) → ((Value.isInt t8 = true) ∧ (∀ t13 : Int, (t8 = (Value.int t13)) → (∀ t14 : Int, (t14 = (t12 + t13)) → ((((-4611686018427387904 : Int) ≤ t14) ∧ (t14 ≤ (4611686018427387903 : Int))) ∧ (∀ t15 : Int, (t15 = t14) → (∀ t16 : Int, (t16 = (t15 + t7)) → ((((-4611686018427387904 : Int) ≤ t16) ∧ (t16 ≤ (4611686018427387903 : Int))) ∧ (∀ t17 : Int, (t17 = t16) → True)))))))))))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, height₉_spec, swap₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let q = (swap {1; 2}) in (let _ = (let %t8 = (height {q; {0; 5}}) in (let %t7 = (let %t6 = q.1 in (let %t5 = (let %r = (q.0 * 10) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)) in (let %r = (%t5 + %t6) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t7 + %t8) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨11, "q"⟩ (.app (.var ⟨3, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨19, "_"⟩ (.letin ⟨12, "%t8"⟩ (.app (.var ⟨9, "height"⟩) (.record [(.var ⟨11, "q"⟩), (.record [(.int 0), (.int 5)])])) (.letin ⟨17, "%t7"⟩ (.letin ⟨13, "%t6"⟩ (.field (.var ⟨11, "q"⟩) 1) (.letin ⟨15, "%t5"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨11, "q"⟩) 0) (.int 10)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "%t5"⟩) (.var ⟨13, "%t6"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨17, "%t7"⟩) (.var ⟨12, "%t8"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit)) (fun _ _ => True) [(⟨9, "height"⟩, height₉_fn.clos), (⟨3, "swap"⟩, swap₃_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [height₉_fn, swap₃_fn]) (.cons (.cons .nil swap₃_body) height₉_body) (top1_wp μ)
