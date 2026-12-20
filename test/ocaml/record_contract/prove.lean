import Diva.Verify.Vc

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
  intro p₀ μ ⟨p₀_0, p₀_1, hva, hpre⟩
  apply Vc.vc_body_val [] [⟨0, "p"⟩] []
    (fun (r₄ : Value) => ∃ (r₄_0 : Int) (r₄_1 : Int), r₄ = .record [.int r₄_0, .int r₄_1] ∧ ((r₄_0 = p₀_1) ∧ (r₄_1 = p₀_0)))
    [(⟨3, "swap"⟩, none)] [none] [] []
    (.and (.vok (.field 0 (.var ⟨0, "p"⟩))) (.forallVal (.vgives (.field 0 (.var ⟨0, "p"⟩)) (.tmp 0)) (.and (.vok (.field 1 (.var ⟨0, "p"⟩))) (.forallVal (.vgives (.field 1 (.var ⟨0, "p"⟩)) (.tmp 1)) (.forallVal (.vgives (.record (.cons (.tmp 1) (.cons (.tmp 0) .nil))) (.tmp 2)) (.app 0 [(.tmp 2)]))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₄_0, r₄_1, hres, h⟩ => .intro p₀_0 (.intro p₀_1 (.intro r₄_0 (.intro r₄_1 (⟨hva, hres, h⟩)))))
  kernel_show (((Outcome.isOk (fieldV p₀ 0) = true) ∧ (∀ t0 : Value, ((fieldV p₀ 0) = .ok t0) → ((Outcome.isOk (fieldV p₀ 1) = true) ∧ (∀ t1 : Value, ((fieldV p₀ 1) = .ok t1) → (∀ t2 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t1 (Value.cons t0 Value.nil))))) = .ok t2) → (∃ (r₄_0 : Int) (r₄_1 : Int), t2 = .record [.int r₄_0, .int r₄_1] ∧ ((r₄_0 = p₀_1) ∧ (r₄_1 = p₀_0)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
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
  intro s₅ μ ⟨s₅_0_0, s₅_0_1, s₅_1_0, s₅_1_1, hva, hpre⟩
  apply Vc.vc_body [] [⟨5, "s"⟩] []
    (fun r₁₀ : Int => ((-4611686018427387904) ≤ r₁₀) ∧ (r₁₀ ≤ 4611686018427387903) ∧ (r₁₀ = (s₅_1_1 - s₅_0_1)))
    [(⟨9, "height"⟩, none), (⟨3, "swap"⟩, none)] [none, none] [] []
    (.and (.vok (.field 0 (.var ⟨5, "s"⟩))) (.forallVal (.vgives (.field 0 (.var ⟨5, "s"⟩)) (.tmp 0)) (.and (.vok (.field 1 (.tmp 0))) (.forallVal (.vgives (.field 1 (.tmp 0)) (.tmp 1)) (.and (.vok (.field 1 (.var ⟨5, "s"⟩))) (.forallVal (.vgives (.field 1 (.var ⟨5, "s"⟩)) (.tmp 2)) (.and (.vok (.field 1 (.tmp 2))) (.forallVal (.vgives (.field 1 (.tmp 2)) (.tmp 3)) (.and (.isInt (.tmp 3)) (.forallInt (.veq (.tmp 3) (.int (.tmp 4))) (.and (.isInt (.tmp 1)) (.forallInt (.veq (.tmp 1) (.int (.tmp 5))) (.forallInt (.eq (.tmp 6) (.sub (.tmp 4) (.tmp 5))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 6)) (.le (.tmp 6) (.lit 4611686018427387903))) (.app 0 [(.int (.tmp 6))])))))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro s₅_0_0 (.intro s₅_0_1 (.intro s₅_1_0 (.intro s₅_1_1 (.intro r (⟨hva, rfl, h⟩))))))
  kernel_show (((Outcome.isOk (fieldV s₅ 0) = true) ∧ (∀ t0 : Value, ((fieldV s₅ 0) = .ok t0) → ((Outcome.isOk (fieldV t0 1) = true) ∧ (∀ t1 : Value, ((fieldV t0 1) = .ok t1) → ((Outcome.isOk (fieldV s₅ 1) = true) ∧ (∀ t2 : Value, ((fieldV s₅ 1) = .ok t2) → ((Outcome.isOk (fieldV t2 1) = true) ∧ (∀ t3 : Value, ((fieldV t2 1) = .ok t3) → ((Value.isInt t3 = true) ∧ (∀ t4 : Int, (t3 = (Value.int t4)) → ((Value.isInt t1 = true) ∧ (∀ t5 : Int, (t1 = (Value.int t5)) → (∀ t6 : Int, (t6 = (t4 - t5)) → ((((-4611686018427387904 : Int) ≤ t6) ∧ (t6 ≤ (4611686018427387903 : Int))) ∧ (((-4611686018427387904) ≤ t6) ∧ (t6 ≤ 4611686018427387903) ∧ (t6 = (s₅_1_1 - s₅_0_1))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `height` meets its contract: every call of `height` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem height₉_correct : height₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [height₉_fn, swap₃_fn]) (.cons (.cons .nil swap₃_body) height₉_body) (by simp)

/-- The contract of `height` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def height₉_ispec : Vc.IntSpec where
  pre := fun
    | [s₅] => ∃ (s₅_0_0 : Int) (s₅_0_1 : Int) (s₅_1_0 : Int) (s₅_1_1 : Int), s₅ = .record [.record [.int s₅_0_0, .int s₅_0_1], .record [.int s₅_1_0, .int s₅_1_1]] ∧ ((0 ≤ s₅_0_1) ∧ ((s₅_0_1 ≤ s₅_1_1) ∧ (s₅_1_1 ≤ 100)))
    | _ => False
  post := fun
    | [s₅, .int r₁₀] => ∃ (s₅_0_0 : Int) (s₅_0_1 : Int) (s₅_1_0 : Int) (s₅_1_1 : Int), s₅ = .record [.record [.int s₅_0_0, .int s₅_0_1], .record [.int s₅_1_0, .int s₅_1_1]] ∧ ((-4611686018427387904) ≤ r₁₀) ∧ (r₁₀ ≤ 4611686018427387903) ∧ (r₁₀ = (s₅_1_1 - s₅_0_1))
    | _ => False

/-- `height₉_ispec` says what the contract of `height` says. -/
theorem height₉_link : height₉_ispec.Link height₉_fn.spec := by
  constructor
  · intro vs _ h
    simp only [height₉_ispec] at h
    split at h
    · obtain ⟨_, _, _, _, hr0, h⟩ := h
      exact ⟨_, _, _, _, hr0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [height₉_ispec] at hp
    split at hp
    · obtain ⟨_, _, _, _, r, h0, hv, h⟩ := h
      exact ⟨r, hv, _, _, _, _, h0, h⟩
    · exact hp.elim

/-- The contract of `swap` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def swap₃_ispec : Vc.IntSpec where
  pre := fun
    | [p₀] => ∃ (p₀_0 : Int) (p₀_1 : Int), p₀ = .record [.int p₀_0, .int p₀_1] ∧ ((0 ≤ p₀_0) ∧ ((p₀_0 ≤ 100) ∧ ((0 ≤ p₀_1) ∧ (p₀_1 ≤ 100))))
    | _ => False
  post := fun
    | [p₀, r₄] => ∃ (p₀_0 : Int) (p₀_1 : Int) (r₄_0 : Int) (r₄_1 : Int), p₀ = .record [.int p₀_0, .int p₀_1] ∧ r₄ = .record [.int r₄_0, .int r₄_1] ∧ ((r₄_0 = p₀_1) ∧ (r₄_1 = p₀_0))
    | _ => False
  res := .value

/-- `swap₃_ispec` says what the contract of `swap` says. -/
theorem swap₃_link : swap₃_ispec.Link swap₃_fn.spec := by
  constructor
  · intro vs _ h
    simp only [swap₃_ispec] at h
    split at h
    · obtain ⟨_, _, hr0, h⟩ := h
      exact ⟨_, _, hr0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [swap₃_ispec] at hp
    split at hp
    · obtain ⟨_, _, _, _, h0, hv, h⟩ := h
      exact ⟨_, _, _, _, h0, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let q = (swap {1; 2}) in (let _ = (let %t8 = (height {q; {0; 5}}) in (let %t7 = (let %t6 = q.1 in (let %t5 = (let %r = (q.0 * 10) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)) in (let %r = (%t5 + %t6) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t7 + %t8) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [height₉_fn, swap₃_fn] (.letin ⟨11, "q"⟩ (.app (.var ⟨3, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨19, "_"⟩ (.letin ⟨12, "%t8"⟩ (.app (.var ⟨9, "height"⟩) (.record [(.var ⟨11, "q"⟩), (.record [(.int 0), (.int 5)])])) (.letin ⟨17, "%t7"⟩ (.letin ⟨13, "%t6"⟩ (.field (.var ⟨11, "q"⟩) 1) (.letin ⟨15, "%t5"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨11, "q"⟩) 0) (.int 10)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "%t5"⟩) (.var ⟨13, "%t6"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨17, "%t7"⟩) (.var ⟨12, "%t8"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit)) (fun _ _ => True) [(⟨9, "height"⟩, height₉_fn.clos), (⟨3, "swap"⟩, swap₃_fn.clos)] μ := by
  apply Vc.vc_top [(⟨9, "height"⟩, some 1), (⟨3, "swap"⟩, some 1)] [some height₉_ispec, some swap₃_ispec]
    (.forallVal (.vgives (.record (.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))) (.tmp 0)) (.and (.app 3 [(.tmp 0)]) (.forallVal (.app 4 [(.tmp 0), (.tmp 1)]) (.forallVal (.vgives (.record (.cons (.int (.lit 0)) (.cons (.int (.lit 5)) .nil))) (.tmp 2)) (.forallVal (.vgives (.record (.cons (.tmp 1) (.cons (.tmp 2) .nil))) (.tmp 3)) (.and (.app 1 [(.tmp 3)]) (.forallInt (.app 2 [(.tmp 3), (.int (.tmp 4))]) (.forallInt (.eq (.tmp 5) (.tmp 4)) (.and (.vok (.field 1 (.tmp 1))) (.forallVal (.vgives (.field 1 (.tmp 1)) (.tmp 6)) (.and (.vok (.field 0 (.tmp 1))) (.forallVal (.vgives (.field 0 (.tmp 1)) (.tmp 7)) (.and (.isInt (.tmp 7)) (.forallInt (.veq (.tmp 7) (.int (.tmp 8))) (.forallInt (.eq (.tmp 9) (.mul (.tmp 8) (.lit 10))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 9)) (.le (.tmp 9) (.lit 4611686018427387903))) (.forallInt (.eq (.tmp 10) (.tmp 9)) (.and (.isInt (.tmp 6)) (.forallInt (.veq (.tmp 6) (.int (.tmp 11))) (.forallInt (.eq (.tmp 12) (.add (.tmp 10) (.tmp 11))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 12)) (.le (.tmp 12) (.lit 4611686018427387903))) (.forallInt (.eq (.tmp 13) (.tmp 12)) (.forallInt (.eq (.tmp 14) (.add (.tmp 13) (.tmp 5))) (.and (.le (.lit (-4611686018427387904)) (.tmp 14)) (.le (.tmp 14) (.lit 4611686018427387903))))))))))))))))))))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨height₉_link, swap₃_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil))))) = .ok t0) → ((∃ (p₀_0 : Int) (p₀_1 : Int), t0 = .record [.int p₀_0, .int p₀_1] ∧ ((0 ≤ p₀_0) ∧ ((p₀_0 ≤ 100) ∧ ((0 ≤ p₀_1) ∧ (p₀_1 ≤ 100))))) ∧ (∀ t1 : Value, (∃ (p₀_0 : Int) (p₀_1 : Int) (r₄_0 : Int) (r₄_1 : Int), t0 = .record [.int p₀_0, .int p₀_1] ∧ t1 = .record [.int r₄_0, .int r₄_1] ∧ ((r₄_0 = p₀_1) ∧ (r₄_1 = p₀_0))) → (∀ t2 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (5 : Int)) Value.nil))))) = .ok t2) → (∀ t3 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t1 (Value.cons t2 Value.nil))))) = .ok t3) → ((∃ (s₅_0_0 : Int) (s₅_0_1 : Int) (s₅_1_0 : Int) (s₅_1_1 : Int), t3 = .record [.record [.int s₅_0_0, .int s₅_0_1], .record [.int s₅_1_0, .int s₅_1_1]] ∧ ((0 ≤ s₅_0_1) ∧ ((s₅_0_1 ≤ s₅_1_1) ∧ (s₅_1_1 ≤ 100)))) ∧ (∀ t4 : Int, (∃ (s₅_0_0 : Int) (s₅_0_1 : Int) (s₅_1_0 : Int) (s₅_1_1 : Int), t3 = .record [.record [.int s₅_0_0, .int s₅_0_1], .record [.int s₅_1_0, .int s₅_1_1]] ∧ ((-4611686018427387904) ≤ t4) ∧ (t4 ≤ 4611686018427387903) ∧ (t4 = (s₅_1_1 - s₅_0_1))) → (∀ t5 : Int, (t5 = t4) → ((Outcome.isOk (fieldV t1 1) = true) ∧ (∀ t6 : Value, ((fieldV t1 1) = .ok t6) → ((Outcome.isOk (fieldV t1 0) = true) ∧ (∀ t7 : Value, ((fieldV t1 0) = .ok t7) → ((Value.isInt t7 = true) ∧ (∀ t8 : Int, (t7 = (Value.int t8)) → (∀ t9 : Int, (t9 = (t8 * (10 : Int))) → ((((-4611686018427387904 : Int) ≤ t9) ∧ (t9 ≤ (4611686018427387903 : Int))) ∧ (∀ t10 : Int, (t10 = t9) → ((Value.isInt t6 = true) ∧ (∀ t11 : Int, (t6 = (Value.int t11)) → (∀ t12 : Int, (t12 = (t10 + t11)) → ((((-4611686018427387904 : Int) ≤ t12) ∧ (t12 ≤ (4611686018427387903 : Int))) ∧ (∀ t13 : Int, (t13 = t12) → (∀ t14 : Int, (t14 = (t13 + t5)) → (((-4611686018427387904 : Int) ≤ t14) ∧ (t14 ≤ (4611686018427387903 : Int))))))))))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let q = (swap {1; 2}) in (let _ = (let %t8 = (height {q; {0; 5}}) in (let %t7 = (let %t6 = q.1 in (let %t5 = (let %r = (q.0 * 10) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)) in (let %r = (%t5 + %t6) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t7 + %t8) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨11, "q"⟩ (.app (.var ⟨3, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨19, "_"⟩ (.letin ⟨12, "%t8"⟩ (.app (.var ⟨9, "height"⟩) (.record [(.var ⟨11, "q"⟩), (.record [(.int 0), (.int 5)])])) (.letin ⟨17, "%t7"⟩ (.letin ⟨13, "%t6"⟩ (.field (.var ⟨11, "q"⟩) 1) (.letin ⟨15, "%t5"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨11, "q"⟩) 0) (.int 10)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "%t5"⟩) (.var ⟨13, "%t6"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨17, "%t7"⟩) (.var ⟨12, "%t8"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit)) (fun _ _ => True) [(⟨9, "height"⟩, height₉_fn.clos), (⟨3, "swap"⟩, swap₃_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [height₉_fn, swap₃_fn]) (.cons (.cons .nil swap₃_body) height₉_body) (top1_wp μ)
