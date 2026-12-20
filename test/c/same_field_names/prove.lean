import Diva.Verify.Vc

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
  intro p₀ μ ⟨p₀_0, p₀_1, hva, hr0, hr1, hpre⟩
  apply Vc.vc_body_val [] [⟨0, "p"⟩] []
    (fun (result₃ : Value) => ∃ (result₃_0 : Int) (result₃_1 : Int), result₃ = .record [.int result₃_0, .int result₃_1] ∧ isSInt32 result₃_0 ∧ isSInt32 result₃_1 ∧ ((result₃_1 = p₀_0) ∧ (result₃_0 = p₀_1)))
    [(⟨2, "swap"⟩, none)] [none] [] []
    (.and (.vok (.field 1 (.var ⟨0, "p"⟩))) (.forallVal (.vgives (.field 1 (.var ⟨0, "p"⟩)) (.tmp 0)) (.and (.vok (.field 0 (.var ⟨0, "p"⟩))) (.forallVal (.vgives (.field 0 (.var ⟨0, "p"⟩)) (.tmp 1)) (.forallVal (.vgives (.record (.cons (.tmp 0) (.cons (.tmp 1) .nil))) (.tmp 2)) (.app 0 [(.tmp 2)]))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₃_0, result₃_1, hres, hq0, hq1, h⟩ => .intro p₀_0 (.intro p₀_1 (.intro result₃_0 (.intro result₃_1 (⟨hva, hres, hr0, hr1, hq0, hq1, h⟩)))))
  kernel_show (((Outcome.isOk (fieldV p₀ 1) = true) ∧ (∀ t0 : Value, ((fieldV p₀ 1) = .ok t0) → ((Outcome.isOk (fieldV p₀ 0) = true) ∧ (∀ t1 : Value, ((fieldV p₀ 0) = .ok t1) → (∀ t2 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons t1 Value.nil))))) = .ok t2) → (∃ (result₃_0 : Int) (result₃_1 : Int), t2 = .record [.int result₃_0, .int result₃_1] ∧ isSInt32 result₃_0 ∧ isSInt32 result₃_1 ∧ ((result₃_1 = p₀_0) ∧ (result₃_0 = p₀_1)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₂_correct : swap₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swap₂_fn]) (.cons .nil swap₂_body) (by simp)

/-- The contract of `swap` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def swap₂_ispec : Vc.IntSpec where
  pre := fun
    | [p₀] => ∃ (p₀_0 : Int) (p₀_1 : Int), p₀ = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ (((0 ≤ p₀_0) ∧ (p₀_0 ≤ 10)) ∧ ((0 ≤ p₀_1) ∧ (p₀_1 ≤ 10)))
    | _ => False
  post := fun
    | [p₀, result₃] => ∃ (p₀_0 : Int) (p₀_1 : Int) (result₃_0 : Int) (result₃_1 : Int), p₀ = .record [.int p₀_0, .int p₀_1] ∧ result₃ = .record [.int result₃_0, .int result₃_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ isSInt32 result₃_0 ∧ isSInt32 result₃_1 ∧ ((result₃_1 = p₀_0) ∧ (result₃_0 = p₀_1))
    | _ => False
  res := .value

/-- `swap₂_ispec` says what the contract of `swap` says. -/
theorem swap₂_link : swap₂_ispec.Link swap₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [swap₂_ispec] at h
    split at h
    · obtain ⟨_, _, hr0, h⟩ := h
      exact ⟨_, _, hr0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [swap₂_ispec] at hp
    split at hp
    · obtain ⟨_, _, _, _, h0, hv, h⟩ := h
      exact ⟨_, _, _, _, h0, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let p = {1; 2} in (let q = (swap p) in (let %r = ((let %r = (q.1 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [swap₂_fn] (.letin ⟨4, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨5, "q"⟩ (.app (.var ⟨2, "swap"⟩) (.var ⟨4, "p"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨5, "q"⟩) 1) (.int 10)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨5, "q"⟩) 0)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨2, "swap"⟩, swap₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨2, "swap"⟩, some 1)] [some swap₂_ispec]
    (.forallVal (.vgives (.record (.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))) (.tmp 0)) (.and (.app 1 [(.tmp 0)]) (.forallVal (.app 2 [(.tmp 0), (.tmp 1)]) (.and (.vok (.field 1 (.tmp 1))) (.forallVal (.vgives (.field 1 (.tmp 1)) (.tmp 2)) (.and (.isInt (.tmp 2)) (.forallInt (.veq (.tmp 2) (.int (.tmp 3))) (.forallInt (.eq (.tmp 4) (.mul (.tmp 3) (.lit 10))) (.and (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647))) (.and (.vok (.field 0 (.tmp 1))) (.forallVal (.vgives (.field 0 (.tmp 1)) (.tmp 5)) (.and (.isInt (.tmp 5)) (.forallInt (.veq (.tmp 5) (.int (.tmp 6))) (.forallInt (.eq (.tmp 7) (.add (.tmp 4) (.tmp 6))) (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647)))))))))))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨swap₂_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil))))) = .ok t0) → ((∃ (p₀_0 : Int) (p₀_1 : Int), t0 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ (((0 ≤ p₀_0) ∧ (p₀_0 ≤ 10)) ∧ ((0 ≤ p₀_1) ∧ (p₀_1 ≤ 10)))) ∧ (∀ t1 : Value, (∃ (p₀_0 : Int) (p₀_1 : Int) (result₃_0 : Int) (result₃_1 : Int), t0 = .record [.int p₀_0, .int p₀_1] ∧ t1 = .record [.int result₃_0, .int result₃_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ isSInt32 result₃_0 ∧ isSInt32 result₃_1 ∧ ((result₃_1 = p₀_0) ∧ (result₃_0 = p₀_1))) → ((Outcome.isOk (fieldV t1 1) = true) ∧ (∀ t2 : Value, ((fieldV t1 1) = .ok t2) → ((Value.isInt t2 = true) ∧ (∀ t3 : Int, (t2 = (Value.int t3)) → (∀ t4 : Int, (t4 = (t3 * (10 : Int))) → ((((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (fieldV t1 0) = true) ∧ (∀ t5 : Value, ((fieldV t1 0) = .ok t5) → ((Value.isInt t5 = true) ∧ (∀ t6 : Int, (t5 = (Value.int t6)) → (∀ t7 : Int, (t7 = (t4 + t6)) → (((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int)))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let p = {1; 2} in (let q = (swap p) in (let %r = ((let %r = (q.1 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨5, "q"⟩ (.app (.var ⟨2, "swap"⟩) (.var ⟨4, "p"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨5, "q"⟩) 1) (.int 10)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨5, "q"⟩) 0)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨2, "swap"⟩, swap₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [swap₂_fn]) (.cons .nil swap₂_body) (top1_wp μ)
