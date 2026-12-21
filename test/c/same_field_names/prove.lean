import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `swap`. -/
def swap₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (p₀_0 : Int) (p₀_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ (((0 ≤ p₀_0) ∧ (p₀_0 ≤ 10)) ∧ ((0 ≤ p₀_1) ∧ (p₀_1 ≤ 10)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₀_0 : Int) (p₀_1 : Int) (result₃_0 : Int) (result₃_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ res = .record [.int result₃_0, .int result₃_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ isSInt32 result₃_0 ∧ isSInt32 result₃_1 ∧ ((result₃_1 = p₀_0) ∧ (result₃_0 = p₀_1))
      | _, _, _, _ => False }

/-- `let swap p = ...`, with its contract. -/
def swap₂_fn : RecFun where
  name := ⟨2, "swap"⟩
  recursive := false
  x := ⟨0, "p"⟩
  body := (.letin ⟨1, "q"⟩ (.record [(.field (.var ⟨0, "p"⟩) 1), (.field (.var ⟨0, "p"⟩) 0)]) (.var ⟨1, "q"⟩))
  ρ := []
  spec := swap₂_spec

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₂_body : swap₂_fn.BodyOk .none [swap₂_fn] := by
  intro p₀ μ ⟨p₀_0, p₀_1, hva, hr0, hr1, hpre⟩
  apply Vc.vc_body [] [⟨0, "p"⟩] [] []
    (fun (result₃_v : Value) (μ' : Store) => ∃ (result₃_0 : Int) (result₃_1 : Int), result₃_v = .record [.int result₃_0, .int result₃_1] ∧ isSInt32 result₃_0 ∧ isSInt32 result₃_1 ∧ ((result₃_1 = p₀_0) ∧ (result₃_0 = p₀_1)))
    [(⟨2, "swap"⟩, none)] [.value] [] [] false
    (.and (.vok (.field 1 (.var ⟨0, "p"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨0, "p"⟩)) (.tmp 0)) (.and (.vok (.field 0 (.var ⟨0, "p"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨0, "p"⟩)) (.tmp 1)) (.forall_ .val (.vgives (.record (.cons (.tmp 0) (.cons (.tmp 1) .nil))) (.tmp 2)) (.post .init [(.tmp 2)]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₃_0, result₃_1, hres, hq0, hq1, h⟩ => .intro p₀_0 (.intro p₀_1 (.intro result₃_0 (.intro result₃_1 (⟨hva, hres, hr0, hr1, hq0, hq1, h⟩)))))
  kernel_show (((Outcome.isOk (fieldV p₀ 1) = true) ∧ (∀ t0 : Value, ((fieldV p₀ 1) = .ok t0) → ((Outcome.isOk (fieldV p₀ 0) = true) ∧ (∀ t1 : Value, ((fieldV p₀ 0) = .ok t1) → (∀ t2 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons t1 Value.nil))))) = .ok t2) → (∃ (result₃_0 : Int) (result₃_1 : Int), t2 = .record [.int result₃_0, .int result₃_1] ∧ isSInt32 result₃_0 ∧ isSInt32 result₃_1 ∧ ((result₃_1 = p₀_0) ∧ (result₃_0 = p₀_1)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₂_correct : swap₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swap₂_fn]) (.cons .nil swap₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let p = {1; 2} in (let q = (swap p) in (let %r = ((let %r = (q.1 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [swap₂_fn] (.letin ⟨4, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨5, "q"⟩ (.app (.var ⟨2, "swap"⟩) (.var ⟨4, "p"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨5, "q"⟩) 1) (.int 10)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨5, "q"⟩) 0)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨2, "swap"⟩, swap₂_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨2, "swap"⟩, some 1)] [.value] [] []
    (.forall_ .val (.vgives (.record (.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))) (.tmp 0)) (.and (.pre 0 [(.tmp 0)] .init) (.forall_ .val .tt (.forall_ .store (.postOf 0 [(.tmp 0)] .init (.tmp 1) (.tmp 2)) (.and (.vok (.field 1 (.tmp 1))) (.forall_ .val (.vgives (.field 1 (.tmp 1)) (.tmp 3)) (.and (.isInt (.tmp 3)) (.forall_ .int (.veq (.tmp 3) (.int (.tmp 4))) (.forall_ .int (.eq (.tmp 5) (.mul (.tmp 4) (.lit 10))) (.and (.and (.le (.lit (-2147483648)) (.tmp 5)) (.le (.tmp 5) (.lit 2147483647))) (.and (.vok (.field 0 (.tmp 1))) (.forall_ .val (.vgives (.field 0 (.tmp 1)) (.tmp 6)) (.and (.isInt (.tmp 6)) (.forall_ .int (.veq (.tmp 6) (.int (.tmp 7))) (.forall_ .int (.eq (.tmp 8) (.add (.tmp 5) (.tmp 7))) (.and (.and (.le (.lit (-2147483648)) (.tmp 8)) (.le (.tmp 8) (.lit 2147483647))) (.post (.tmp 2) [])))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show (∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil))))) = .ok t0) → ((swap₂_spec.pre [t0] (μ)) ∧ (∀ t1 : Value, True → (∀ t2 : Store, (swap₂_spec.post [t0] (μ) t1 (t2)) → ((Outcome.isOk (fieldV t1 1) = true) ∧ (∀ t3 : Value, ((fieldV t1 1) = .ok t3) → ((Value.isInt t3 = true) ∧ (∀ t4 : Int, (t3 = (Value.int t4)) → (∀ t5 : Int, (t5 = (t4 * (10 : Int))) → ((((-2147483648 : Int) ≤ t5) ∧ (t5 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (fieldV t1 0) = true) ∧ (∀ t6 : Value, ((fieldV t1 0) = .ok t6) → ((Value.isInt t6 = true) ∧ (∀ t7 : Int, (t6 = (Value.int t7)) → (∀ t8 : Int, (t8 = (t5 + t7)) → ((((-2147483648 : Int) ≤ t8) ∧ (t8 ≤ (2147483647 : Int))) ∧ True))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, swap₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let p = {1; 2} in (let q = (swap p) in (let %r = ((let %r = (q.1 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨5, "q"⟩ (.app (.var ⟨2, "swap"⟩) (.var ⟨4, "p"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨5, "q"⟩) 1) (.int 10)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨5, "q"⟩) 0)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨2, "swap"⟩, swap₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [swap₂_fn]) (.cons .nil swap₂_body) (top1_wp μ)
