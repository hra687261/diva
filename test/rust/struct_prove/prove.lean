import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `sum`. -/
def sum₄_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ (isSInt32 a₀) ∧ ((a₀ > 0) ∧ (a₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (a₀ : Int) («%result₅» : Int), μ <+: μ' ∧ arg0 = .int a₀ ∧ res = .int «%result₅» ∧ (isSInt32 «%result₅») ∧ («%result₅» = ((2 * a₀) + 2))
      | _, _, _, _ => False }

/-- `let sum a = ...`, with its contract. -/
def sum₄_fn : RecFun where
  name := ⟨4, "sum"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.letin ⟨1, "p"⟩ (.record [(.var ⟨0, "a"⟩), (.int 2)]) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨1, "p"⟩) 0) (.field (.var ⟨1, "p"⟩) 0)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨1, "p"⟩) 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := []
  spec := sum₄_spec

/-- The result of `sum` is an integer. -/
theorem sum₄_gives : sum₄_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sum₄_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₄_body : sum₄_fn.BodyOk .none [sum₄_fn] := by
  intro va μ ⟨a₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨0, "a"⟩, .int)] []
    (fun («%result₅_v» : Value) (μ' : Store) => ∃ («%result₅» : Int), «%result₅_v» = .int «%result₅» ∧ μ <+: μ' ∧ (isSInt32 «%result₅») ∧ («%result₅» = ((2 * a₀) + 2)))
    [(⟨4, "sum"⟩, none)] [] [] true
    (.forall_ .val (.vgives (.record (.cons (.int (.var ⟨0, "a"⟩)) (.cons (.int (.lit 2)) .nil))) (.tmp 0)) (.and (.vok (.field 0 (.tmp 0))) (.forall_ .val (.vgives (.field 0 (.tmp 0)) (.tmp 1)) (.and (.vok (.field 0 (.tmp 0))) (.forall_ .val (.vgives (.field 0 (.tmp 0)) (.tmp 2)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 3))) (.and (.isInt (.tmp 2)) (.forall_ .int (.veq (.tmp 2) (.int (.tmp 4))) (.forall_ .int (.eq (.tmp 5) (.add (.tmp 3) (.tmp 4))) (.and (.and (.le (.lit (-2147483648)) (.tmp 5)) (.le (.tmp 5) (.lit 2147483647))) (.and (.vok (.field 1 (.tmp 0))) (.forall_ .val (.vgives (.field 1 (.tmp 0)) (.tmp 6)) (.and (.isInt (.tmp 6)) (.forall_ .int (.veq (.tmp 6) (.int (.tmp 7))) (.forall_ .int (.eq (.tmp 8) (.add (.tmp 5) (.tmp 7))) (.and (.and (.le (.lit (-2147483648)) (.tmp 8)) (.le (.tmp 8) (.lit 2147483647))) (.post .init [(.int (.tmp 8))]))))))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₅», hres, hf0, h⟩ => .intro a₀ (.intro «%result₅» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int a₀) (Value.cons (Value.int (2 : Int)) Value.nil))))) = .ok t0) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t1 : Value, ((fieldV t0 0) = .ok t1) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t2 : Value, ((fieldV t0 0) = .ok t2) → ((Value.isInt t1 = true) ∧ (∀ t3 : Int, (t1 = (Value.int t3)) → ((Value.isInt t2 = true) ∧ (∀ t4 : Int, (t2 = (Value.int t4)) → (∀ t5 : Int, (t5 = (t3 + t4)) → ((((-2147483648 : Int) ≤ t5) ∧ (t5 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (fieldV t0 1) = true) ∧ (∀ t6 : Value, ((fieldV t0 1) = .ok t6) → ((Value.isInt t6 = true) ∧ (∀ t7 : Int, (t6 = (Value.int t7)) → (∀ t8 : Int, (t8 = (t5 + t7)) → ((((-2147483648 : Int) ≤ t8) ∧ (t8 ≤ (2147483647 : Int))) ∧ (∃ («%result₅» : Int), (Value.int t8) = .int «%result₅» ∧ μ <+: μ ∧ (isSInt32 «%result₅») ∧ («%result₅» = ((2 * a₀) + 2)))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₄_correct : sum₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₄_fn]) (.cons .nil sum₄_body) (by simp)

/-- The contract of `bump`. -/
def bump₁₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (a₆ : Int), arg0 = .int a₆ ∧ (isSInt32 a₆) ∧ ((a₆ > 0) ∧ (a₆ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (a₆ : Int) («%result₁₁» : Int), μ <+: μ' ∧ arg0 = .int a₆ ∧ res = .int «%result₁₁» ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = (a₆ + 1))
      | _, _, _, _ => False }

/-- `let bump a = ...`, with its contract. -/
def bump₁₀_fn : RecFun where
  name := ⟨10, "bump"⟩
  recursive := false
  x := ⟨6, "a"⟩
  body := (.letin ⟨7, "q"⟩ (.record [(.var ⟨6, "a"⟩), (.int 1)]) (.letin ⟨9, "q"⟩ (.setField (.var ⟨7, "q"⟩) 0 (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨7, "q"⟩) 0) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.field (.var ⟨9, "q"⟩) 0)))
  ρ := [(⟨4, "sum"⟩, sum₄_fn.clos)]
  spec := bump₁₀_spec

/-- The result of `bump` is an integer. -/
theorem bump₁₀_gives : bump₁₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [bump₁₀_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₁₀_body : bump₁₀_fn.BodyOk .none [bump₁₀_fn, sum₄_fn] := by
  intro va μ ⟨a₆, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨6, "a"⟩, .int)] []
    (fun («%result₁₁_v» : Value) (μ' : Store) => ∃ («%result₁₁» : Int), «%result₁₁_v» = .int «%result₁₁» ∧ μ <+: μ' ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = (a₆ + 1)))
    [(⟨10, "bump"⟩, none), (⟨4, "sum"⟩, none)] [] [] true
    (.forall_ .val (.vgives (.record (.cons (.int (.var ⟨6, "a"⟩)) (.cons (.int (.lit 1)) .nil))) (.tmp 0)) (.and (.vok (.field 0 (.tmp 0))) (.forall_ .val (.vgives (.field 0 (.tmp 0)) (.tmp 1)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 2))) (.forall_ .int (.eq (.tmp 3) (.add (.tmp 2) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647))) (.and (.vok (.setField 0 (.tmp 0) (.int (.tmp 3)))) (.forall_ .val (.vgives (.setField 0 (.tmp 0) (.int (.tmp 3))) (.tmp 4)) (.and (.vok (.field 0 (.tmp 4))) (.forall_ .val (.vgives (.field 0 (.tmp 4)) (.tmp 5)) (.and (.isInt (.tmp 5)) (.forall_ .int (.veq (.tmp 5) (.int (.tmp 6))) (.post .init [(.int (.tmp 6))]))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₁₁», hres, hf0, h⟩ => .intro a₆ (.intro «%result₁₁» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int a₆) (Value.cons (Value.int (1 : Int)) Value.nil))))) = .ok t0) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t1 : Value, ((fieldV t0 0) = .ok t1) → ((Value.isInt t1 = true) ∧ (∀ t2 : Int, (t1 = (Value.int t2)) → (∀ t3 : Int, (t3 = (t2 + (1 : Int))) → ((((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (setFieldV t0 0 (Value.int t3)) = true) ∧ (∀ t4 : Value, ((setFieldV t0 0 (Value.int t3)) = .ok t4) → ((Outcome.isOk (fieldV t4 0) = true) ∧ (∀ t5 : Value, ((fieldV t4 0) = .ok t5) → ((Value.isInt t5 = true) ∧ (∀ t6 : Int, (t5 = (Value.int t6)) → (∃ («%result₁₁» : Int), (Value.int t6) = .int «%result₁₁» ∧ μ <+: μ ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = (a₆ + 1)))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₁₀_correct : bump₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump₁₀_fn, sum₄_fn]) (.cons (.cons .nil sum₄_body) bump₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((sum 10) + (bump 1)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [bump₁₀_fn, sum₄_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨4, "sum"⟩) (.int 10)) (.app (.var ⟨10, "bump"⟩) (.int 1))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨10, "bump"⟩, bump₁₀_fn.clos), (⟨4, "sum"⟩, sum₄_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨10, "bump"⟩, some ⟨1, [], .int⟩), (⟨4, "sum"⟩, some ⟨1, [], .int⟩)] [] []
    (.and (.pre ⟨4, "sum"⟩ [(.int (.lit 10))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨4, "sum"⟩ [(.int (.lit 10))] .init (.int (.tmp 0)) (.tmp 1)) (.and (.pre ⟨10, "bump"⟩ [(.int (.lit 1))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨10, "bump"⟩ [(.int (.lit 1))] (.tmp 1) (.int (.tmp 2)) (.tmp 3)) (.forall_ .int (.eq (.tmp 4) (.add (.tmp 0) (.tmp 2))) (.and (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647))) (.post (.tmp 3) [])))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, bump₁₀_gives⟩, rfl, ⟨rfl, rfl, rfl, sum₄_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((sum₄_spec.pre [(Value.int (10 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (sum₄_spec.post [(Value.int (10 : Int))] (μ) (Value.int t0) (t1)) → ((bump₁₀_spec.pre [(Value.int (1 : Int))] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (bump₁₀_spec.post [(Value.int (1 : Int))] (t1) (Value.int t2) (t3)) → (∀ t4 : Int, (t4 = (t0 + t2)) → ((((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int))) ∧ True))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, bump₁₀_spec, sum₄_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let %r = ((sum 10) + (bump 1)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨4, "sum"⟩) (.int 10)) (.app (.var ⟨10, "bump"⟩) (.int 1))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨10, "bump"⟩, bump₁₀_fn.clos), (⟨4, "sum"⟩, sum₄_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [bump₁₀_fn, sum₄_fn]) (.cons (.cons .nil sum₄_body) bump₁₀_body) (top1_wp μ)
