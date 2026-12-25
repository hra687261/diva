import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `mark`. -/
def mark₁₁_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], μ => ∃ (d₀_0 : Diva.Value) (d₀_1 : Int) (d₀_2 : Int) (s₁_0 : Diva.Value) (s₁_1 : Int) (s₁_2 : Int), arg0 = .record [d₀_0, .int d₀_1, .int d₀_2] ∧ arg1 = .record [s₁_0, .int s₁_1, .int s₁_2] ∧ isUInt64 d₀_1 ∧ isUInt64 d₀_2 ∧ isUInt64 s₁_1 ∧ isUInt64 s₁_2 ∧ Diva.Store.elemsIn μ d₀_0 (fun x => isSInt32 x) ∧ Diva.Store.elemsIn μ s₁_0 (fun x => isSInt32 x) ∧ ((d₀_1 + d₀_2) ≤ (Diva.Store.alen μ d₀_0)) ∧ ((s₁_1 + s₁_2) ≤ (Diva.Store.alen μ s₁_0)) ∧ ((¬ (d₀_0 = s₁_0)) ∨ (((d₀_1 + d₀_2) ≤ s₁_1) ∨ ((s₁_1 + s₁_2) ≤ d₀_1))) ∧ ((d₀_2 > 0) ∧ (s₁_2 > 0))
      | _, _ => False
    post := fun
      | [arg0, arg1], μ, _, μ' => ∃ (d₀_0 : Diva.Value) (d₀_1 : Int) (d₀_2 : Int) (s₁_0 : Diva.Value) (s₁_1 : Int) (s₁_2 : Int), Diva.Store.frame μ μ' [d₀_0] ∧ Diva.Store.elemsIn μ' d₀_0 (fun x => isSInt32 x) ∧ Diva.Store.elemsIn μ' s₁_0 (fun x => isSInt32 x) ∧ arg0 = .record [d₀_0, .int d₀_1, .int d₀_2] ∧ arg1 = .record [s₁_0, .int s₁_1, .int s₁_2] ∧ isUInt64 d₀_1 ∧ isUInt64 d₀_2 ∧ isUInt64 s₁_1 ∧ isUInt64 s₁_2 ∧ (((0 ≤ 0) ∧ (0 < d₀_2)) ∧ ((¬ ((Diva.Store.elem μ' d₀_0 (d₀_1 + 0)) = 9)) ∨ (((0 ≤ 0) ∧ (0 < s₁_2)) ∧ ((0 ≤ 0) ∧ (0 < s₁_2))))) ∧ (((Diva.Store.elem μ' d₀_0 (d₀_1 + 0)) = 9) ∧ ((Diva.Store.elem μ' s₁_0 (s₁_1 + 0)) = (Diva.Store.elem μ s₁_0 (s₁_1 + 0))))
      | _, _, _, _ => False }

/-- `let mark d s = ...`, with its contract. -/
def mark₁₁_fn : RecFun where
  name := ⟨11, "mark"⟩
  recursive := false
  x := ⟨0, "d"⟩
  rest := [⟨1, "s"⟩]
  body := (.letin ⟨2, "%v"⟩ (.int 9) (.letin ⟨3, "%s"⟩ (.var ⟨0, "d"⟩) (.letin ⟨4, "%i"⟩ (.int 0) (.letin ⟨5, "%l"⟩ (.field (.var ⟨3, "%s"⟩) 2) (.letin ⟨6, "_"⟩ (.assert (.binop .lt (.var ⟨4, "%i"⟩) (.var ⟨5, "%l"⟩))) (.letin ⟨10, "_"⟩ (.letin ⟨7, "%v"⟩ (.var ⟨2, "%v"⟩) (.letin ⟨8, "%a"⟩ (.field (.var ⟨3, "%s"⟩) 0) (.letin ⟨9, "%i"⟩ (.binop .add (.field (.var ⟨3, "%s"⟩) 1) (.var ⟨4, "%i"⟩)) (.set (.var ⟨8, "%a"⟩) (.var ⟨9, "%i"⟩) (.var ⟨7, "%v"⟩))))) .unit))))))
  ρ := []
  spec := mark₁₁_spec

/-- The proof obligation of `mark`. If the proof fails, write one by hand. -/
theorem mark₁₁_body : mark₁₁_fn.BodyOk .none [mark₁₁_fn] := by
  intro d₀ s₁ μ ⟨d₀_0, d₀_1, d₀_2, s₁_0, s₁_1, s₁_2, hva0, hva1, hr0, hr1, hr2, hr3, he0, he1, hpre⟩
  apply Vc.vc_body_unit [(⟨0, "d"⟩, .val), (⟨1, "s"⟩, .val)] []
    (fun μ' : Store => Diva.Store.frame μ μ' [d₀_0] ∧ Diva.Store.elemsIn μ' d₀_0 (fun x => isSInt32 x) ∧ Diva.Store.elemsIn μ' s₁_0 (fun x => isSInt32 x) ∧ (((0 ≤ 0) ∧ (0 < d₀_2)) ∧ ((¬ ((Diva.Store.elem μ' d₀_0 (d₀_1 + 0)) = 9)) ∨ (((0 ≤ 0) ∧ (0 < s₁_2)) ∧ ((0 ≤ 0) ∧ (0 < s₁_2))))) ∧ (((Diva.Store.elem μ' d₀_0 (d₀_1 + 0)) = 9) ∧ ((Diva.Store.elem μ' s₁_0 (s₁_1 + 0)) = (Diva.Store.elem μ s₁_0 (s₁_1 + 0)))))
    [(⟨11, "mark"⟩, none)] [] []
    (.forall_ .int (.eq (.tmp 0) (.lit 9)) (.forall_ .int (.eq (.tmp 1) (.lit 0)) (.and (.vok (.field 2 (.var ⟨0, "d"⟩))) (.forall_ .val (.vgives (.field 2 (.var ⟨0, "d"⟩)) (.tmp 2)) (.and (.isInt (.tmp 2)) (.forall_ .int (.veq (.tmp 2) (.int (.tmp 3))) (.and (.lt (.tmp 1) (.tmp 3)) (.forall_ .int (.eq (.tmp 4) (.tmp 0)) (.and (.vok (.field 0 (.var ⟨0, "d"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨0, "d"⟩)) (.tmp 5)) (.and (.vok (.field 1 (.var ⟨0, "d"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨0, "d"⟩)) (.tmp 6)) (.and (.isInt (.tmp 6)) (.forall_ .int (.veq (.tmp 6) (.int (.tmp 7))) (.forall_ .int (.eq (.tmp 8) (.add (.tmp 7) (.tmp 1))) (.and (.ok .init (.set (.tmp 5) (.int (.tmp 8)) (.int (.tmp 4)))) (.post (.after .init (.set (.tmp 5) (.int (.tmp 8)) (.int (.tmp 4)))) [])))))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨hf0, hee0, hee1, h⟩ => .intro d₀_0 (.intro d₀_1 (.intro d₀_2 (.intro s₁_0 (.intro s₁_1 (.intro s₁_2 (⟨hf0, hee0, hee1, hva0, hva1, hr0, hr1, hr2, hr3, h⟩)))))))
  kernel_show ((∀ t0 : Int, (t0 = (9 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((Outcome.isOk (fieldV d₀ 2) = true) ∧ (∀ t2 : Value, ((fieldV d₀ 2) = .ok t2) → ((Value.isInt t2 = true) ∧ (∀ t3 : Int, (t2 = (Value.int t3)) → ((t1 < t3) ∧ (∀ t4 : Int, (t4 = t0) → ((Outcome.isOk (fieldV d₀ 0) = true) ∧ (∀ t5 : Value, ((fieldV d₀ 0) = .ok t5) → ((Outcome.isOk (fieldV d₀ 1) = true) ∧ (∀ t6 : Value, ((fieldV d₀ 1) = .ok t6) → ((Value.isInt t6 = true) ∧ (∀ t7 : Int, (t6 = (Value.int t7)) → (∀ t8 : Int, (t8 = (t7 + t1)) → ((Outcome.isOk (setV μ t5 (Value.int t8) (Value.int t4)).1 = true) ∧ (Diva.Store.frame μ (setV μ t5 (Value.int t8) (Value.int t4)).2 [d₀_0] ∧ Diva.Store.elemsIn (setV μ t5 (Value.int t8) (Value.int t4)).2 d₀_0 (fun x => isSInt32 x) ∧ Diva.Store.elemsIn (setV μ t5 (Value.int t8) (Value.int t4)).2 s₁_0 (fun x => isSInt32 x) ∧ (((0 ≤ 0) ∧ (0 < d₀_2)) ∧ ((¬ ((Diva.Store.elem (setV μ t5 (Value.int t8) (Value.int t4)).2 d₀_0 (d₀_1 + 0)) = 9)) ∨ (((0 ≤ 0) ∧ (0 < s₁_2)) ∧ ((0 ≤ 0) ∧ (0 < s₁_2))))) ∧ (((Diva.Store.elem (setV μ t5 (Value.int t8) (Value.int t4)).2 d₀_0 (d₀_1 + 0)) = 9) ∧ ((Diva.Store.elem (setV μ t5 (Value.int t8) (Value.int t4)).2 s₁_0 (s₁_1 + 0)) = (Diva.Store.elem μ s₁_0 (s₁_1 + 0))))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 hr2 hr3 ⊢
  all_goals split_omega

/-- `mark` meets its contract: every call of `mark` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem mark₁₁_correct : mark₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [mark₁₁_fn]) (.cons .nil mark₁₁_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (let %a = (Array.make 2 1) in (let _ = (%a.(1) <- 2) in %a)) in (let _ = ((mark (let %s = a in {%s; 0; 2})) (let %s = a in {%s; 0; 2})) in (let %r = (a.(0) - 9) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [mark₁₁_fn] (.letin ⟨15, "a"⟩ (.letin ⟨13, "%a"⟩ (.alloc 0 (.int 2) (.int 1)) (.letin ⟨14, "_"⟩ (.set (.var ⟨13, "%a"⟩) (.int 1) (.int 2)) (.var ⟨13, "%a"⟩))) (.letin ⟨18, "_"⟩ (.app (.app (.var ⟨11, "mark"⟩) (.letin ⟨16, "%s"⟩ (.var ⟨15, "a"⟩) (.record [(.var ⟨16, "%s"⟩), (.int 0), (.int 2)]))) (.letin ⟨17, "%s"⟩ (.var ⟨15, "a"⟩) (.record [(.var ⟨17, "%s"⟩), (.int 0), (.int 2)]))) (.letin ⟨-5, "%r"⟩ (.binop .sub (.get (.var ⟨15, "a"⟩) (.int 0)) (.int 9)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨11, "mark"⟩, mark₁₁_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨11, "mark"⟩, some ⟨2, [], .val⟩)] [] []
    (.and (.ok .init (.alloc (.int (.lit 2)) (.int (.lit 1)))) (.forall_ .val (.gives .init (.alloc (.int (.lit 2)) (.int (.lit 1))) (.tmp 0)) (.and (.ok (.after .init (.alloc (.int (.lit 2)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.forall_ .val (.vgives (.record (.cons (.tmp 0) (.cons (.int (.lit 0)) (.cons (.int (.lit 2)) .nil)))) (.tmp 1)) (.forall_ .val (.vgives (.record (.cons (.tmp 0) (.cons (.int (.lit 0)) (.cons (.int (.lit 2)) .nil)))) (.tmp 2)) (.and (.pre ⟨11, "mark"⟩ [(.tmp 1), (.tmp 2)] (.after (.after .init (.alloc (.int (.lit 2)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2))))) (.forall_ .val .tt (.forall_ .store (.postOf ⟨11, "mark"⟩ [(.tmp 1), (.tmp 2)] (.after (.after .init (.alloc (.int (.lit 2)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.tmp 3) (.tmp 4)) (.and (.ok (.tmp 4) (.get (.tmp 0) (.int (.lit 0)))) (.forall_ .val (.gives (.tmp 4) (.get (.tmp 0) (.int (.lit 0))) (.tmp 5)) (.and (.isInt (.tmp 5)) (.forall_ .int (.veq (.tmp 5) (.int (.tmp 6))) (.forall_ .int (.eq (.tmp 7) (.sub (.tmp 6) (.lit 9))) (.and (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647))) (.post (.tmp 4) [])))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, trivial⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((Outcome.isOk (allocV μ (Value.int (2 : Int)) (Value.int (1 : Int))).1 = true) ∧ (∀ t0 : Value, ((allocV μ (Value.int (2 : Int)) (Value.int (1 : Int))).1 = .ok t0) → ((Outcome.isOk (setV (allocV μ (Value.int (2 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).1 = true) ∧ (∀ t1 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil)))))) = .ok t1) → (∀ t2 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil)))))) = .ok t2) → ((mark₁₁_spec.pre [t1, t2] ((setV (allocV μ (Value.int (2 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2)) ∧ (∀ t3 : Value, True → (∀ t4 : Store, (mark₁₁_spec.post [t1, t2] ((setV (allocV μ (Value.int (2 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2) t3 (t4)) → ((Outcome.isOk (getV t4 t0 (Value.int (0 : Int))) = true) ∧ (∀ t5 : Value, ((getV t4 t0 (Value.int (0 : Int))) = .ok t5) → ((Value.isInt t5 = true) ∧ (∀ t6 : Int, (t5 = (Value.int t6)) → (∀ t7 : Int, (t7 = (t6 - (9 : Int))) → ((((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int))) ∧ True))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, mark₁₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let a = (let %a = (Array.make 2 1) in (let _ = (%a.(1) <- 2) in %a)) in (let _ = ((mark (let %s = a in {%s; 0; 2})) (let %s = a in {%s; 0; 2})) in (let %r = (a.(0) - 9) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨15, "a"⟩ (.letin ⟨13, "%a"⟩ (.alloc 0 (.int 2) (.int 1)) (.letin ⟨14, "_"⟩ (.set (.var ⟨13, "%a"⟩) (.int 1) (.int 2)) (.var ⟨13, "%a"⟩))) (.letin ⟨18, "_"⟩ (.app (.app (.var ⟨11, "mark"⟩) (.letin ⟨16, "%s"⟩ (.var ⟨15, "a"⟩) (.record [(.var ⟨16, "%s"⟩), (.int 0), (.int 2)]))) (.letin ⟨17, "%s"⟩ (.var ⟨15, "a"⟩) (.record [(.var ⟨17, "%s"⟩), (.int 0), (.int 2)]))) (.letin ⟨-5, "%r"⟩ (.binop .sub (.get (.var ⟨15, "a"⟩) (.int 0)) (.int 9)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨11, "mark"⟩, mark₁₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [mark₁₁_fn]) (.cons .nil mark₁₁_body) (top1_wp μ)
