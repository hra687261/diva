import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `reset`. -/
def reset₁₀_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (v₀_0 : Diva.Value) (v₀_1 : Int), arg0 = .record [v₀_0, .int v₀_1] ∧ isUInt64 v₀_1 ∧ Diva.Store.elemsIn μ v₀_0 (fun x => isSInt32 x) ∧ ((0 + v₀_1) ≤ (Diva.Store.alen μ v₀_0)) ∧ (v₀_1 > 0)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (v₀_0 : Diva.Value) (v₀_1 : Int) («%result₁₁» : Int), Diva.Store.frame μ μ' [v₀_0] ∧ Diva.Store.elemsIn μ' v₀_0 (fun x => isSInt32 x) ∧ arg0 = .record [v₀_0, .int v₀_1] ∧ res = .int «%result₁₁» ∧ isUInt64 v₀_1 ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = 0)
      | _, _, _, _ => False }

/-- `let reset v = ...`, with its contract. -/
def reset₁₀_fn : RecFun where
  name := ⟨10, "reset"⟩
  recursive := false
  x := ⟨0, "v"⟩
  body := (.letin ⟨1, "%v"⟩ (.int 9) (.letin ⟨2, "%s"⟩ (.var ⟨0, "v"⟩) (.letin ⟨3, "%i"⟩ (.int 0) (.letin ⟨4, "%l"⟩ (.field (.var ⟨2, "%s"⟩) 1) (.letin ⟨5, "_"⟩ (.assert (.binop .lt (.var ⟨3, "%i"⟩) (.var ⟨4, "%l"⟩))) (.letin ⟨9, "_"⟩ (.letin ⟨6, "%v"⟩ (.var ⟨1, "%v"⟩) (.letin ⟨7, "%a"⟩ (.field (.var ⟨2, "%s"⟩) 0) (.letin ⟨8, "%i"⟩ (.var ⟨3, "%i"⟩) (.set (.var ⟨7, "%a"⟩) (.var ⟨8, "%i"⟩) (.var ⟨6, "%v"⟩))))) (.int 0)))))))
  ρ := []
  spec := reset₁₀_spec

/-- The result of `reset` is an integer. -/
theorem reset₁₀_gives : reset₁₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [reset₁₀_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `reset`. If the proof fails, write one by hand. -/
theorem reset₁₀_body : reset₁₀_fn.BodyOk .none [reset₁₀_fn] := by
  intro v₀ μ ⟨v₀_0, v₀_1, hva, hr0, he0, hpre⟩
  apply Vc.vc_body [(⟨0, "v"⟩, .val)] []
    (fun («%result₁₁_v» : Value) (μ' : Store) => ∃ («%result₁₁» : Int), «%result₁₁_v» = .int «%result₁₁» ∧ Diva.Store.frame μ μ' [v₀_0] ∧ Diva.Store.elemsIn μ' v₀_0 (fun x => isSInt32 x) ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = 0))
    [(⟨10, "reset"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.lit 9)) (.forall_ .int (.eq (.tmp 1) (.lit 0)) (.and (.vok (.field 1 (.var ⟨0, "v"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨0, "v"⟩)) (.tmp 2)) (.and (.isInt (.tmp 2)) (.forall_ .int (.veq (.tmp 2) (.int (.tmp 3))) (.and (.lt (.tmp 1) (.tmp 3)) (.forall_ .int (.eq (.tmp 4) (.tmp 0)) (.and (.vok (.field 0 (.var ⟨0, "v"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨0, "v"⟩)) (.tmp 5)) (.forall_ .int (.eq (.tmp 6) (.tmp 1)) (.and (.ok .init (.set (.tmp 5) (.int (.tmp 6)) (.int (.tmp 4)))) (.post (.after .init (.set (.tmp 5) (.int (.tmp 6)) (.int (.tmp 4)))) [(.int (.lit 0))])))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₁₁», hres, hf0, hee0, h⟩ => .intro v₀_0 (.intro v₀_1 (.intro «%result₁₁» (⟨hf0, hee0, hva, hres, hr0, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = (9 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((Outcome.isOk (fieldV v₀ 1) = true) ∧ (∀ t2 : Value, ((fieldV v₀ 1) = .ok t2) → ((Value.isInt t2 = true) ∧ (∀ t3 : Int, (t2 = (Value.int t3)) → ((t1 < t3) ∧ (∀ t4 : Int, (t4 = t0) → ((Outcome.isOk (fieldV v₀ 0) = true) ∧ (∀ t5 : Value, ((fieldV v₀ 0) = .ok t5) → (∀ t6 : Int, (t6 = t1) → ((Outcome.isOk (setV μ t5 (Value.int t6) (Value.int t4)).1 = true) ∧ (∃ («%result₁₁» : Int), (Value.int (0 : Int)) = .int «%result₁₁» ∧ Diva.Store.frame μ (setV μ t5 (Value.int t6) (Value.int t4)).2 [v₀_0] ∧ Diva.Store.elemsIn (setV μ t5 (Value.int t6) (Value.int t4)).2 v₀_0 (fun x => isSInt32 x) ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = 0)))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 ⊢
  all_goals split_omega

/-- `reset` meets its contract: every call of `reset` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem reset₁₀_correct : reset₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [reset₁₀_fn]) (.cons .nil reset₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(let b = (let %a = (Array.make 3 0) in (let _ = (%a.(1) <- 1) in (let _ = (%a.(2) <- 2) in %a))) in (let x = (reset {(let %a = (Array.make 1 5) in %a); 1}) in (let %r = (x + b.(((b.(2) + 18446744073709551616) mod 18446744073709551616))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [reset₁₀_fn] (.letin ⟨15, "b"⟩ (.letin ⟨12, "%a"⟩ (.alloc 0 (.int 3) (.int 0)) (.letin ⟨13, "_"⟩ (.set (.var ⟨12, "%a"⟩) (.int 1) (.int 1)) (.letin ⟨14, "_"⟩ (.set (.var ⟨12, "%a"⟩) (.int 2) (.int 2)) (.var ⟨12, "%a"⟩)))) (.letin ⟨17, "x"⟩ (.app (.var ⟨10, "reset"⟩) (.record [(.letin ⟨16, "%a"⟩ (.alloc 1 (.int 1) (.int 5)) (.var ⟨16, "%a"⟩)), (.int 1)])) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨17, "x"⟩) (.get (.var ⟨15, "b"⟩) (.binop .mod (.binop .add (.get (.var ⟨15, "b"⟩) (.int 2)) (.int 18446744073709551616)) (.int 18446744073709551616)))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨10, "reset"⟩, reset₁₀_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨10, "reset"⟩, some ⟨1, [], .int⟩)] [] []
    (.and (.ok .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.forall_ .val (.gives .init (.alloc (.int (.lit 3)) (.int (.lit 0))) (.tmp 0)) (.and (.ok (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 1)))) (.and (.ok (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 2)))) (.and (.ok (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 2)))) (.alloc (.int (.lit 1)) (.int (.lit 5)))) (.forall_ .val (.gives (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 2)))) (.alloc (.int (.lit 1)) (.int (.lit 5))) (.tmp 1)) (.forall_ .val (.vgives (.record (.cons (.tmp 1) (.cons (.int (.lit 1)) .nil))) (.tmp 2)) (.and (.pre ⟨10, "reset"⟩ [(.tmp 2)] (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 2)))) (.alloc (.int (.lit 1)) (.int (.lit 5))))) (.forall_ .int .tt (.forall_ .store (.postOf ⟨10, "reset"⟩ [(.tmp 2)] (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 2)))) (.alloc (.int (.lit 1)) (.int (.lit 5)))) (.int (.tmp 3)) (.tmp 4)) (.forall_ .int (.eq (.tmp 5) (.tmp 3)) (.and (.ok (.tmp 4) (.get (.tmp 0) (.int (.lit 2)))) (.forall_ .val (.gives (.tmp 4) (.get (.tmp 0) (.int (.lit 2))) (.tmp 6)) (.and (.isInt (.tmp 6)) (.forall_ .int (.veq (.tmp 6) (.int (.tmp 7))) (.and (.ok (.tmp 4) (.get (.tmp 0) (.int (.mod (.add (.tmp 7) (.lit 18446744073709551616)) (.lit 18446744073709551616))))) (.forall_ .val (.gives (.tmp 4) (.get (.tmp 0) (.int (.mod (.add (.tmp 7) (.lit 18446744073709551616)) (.lit 18446744073709551616)))) (.tmp 8)) (.and (.isInt (.tmp 8)) (.forall_ .int (.veq (.tmp 8) (.int (.tmp 9))) (.forall_ .int (.eq (.tmp 10) (.add (.tmp 5) (.tmp 9))) (.and (.and (.le (.lit (-2147483648)) (.tmp 10)) (.le (.tmp 10) (.lit 2147483647))) (.post (.tmp 4) []))))))))))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, reset₁₀_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((Outcome.isOk (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).1 = true) ∧ (∀ t0 : Value, ((allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).1 = .ok t0) → ((Outcome.isOk (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (1 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (2 : Int))).1 = true) ∧ ((Outcome.isOk (allocV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (2 : Int))).2 (Value.int (1 : Int)) (Value.int (5 : Int))).1 = true) ∧ (∀ t1 : Value, ((allocV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (2 : Int))).2 (Value.int (1 : Int)) (Value.int (5 : Int))).1 = .ok t1) → (∀ t2 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t1 (Value.cons (Value.int (1 : Int)) Value.nil))))) = .ok t2) → ((reset₁₀_spec.pre [t2] ((allocV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (2 : Int))).2 (Value.int (1 : Int)) (Value.int (5 : Int))).2)) ∧ (∀ t3 : Int, True → (∀ t4 : Store, (reset₁₀_spec.post [t2] ((allocV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (2 : Int))).2 (Value.int (1 : Int)) (Value.int (5 : Int))).2) (Value.int t3) (t4)) → (∀ t5 : Int, (t5 = t3) → ((Outcome.isOk (getV t4 t0 (Value.int (2 : Int))) = true) ∧ (∀ t6 : Value, ((getV t4 t0 (Value.int (2 : Int))) = .ok t6) → ((Value.isInt t6 = true) ∧ (∀ t7 : Int, (t6 = (Value.int t7)) → ((Outcome.isOk (getV t4 t0 (Value.int (Int.tmod (t7 + (18446744073709551616 : Int)) (18446744073709551616 : Int)))) = true) ∧ (∀ t8 : Value, ((getV t4 t0 (Value.int (Int.tmod (t7 + (18446744073709551616 : Int)) (18446744073709551616 : Int)))) = .ok t8) → ((Value.isInt t8 = true) ∧ (∀ t9 : Int, (t8 = (Value.int t9)) → (∀ t10 : Int, (t10 = (t5 + t9)) → ((((-2147483648 : Int) ≤ t10) ∧ (t10 ≤ (2147483647 : Int))) ∧ True)))))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, reset₁₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let b = (let %a = (Array.make 3 0) in (let _ = (%a.(1) <- 1) in (let _ = (%a.(2) <- 2) in %a))) in (let x = (reset {(let %a = (Array.make 1 5) in %a); 1}) in (let %r = (x + b.(((b.(2) + 18446744073709551616) mod 18446744073709551616))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨15, "b"⟩ (.letin ⟨12, "%a"⟩ (.alloc 0 (.int 3) (.int 0)) (.letin ⟨13, "_"⟩ (.set (.var ⟨12, "%a"⟩) (.int 1) (.int 1)) (.letin ⟨14, "_"⟩ (.set (.var ⟨12, "%a"⟩) (.int 2) (.int 2)) (.var ⟨12, "%a"⟩)))) (.letin ⟨17, "x"⟩ (.app (.var ⟨10, "reset"⟩) (.record [(.letin ⟨16, "%a"⟩ (.alloc 1 (.int 1) (.int 5)) (.var ⟨16, "%a"⟩)), (.int 1)])) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨17, "x"⟩) (.get (.var ⟨15, "b"⟩) (.binop .mod (.binop .add (.get (.var ⟨15, "b"⟩) (.int 2)) (.int 18446744073709551616)) (.int 18446744073709551616)))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨10, "reset"⟩, reset₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [reset₁₀_fn]) (.cons .nil reset₁₀_body) (top1_wp μ)
