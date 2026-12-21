import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `f`. -/
def f₁₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt64 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) («%result₁₁» : Int), arg0 = .int x₀ ∧ res = .int «%result₁₁» ∧ (isSInt64 «%result₁₁») ∧ («%result₁₁» = (1 + x₀))
      | _, _, _, _ => False }

/-- `let f x = ...`, with its contract. -/
def f₁₀_fn : RecFun where
  name := ⟨10, "f"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨5, "a"⟩ (.letin ⟨1, "%a"⟩ (.alloc 0 (.int 3) (.int 0)) (.letin ⟨2, "_"⟩ (.set (.var ⟨1, "%a"⟩) (.int 0) (.int 1)) (.letin ⟨3, "_"⟩ (.set (.var ⟨1, "%a"⟩) (.int 1) (.int 2)) (.letin ⟨4, "_"⟩ (.set (.var ⟨1, "%a"⟩) (.int 2) (.int 3)) (.var ⟨1, "%a"⟩))))) (.letin ⟨6, "%a"⟩ (.var ⟨5, "a"⟩) (.letin ⟨7, "%i"⟩ (.int 1) (.letin ⟨8, "_"⟩ (.set (.var ⟨6, "%a"⟩) (.var ⟨7, "%i"⟩) (.var ⟨0, "x"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.get (.var ⟨5, "a"⟩) (.int 0)) (.get (.var ⟨5, "a"⟩) (.int 1))) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))
  ρ := []
  spec := f₁₀_spec

/-- The result of `f` is an integer. -/
theorem f₁₀_gives : f₁₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [f₁₀_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₁₀_body : f₁₀_fn.BodyOk .none [f₁₀_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] [] []
    (fun («%result₁₁_v» : Value) (μ' : Store) => ∃ («%result₁₁» : Int), «%result₁₁_v» = .int «%result₁₁» ∧ (isSInt64 «%result₁₁») ∧ («%result₁₁» = (1 + x₀)))
    [(⟨10, "f"⟩, none)] [.value] [] [] true
    (.and (.ok .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.forall_ .val (.gives .init (.alloc (.int (.lit 3)) (.int (.lit 0))) (.tmp 0)) (.and (.ok (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.and (.ok (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.and (.ok (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.forall_ .int (.eq (.tmp 1) (.lit 1)) (.and (.ok (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.and (.ok (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.get (.tmp 0) (.int (.lit 0)))) (.forall_ .val (.gives (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.get (.tmp 0) (.int (.lit 0))) (.tmp 2)) (.and (.ok (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.get (.tmp 0) (.int (.lit 1)))) (.forall_ .val (.gives (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) (.get (.tmp 0) (.int (.lit 1))) (.tmp 3)) (.and (.isInt (.tmp 2)) (.forall_ .int (.veq (.tmp 2) (.int (.tmp 4))) (.and (.isInt (.tmp 3)) (.forall_ .int (.veq (.tmp 3) (.int (.tmp 5))) (.forall_ .int (.eq (.tmp 6) (.add (.tmp 4) (.tmp 5))) (.and (.and (.le (.lit (-9223372036854775808)) (.tmp 6)) (.le (.tmp 6) (.lit 9223372036854775807))) (.post (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.tmp 1)) (.int (.var ⟨0, "x"⟩)))) [(.int (.tmp 6))]))))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₁₁», hres, h⟩ => .intro x₀ (.intro «%result₁₁» (⟨rfl, hres, h⟩)))
  kernel_show (((Outcome.isOk (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).1 = true) ∧ (∀ t0 : Value, ((allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).1 = .ok t0) → ((Outcome.isOk (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).1 = true) ∧ (∀ t1 : Int, (t1 = (1 : Int)) → ((Outcome.isOk (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).1 = true) ∧ ((Outcome.isOk (getV (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).2 t0 (Value.int (0 : Int))) = true) ∧ (∀ t2 : Value, ((getV (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).2 t0 (Value.int (0 : Int))) = .ok t2) → ((Outcome.isOk (getV (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).2 t0 (Value.int (1 : Int))) = true) ∧ (∀ t3 : Value, ((getV (setV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int t1) (Value.int x₀)).2 t0 (Value.int (1 : Int))) = .ok t3) → ((Value.isInt t2 = true) ∧ (∀ t4 : Int, (t2 = (Value.int t4)) → ((Value.isInt t3 = true) ∧ (∀ t5 : Int, (t3 = (Value.int t5)) → (∀ t6 : Int, (t6 = (t4 + t5)) → ((((-9223372036854775808 : Int) ≤ t6) ∧ (t6 ≤ (9223372036854775807 : Int))) ∧ (∃ («%result₁₁» : Int), (Value.int t6) = .int «%result₁₁» ∧ (isSInt64 «%result₁₁») ∧ («%result₁₁» = (1 + x₀)))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₁₀_correct : f₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₁₀_fn]) (.cons .nil f₁₀_body) (by simp)

/-- The contract of `g`. -/
def g₂₄_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (i₁₂ : Int), arg0 = .int i₁₂ ∧ (isSInt64 i₁₂) ∧ ((0 ≤ i₁₂) ∧ (i₁₂ < 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₁₂ : Int) («%result₂₅» : Int), arg0 = .int i₁₂ ∧ res = .int «%result₂₅» ∧ (isSInt64 «%result₂₅») ∧ («%result₂₅» = 7)
      | _, _, _, _ => False }

/-- `let g i = ...`, with its contract. -/
def g₂₄_fn : RecFun where
  name := ⟨24, "g"⟩
  recursive := false
  x := ⟨12, "i"⟩
  body := (.letin ⟨14, "s"⟩ (.letin ⟨13, "%n"⟩ (.int 3) (.record [(.alloc 1 (.var ⟨13, "%n"⟩) (.int 0)), (.int 0), (.var ⟨13, "%n"⟩), (.var ⟨13, "%n"⟩)])) (.letin ⟨15, "%s"⟩ (.var ⟨14, "s"⟩) (.letin ⟨16, "%i"⟩ (.var ⟨12, "i"⟩) (.letin ⟨17, "%l"⟩ (.field (.var ⟨15, "%s"⟩) 2) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨16, "%i"⟩)) (.binop .lt (.var ⟨16, "%i"⟩) (.var ⟨17, "%l"⟩)) (.bool false))) (.letin ⟨19, "_"⟩ (.set (.field (.var ⟨15, "%s"⟩) 0) (.binop .add (.field (.var ⟨15, "%s"⟩) 1) (.var ⟨16, "%i"⟩)) (.int 7)) (.letin ⟨20, "%s"⟩ (.var ⟨14, "s"⟩) (.letin ⟨21, "%i"⟩ (.var ⟨12, "i"⟩) (.letin ⟨22, "%l"⟩ (.field (.var ⟨20, "%s"⟩) 2) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨21, "%i"⟩)) (.binop .lt (.var ⟨21, "%i"⟩) (.var ⟨22, "%l"⟩)) (.bool false))) (.get (.field (.var ⟨20, "%s"⟩) 0) (.binop .add (.field (.var ⟨20, "%s"⟩) 1) (.var ⟨21, "%i"⟩)))))))))))))
  ρ := [(⟨10, "f"⟩, f₁₀_fn.clos)]
  spec := g₂₄_spec

/-- The result of `g` is an integer. -/
theorem g₂₄_gives : g₂₄_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [g₂₄_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `g`. If the proof fails, write one by hand. -/
theorem g₂₄_body : g₂₄_fn.BodyOk .none [g₂₄_fn, f₁₀_fn] := by
  intro va μ ⟨i₁₂, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨12, "i"⟩] [] [] []
    (fun («%result₂₅_v» : Value) (μ' : Store) => ∃ («%result₂₅» : Int), «%result₂₅_v» = .int «%result₂₅» ∧ (isSInt64 «%result₂₅») ∧ («%result₂₅» = 7))
    [(⟨24, "g"⟩, none), (⟨10, "f"⟩, none)] [.value, .value] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.lit 3)) (.and (.ok .init (.alloc (.int (.tmp 0)) (.int (.lit 0)))) (.forall_ .val (.gives .init (.alloc (.int (.tmp 0)) (.int (.lit 0))) (.tmp 1)) (.forall_ .val (.vgives (.record (.cons (.tmp 1) (.cons (.int (.lit 0)) (.cons (.int (.tmp 0)) (.cons (.int (.tmp 0)) .nil))))) (.tmp 2)) (.forall_ .int (.eq (.tmp 3) (.var ⟨12, "i"⟩)) (.and (.vok (.field 2 (.tmp 2))) (.forall_ .val (.vgives (.field 2 (.tmp 2)) (.tmp 4)) (.and (.imp (.le (.lit 0) (.tmp 3)) (.isInt (.tmp 4))) (.forall_ .int (.imp (.le (.lit 0) (.tmp 3)) (.veq (.tmp 4) (.int (.tmp 5)))) (.and (.and (.le (.lit 0) (.tmp 3)) (.lt (.tmp 3) (.tmp 5))) (.and (.vok (.field 0 (.tmp 2))) (.forall_ .val (.vgives (.field 0 (.tmp 2)) (.tmp 6)) (.and (.vok (.field 1 (.tmp 2))) (.forall_ .val (.vgives (.field 1 (.tmp 2)) (.tmp 7)) (.and (.isInt (.tmp 7)) (.forall_ .int (.veq (.tmp 7) (.int (.tmp 8))) (.and (.ok (.after .init (.alloc (.int (.tmp 0)) (.int (.lit 0)))) (.set (.tmp 6) (.int (.add (.tmp 8) (.tmp 3))) (.int (.lit 7)))) (.forall_ .int (.eq (.tmp 9) (.var ⟨12, "i"⟩)) (.and (.vok (.field 2 (.tmp 2))) (.forall_ .val (.vgives (.field 2 (.tmp 2)) (.tmp 10)) (.and (.imp (.le (.lit 0) (.tmp 9)) (.isInt (.tmp 10))) (.forall_ .int (.imp (.le (.lit 0) (.tmp 9)) (.veq (.tmp 10) (.int (.tmp 11)))) (.and (.and (.le (.lit 0) (.tmp 9)) (.lt (.tmp 9) (.tmp 11))) (.and (.vok (.field 0 (.tmp 2))) (.forall_ .val (.vgives (.field 0 (.tmp 2)) (.tmp 12)) (.and (.vok (.field 1 (.tmp 2))) (.forall_ .val (.vgives (.field 1 (.tmp 2)) (.tmp 13)) (.and (.isInt (.tmp 13)) (.forall_ .int (.veq (.tmp 13) (.int (.tmp 14))) (.and (.ok (.after (.after .init (.alloc (.int (.tmp 0)) (.int (.lit 0)))) (.set (.tmp 6) (.int (.add (.tmp 8) (.tmp 3))) (.int (.lit 7)))) (.get (.tmp 12) (.int (.add (.tmp 14) (.tmp 9))))) (.forall_ .val (.gives (.after (.after .init (.alloc (.int (.tmp 0)) (.int (.lit 0)))) (.set (.tmp 6) (.int (.add (.tmp 8) (.tmp 3))) (.int (.lit 7)))) (.get (.tmp 12) (.int (.add (.tmp 14) (.tmp 9)))) (.tmp 15)) (.and (.isInt (.tmp 15)) (.forall_ .int (.veq (.tmp 15) (.int (.tmp 16))) (.post (.after (.after .init (.alloc (.int (.tmp 0)) (.int (.lit 0)))) (.set (.tmp 6) (.int (.add (.tmp 8) (.tmp 3))) (.int (.lit 7)))) [(.int (.tmp 16))]))))))))))))))))))))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₂₅», hres, h⟩ => .intro i₁₂ (.intro «%result₂₅» (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (3 : Int)) → ((Outcome.isOk (allocV μ (Value.int t0) (Value.int (0 : Int))).1 = true) ∧ (∀ t1 : Value, ((allocV μ (Value.int t0) (Value.int (0 : Int))).1 = .ok t1) → (∀ t2 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t1 (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int t0) (Value.cons (Value.int t0) Value.nil))))))) = .ok t2) → (∀ t3 : Int, (t3 = i₁₂) → ((Outcome.isOk (fieldV t2 2) = true) ∧ (∀ t4 : Value, ((fieldV t2 2) = .ok t4) → ((((0 : Int) ≤ t3) → (Value.isInt t4 = true)) ∧ (∀ t5 : Int, (((0 : Int) ≤ t3) → (t4 = (Value.int t5))) → ((((0 : Int) ≤ t3) ∧ (t3 < t5)) ∧ ((Outcome.isOk (fieldV t2 0) = true) ∧ (∀ t6 : Value, ((fieldV t2 0) = .ok t6) → ((Outcome.isOk (fieldV t2 1) = true) ∧ (∀ t7 : Value, ((fieldV t2 1) = .ok t7) → ((Value.isInt t7 = true) ∧ (∀ t8 : Int, (t7 = (Value.int t8)) → ((Outcome.isOk (setV (allocV μ (Value.int t0) (Value.int (0 : Int))).2 t6 (Value.int (t8 + t3)) (Value.int (7 : Int))).1 = true) ∧ (∀ t9 : Int, (t9 = i₁₂) → ((Outcome.isOk (fieldV t2 2) = true) ∧ (∀ t10 : Value, ((fieldV t2 2) = .ok t10) → ((((0 : Int) ≤ t9) → (Value.isInt t10 = true)) ∧ (∀ t11 : Int, (((0 : Int) ≤ t9) → (t10 = (Value.int t11))) → ((((0 : Int) ≤ t9) ∧ (t9 < t11)) ∧ ((Outcome.isOk (fieldV t2 0) = true) ∧ (∀ t12 : Value, ((fieldV t2 0) = .ok t12) → ((Outcome.isOk (fieldV t2 1) = true) ∧ (∀ t13 : Value, ((fieldV t2 1) = .ok t13) → ((Value.isInt t13 = true) ∧ (∀ t14 : Int, (t13 = (Value.int t14)) → ((Outcome.isOk (getV (setV (allocV μ (Value.int t0) (Value.int (0 : Int))).2 t6 (Value.int (t8 + t3)) (Value.int (7 : Int))).2 t12 (Value.int (t14 + t9))) = true) ∧ (∀ t15 : Value, ((getV (setV (allocV μ (Value.int t0) (Value.int (0 : Int))).2 t6 (Value.int (t8 + t3)) (Value.int (7 : Int))).2 t12 (Value.int (t14 + t9))) = .ok t15) → ((Value.isInt t15 = true) ∧ (∀ t16 : Int, (t15 = (Value.int t16)) → (∃ («%result₂₅» : Int), (Value.int t16) = .int «%result₂₅» ∧ (isSInt64 «%result₂₅») ∧ («%result₂₅» = 7))))))))))))))))))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `g` meets its contract: every call of `g` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem g₂₄_correct : g₂₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [g₂₄_fn, f₁₀_fn]) (.cons (.cons .nil f₁₀_body) g₂₄_body) (by simp)

/-- The contract of `h`. -/
def h₃₆_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (i₂₆ : Int), arg0 = .int i₂₆ ∧ (isSInt64 i₂₆) ∧ ((0 ≤ i₂₆) ∧ (i₂₆ ≤ 3))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (i₂₆ : Int) («%result₃₇» : Int), arg0 = .int i₂₆ ∧ res = .int «%result₃₇» ∧ (isSInt64 «%result₃₇») ∧ («%result₃₇» = 0)
      | _, _, _, _ => False }

/-- `let h i = ...`, with its contract. -/
def h₃₆_fn : RecFun where
  name := ⟨36, "h"⟩
  recursive := false
  x := ⟨26, "i"⟩
  body := (.letin ⟨31, "s"⟩ (.letin ⟨27, "%a"⟩ (.alloc 2 (.int 3) (.int 0)) (.record [(.letin ⟨28, "_"⟩ (.set (.var ⟨27, "%a"⟩) (.int 0) (.int 0)) (.letin ⟨29, "_"⟩ (.set (.var ⟨27, "%a"⟩) (.int 1) (.int 0)) (.letin ⟨30, "_"⟩ (.set (.var ⟨27, "%a"⟩) (.int 2) (.int 0)) (.var ⟨27, "%a"⟩)))), (.int 0), (.int 3), (.int 3)])) (.letin ⟨32, "%s"⟩ (.var ⟨31, "s"⟩) (.letin ⟨33, "%i"⟩ (.var ⟨26, "i"⟩) (.letin ⟨34, "%l"⟩ (.field (.var ⟨32, "%s"⟩) 2) (.letin ⟨35, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨33, "%i"⟩)) (.binop .lt (.var ⟨33, "%i"⟩) (.var ⟨34, "%l"⟩)) (.bool false))) (.get (.field (.var ⟨32, "%s"⟩) 0) (.binop .add (.field (.var ⟨32, "%s"⟩) 1) (.var ⟨33, "%i"⟩))))))))
  ρ := [(⟨24, "g"⟩, g₂₄_fn.clos), (⟨10, "f"⟩, f₁₀_fn.clos)]
  spec := h₃₆_spec

/-- The result of `h` is an integer. -/
theorem h₃₆_gives : h₃₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [h₃₆_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `h`. If the proof fails, write one by hand. -/
theorem h₃₆_body : h₃₆_fn.BodyOk .none [h₃₆_fn, g₂₄_fn, f₁₀_fn] := by
  intro va μ ⟨i₂₆, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨26, "i"⟩] [] [] []
    (fun («%result₃₇_v» : Value) (μ' : Store) => ∃ («%result₃₇» : Int), «%result₃₇_v» = .int «%result₃₇» ∧ (isSInt64 «%result₃₇») ∧ («%result₃₇» = 0))
    [(⟨36, "h"⟩, none), (⟨24, "g"⟩, none), (⟨10, "f"⟩, none)] [.value, .value, .value] [] [] true
    (.and (.ok .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.forall_ .val (.gives .init (.alloc (.int (.lit 3)) (.int (.lit 0))) (.tmp 0)) (.and (.ok (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.and (.ok (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 0)))) (.and (.ok (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 0)))) (.forall_ .val (.vgives (.record (.cons (.tmp 0) (.cons (.int (.lit 0)) (.cons (.int (.lit 3)) (.cons (.int (.lit 3)) .nil))))) (.tmp 1)) (.forall_ .int (.eq (.tmp 2) (.var ⟨26, "i"⟩)) (.and (.vok (.field 2 (.tmp 1))) (.forall_ .val (.vgives (.field 2 (.tmp 1)) (.tmp 3)) (.and (.imp (.le (.lit 0) (.tmp 2)) (.isInt (.tmp 3))) (.forall_ .int (.imp (.le (.lit 0) (.tmp 2)) (.veq (.tmp 3) (.int (.tmp 4)))) (.and (.and (.le (.lit 0) (.tmp 2)) (.lt (.tmp 2) (.tmp 4))) (.and (.vok (.field 0 (.tmp 1))) (.forall_ .val (.vgives (.field 0 (.tmp 1)) (.tmp 5)) (.and (.vok (.field 1 (.tmp 1))) (.forall_ .val (.vgives (.field 1 (.tmp 1)) (.tmp 6)) (.and (.isInt (.tmp 6)) (.forall_ .int (.veq (.tmp 6) (.int (.tmp 7))) (.and (.ok (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 0)))) (.get (.tmp 5) (.int (.add (.tmp 7) (.tmp 2))))) (.forall_ .val (.gives (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 0)))) (.get (.tmp 5) (.int (.add (.tmp 7) (.tmp 2)))) (.tmp 8)) (.and (.isInt (.tmp 8)) (.forall_ .int (.veq (.tmp 8) (.int (.tmp 9))) (.post (.after (.after (.after (.after .init (.alloc (.int (.lit 3)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 0)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 0)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 0)))) [(.int (.tmp 9))])))))))))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₃₇», hres, h⟩ => .intro i₂₆ (.intro «%result₃₇» (⟨rfl, hres, h⟩)))
  kernel_show (((Outcome.isOk (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).1 = true) ∧ (∀ t0 : Value, ((allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).1 = .ok t0) → ((Outcome.isOk (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (0 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (0 : Int))).1 = true) ∧ (∀ t1 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (3 : Int)) (Value.cons (Value.int (3 : Int)) Value.nil))))))) = .ok t1) → (∀ t2 : Int, (t2 = i₂₆) → ((Outcome.isOk (fieldV t1 2) = true) ∧ (∀ t3 : Value, ((fieldV t1 2) = .ok t3) → ((((0 : Int) ≤ t2) → (Value.isInt t3 = true)) ∧ (∀ t4 : Int, (((0 : Int) ≤ t2) → (t3 = (Value.int t4))) → ((((0 : Int) ≤ t2) ∧ (t2 < t4)) ∧ ((Outcome.isOk (fieldV t1 0) = true) ∧ (∀ t5 : Value, ((fieldV t1 0) = .ok t5) → ((Outcome.isOk (fieldV t1 1) = true) ∧ (∀ t6 : Value, ((fieldV t1 1) = .ok t6) → ((Value.isInt t6 = true) ∧ (∀ t7 : Int, (t6 = (Value.int t7)) → ((Outcome.isOk (getV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (0 : Int))).2 t5 (Value.int (t7 + t2))) = true) ∧ (∀ t8 : Value, ((getV (setV (setV (setV (allocV μ (Value.int (3 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (0 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (0 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (0 : Int))).2 t5 (Value.int (t7 + t2))) = .ok t8) → ((Value.isInt t8 = true) ∧ (∀ t9 : Int, (t8 = (Value.int t9)) → (∃ («%result₃₇» : Int), (Value.int t9) = .int «%result₃₇» ∧ (isSInt64 «%result₃₇») ∧ («%result₃₇» = 0)))))))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `h` meets its contract: every call of `h` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem h₃₆_correct : h₃₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [h₃₆_fn, g₂₄_fn, f₁₀_fn]) (.cons (.cons (.cons .nil f₁₀_body) g₂₄_body) h₃₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [h₃₆_fn, g₂₄_fn, f₁₀_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨10, "f"⟩) (.int 1)) (.app (.var ⟨24, "g"⟩) (.int 2))) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨36, "h"⟩) (.int 0))) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨36, "h"⟩, h₃₆_fn.clos), (⟨24, "g"⟩, g₂₄_fn.clos), (⟨10, "f"⟩, f₁₀_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨36, "h"⟩, some 1), (⟨24, "g"⟩, some 1), (⟨10, "f"⟩, some 1)] [.int, .int, .int] [] []
    (.and (.pre 2 [(.int (.lit 1))] .init) (.forall_ .int .tt (.forall_ .store (.postOf 2 [(.int (.lit 1))] .init (.int (.tmp 0)) (.tmp 1)) (.and (.pre 1 [(.int (.lit 2))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf 1 [(.int (.lit 2))] (.tmp 1) (.int (.tmp 2)) (.tmp 3)) (.forall_ .int (.eq (.tmp 4) (.add (.tmp 0) (.tmp 2))) (.and (.and (.le (.lit (-9223372036854775808)) (.tmp 4)) (.le (.tmp 4) (.lit 9223372036854775807))) (.and (.pre 0 [(.int (.lit 0))] (.tmp 3)) (.forall_ .int .tt (.forall_ .store (.postOf 0 [(.int (.lit 0))] (.tmp 3) (.int (.tmp 5)) (.tmp 6)) (.forall_ .int (.eq (.tmp 7) (.add (.tmp 4) (.tmp 5))) (.and (.and (.le (.lit (-9223372036854775808)) (.tmp 7)) (.le (.tmp 7) (.lit 9223372036854775807))) (.post (.tmp 6) []))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨h₃₆_gives, g₂₄_gives, f₁₀_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((f₁₀_spec.pre [(Value.int (1 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (f₁₀_spec.post [(Value.int (1 : Int))] (μ) (Value.int t0) (t1)) → ((g₂₄_spec.pre [(Value.int (2 : Int))] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (g₂₄_spec.post [(Value.int (2 : Int))] (t1) (Value.int t2) (t3)) → (∀ t4 : Int, (t4 = (t0 + t2)) → ((((-9223372036854775808 : Int) ≤ t4) ∧ (t4 ≤ (9223372036854775807 : Int))) ∧ ((h₃₆_spec.pre [(Value.int (0 : Int))] (t3)) ∧ (∀ t5 : Int, True → (∀ t6 : Store, (h₃₆_spec.post [(Value.int (0 : Int))] (t3) (Value.int t5) (t6)) → (∀ t7 : Int, (t7 = (t4 + t5)) → ((((-9223372036854775808 : Int) ≤ t7) ∧ (t7 ≤ (9223372036854775807 : Int))) ∧ True)))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, h₃₆_spec, g₂₄_spec, f₁₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨10, "f"⟩) (.int 1)) (.app (.var ⟨24, "g"⟩) (.int 2))) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨36, "h"⟩) (.int 0))) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨36, "h"⟩, h₃₆_fn.clos), (⟨24, "g"⟩, g₂₄_fn.clos), (⟨10, "f"⟩, f₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [h₃₆_fn, g₂₄_fn, f₁₀_fn]) (.cons (.cons (.cons .nil f₁₀_body) g₂₄_body) h₃₆_body) (top1_wp μ)
