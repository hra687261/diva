import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `clampX`. -/
def clampX₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (p₀_0 : Int) (p₀_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₀_0 : Int) (p₀_1 : Int) (result₂ : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ res = .int result₂ ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ (isSInt32 result₂) ∧ (result₂ ≥ 0)
      | _, _, _, _ => False }

/-- `let clampX p = ...`, with its contract. -/
def clampX₁_fn : RecFun where
  name := ⟨1, "clampX"⟩
  recursive := false
  x := ⟨0, "p"⟩
  body := (.ite (.binop .lt (.field (.var ⟨0, "p"⟩) 0) (.int 0)) (.int 0) (.field (.var ⟨0, "p"⟩) 0))
  ρ := []
  spec := clampX₁_spec

/-- The result of `clampX` is an integer. -/
theorem clampX₁_gives : clampX₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [clampX₁_spec] at h
  split at h
  · obtain ⟨_, _, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `clampX`. If the proof fails, write one by hand. -/
theorem clampX₁_body : clampX₁_fn.BodyOk .none [clampX₁_fn] := by
  intro p₀ μ ⟨p₀_0, p₀_1, hva, hr0, hr1, hpre⟩
  apply Vc.vc_body [] [⟨0, "p"⟩] [] []
    (fun (result₂_v : Value) (μ' : Store) => ∃ (result₂ : Int), result₂_v = .int result₂ ∧ (isSInt32 result₂) ∧ (result₂ ≥ 0))
    [(⟨1, "clampX"⟩, none)] [.value] [] [] true
    (.and (.vok (.field 0 (.var ⟨0, "p"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨0, "p"⟩)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forall_ .int (.veq (.tmp 0) (.int (.tmp 1))) (.and (.imp (.not (.lt (.tmp 1) (.lit 0))) (.vok (.field 0 (.var ⟨0, "p"⟩)))) (.forall_ .val (.imp (.not (.lt (.tmp 1) (.lit 0))) (.vgives (.field 0 (.var ⟨0, "p"⟩)) (.tmp 2))) (.and (.imp (.not (.lt (.tmp 1) (.lit 0))) (.isInt (.tmp 2))) (.forall_ .int (.imp (.not (.lt (.tmp 1) (.lit 0))) (.veq (.tmp 2) (.int (.tmp 3)))) (.forall_ .int (.and (.imp (.lt (.tmp 1) (.lit 0)) (.eq (.tmp 4) (.lit 0))) (.imp (.not (.lt (.tmp 1) (.lit 0))) (.eq (.tmp 4) (.tmp 3)))) (.post .init [(.int (.tmp 4))]))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₂, hres, h⟩ => .intro p₀_0 (.intro p₀_1 (.intro result₂ (⟨hva, hres, hr0, hr1, h⟩))))
  kernel_show (((Outcome.isOk (fieldV p₀ 0) = true) ∧ (∀ t0 : Value, ((fieldV p₀ 0) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (((¬ (t1 < (0 : Int))) → (Outcome.isOk (fieldV p₀ 0) = true)) ∧ (∀ t2 : Value, ((¬ (t1 < (0 : Int))) → ((fieldV p₀ 0) = .ok t2)) → (((¬ (t1 < (0 : Int))) → (Value.isInt t2 = true)) ∧ (∀ t3 : Int, ((¬ (t1 < (0 : Int))) → (t2 = (Value.int t3))) → (∀ t4 : Int, (((t1 < (0 : Int)) → (t4 = (0 : Int))) ∧ ((¬ (t1 < (0 : Int))) → (t4 = t3))) → (∃ (result₂ : Int), (Value.int t4) = .int result₂ ∧ (isSInt32 result₂) ∧ (result₂ ≥ 0))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `clampX` meets its contract: every call of `clampX` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clampX₁_correct : clampX₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clampX₁_fn]) (.cons .nil clampX₁_body) (by simp)

/-- The contract of `lowest`. -/
def lowest₈_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (p₃_0 : Int) (p₃_1 : Int) (d₄ : Int), arg0 = .record [.int p₃_0, .int p₃_1] ∧ arg1 = .int d₄ ∧ isSInt32 p₃_0 ∧ isSInt32 p₃_1 ∧ (isSInt32 d₄) ∧ ((d₄ ≥ 0) ∧ (d₄ ≤ 10))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (p₃_0 : Int) (p₃_1 : Int) (d₄ : Int) (result₉ : Int), arg0 = .record [.int p₃_0, .int p₃_1] ∧ arg1 = .int d₄ ∧ res = .int result₉ ∧ isSInt32 p₃_0 ∧ isSInt32 p₃_1 ∧ (isSInt32 result₉) ∧ (result₉ ≥ (0 - 10))
      | _, _, _, _ => False }

/-- `let lowest p d = ...`, with its contract. -/
def lowest₈_fn : RecFun where
  name := ⟨8, "lowest"⟩
  recursive := false
  x := ⟨3, "p"⟩
  rest := [⟨4, "d"⟩]
  body := (.letin ⟨5, "q"⟩ (.var ⟨3, "p"⟩) (.letin ⟨6, "q"⟩ (.setField (.var ⟨5, "q"⟩) 1 (.var ⟨4, "d"⟩)) (.ite (.binop .lt (.field (.var ⟨6, "q"⟩) 0) (.int 0)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.var ⟨4, "d"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨6, "q"⟩) 1))))
  ρ := [(⟨1, "clampX"⟩, clampX₁_fn.clos)]
  spec := lowest₈_spec

/-- The result of `lowest` is an integer. -/
theorem lowest₈_gives : lowest₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [lowest₈_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `lowest`. If the proof fails, write one by hand. -/
theorem lowest₈_body : lowest₈_fn.BodyOk .none [lowest₈_fn, clampX₁_fn] := by
  intro p₃ va1 μ ⟨p₃_0, p₃_1, d₄, hva0, hva1, hr0, hr1, hpre⟩
  subst hva1
  apply Vc.vc_body [⟨4, "d"⟩] [⟨3, "p"⟩] [] []
    (fun (result₉_v : Value) (μ' : Store) => ∃ (result₉ : Int), result₉_v = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ ≥ (0 - 10)))
    [(⟨8, "lowest"⟩, none), (⟨1, "clampX"⟩, none)] [.value, .value] [] [] true
    (.and (.vok (.setField 1 (.var ⟨3, "p"⟩) (.int (.var ⟨4, "d"⟩)))) (.forall_ .val (.vgives (.setField 1 (.var ⟨3, "p"⟩) (.int (.var ⟨4, "d"⟩))) (.tmp 0)) (.and (.vok (.field 0 (.tmp 0))) (.forall_ .val (.vgives (.field 0 (.tmp 0)) (.tmp 1)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 2))) (.forall_ .int (.imp (.lt (.tmp 2) (.lit 0)) (.eq (.tmp 3) (.sub (.lit 0) (.var ⟨4, "d"⟩)))) (.and (.imp (.lt (.tmp 2) (.lit 0)) (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647)))) (.and (.imp (.not (.lt (.tmp 2) (.lit 0))) (.vok (.field 1 (.tmp 0)))) (.forall_ .val (.imp (.not (.lt (.tmp 2) (.lit 0))) (.vgives (.field 1 (.tmp 0)) (.tmp 4))) (.and (.imp (.not (.lt (.tmp 2) (.lit 0))) (.isInt (.tmp 4))) (.forall_ .int (.imp (.not (.lt (.tmp 2) (.lit 0))) (.veq (.tmp 4) (.int (.tmp 5)))) (.forall_ .int (.and (.imp (.lt (.tmp 2) (.lit 0)) (.eq (.tmp 6) (.tmp 3))) (.imp (.not (.lt (.tmp 2) (.lit 0))) (.eq (.tmp 6) (.tmp 5)))) (.post .init [(.int (.tmp 6))]))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₉, hres, h⟩ => .intro p₃_0 (.intro p₃_1 (.intro d₄ (.intro result₉ (⟨hva0, rfl, hres, hr0, hr1, h⟩)))))
  kernel_show (((Outcome.isOk (setFieldV p₃ 1 (Value.int d₄)) = true) ∧ (∀ t0 : Value, ((setFieldV p₃ 1 (Value.int d₄)) = .ok t0) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t1 : Value, ((fieldV t0 0) = .ok t1) → ((Value.isInt t1 = true) ∧ (∀ t2 : Int, (t1 = (Value.int t2)) → (∀ t3 : Int, ((t2 < (0 : Int)) → (t3 = ((0 : Int) - d₄))) → (((t2 < (0 : Int)) → (((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int)))) ∧ (((¬ (t2 < (0 : Int))) → (Outcome.isOk (fieldV t0 1) = true)) ∧ (∀ t4 : Value, ((¬ (t2 < (0 : Int))) → ((fieldV t0 1) = .ok t4)) → (((¬ (t2 < (0 : Int))) → (Value.isInt t4 = true)) ∧ (∀ t5 : Int, ((¬ (t2 < (0 : Int))) → (t4 = (Value.int t5))) → (∀ t6 : Int, (((t2 < (0 : Int)) → (t6 = t3)) ∧ ((¬ (t2 < (0 : Int))) → (t6 = t5))) → (∃ (result₉ : Int), (Value.int t6) = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ ≥ (0 - 10)))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `lowest` meets its contract: every call of `lowest` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem lowest₈_correct : lowest₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [lowest₈_fn, clampX₁_fn]) (.cons (.cons .nil clampX₁_body) lowest₈_body) (by simp)

/-- The contract of `sumOfShifted`. -/
def sumOfShifted₁₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => arg0 = .unit ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (result₁₄ : Int), arg0 = .unit ∧ res = .int result₁₄ ∧ (isSInt32 result₁₄) ∧ (result₁₄ = 3)
      | _, _, _, _ => False }

/-- `let sumOfShifted _ = ...`, with its contract. -/
def sumOfShifted₁₃_fn : RecFun where
  name := ⟨13, "sumOfShifted"⟩
  recursive := false
  x := ⟨10, "_"⟩
  body := (.letin ⟨11, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨11, "p"⟩) 0) (.field (.var ⟨11, "p"⟩) 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨8, "lowest"⟩, lowest₈_fn.clos), (⟨1, "clampX"⟩, clampX₁_fn.clos)]
  spec := sumOfShifted₁₃_spec

/-- The result of `sumOfShifted` is an integer. -/
theorem sumOfShifted₁₃_gives : sumOfShifted₁₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sumOfShifted₁₃_spec] at h
  split at h
  · obtain ⟨r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `sumOfShifted`. If the proof fails, write one by hand. -/
theorem sumOfShifted₁₃_body : sumOfShifted₁₃_fn.BodyOk .none [sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn] := by
  intro va μ ⟨hva, hpre⟩
  subst hva
  apply Vc.vc_body [] [] [] []
    (fun (result₁₄_v : Value) (μ' : Store) => ∃ (result₁₄ : Int), result₁₄_v = .int result₁₄ ∧ (isSInt32 result₁₄) ∧ (result₁₄ = 3))
    [(⟨13, "sumOfShifted"⟩, none), (⟨8, "lowest"⟩, none), (⟨1, "clampX"⟩, none)] [.value, .value, .value] [] [] true
    (.forall_ .val (.vgives (.record (.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))) (.tmp 0)) (.and (.vok (.field 0 (.tmp 0))) (.forall_ .val (.vgives (.field 0 (.tmp 0)) (.tmp 1)) (.and (.vok (.field 1 (.tmp 0))) (.forall_ .val (.vgives (.field 1 (.tmp 0)) (.tmp 2)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 3))) (.and (.isInt (.tmp 2)) (.forall_ .int (.veq (.tmp 2) (.int (.tmp 4))) (.forall_ .int (.eq (.tmp 5) (.add (.tmp 3) (.tmp 4))) (.and (.and (.le (.lit (-2147483648)) (.tmp 5)) (.le (.tmp 5) (.lit 2147483647))) (.post .init [(.int (.tmp 5))]))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₁₄, hres, h⟩ => .intro result₁₄ (⟨rfl, hres, h⟩))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil))))) = .ok t0) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t1 : Value, ((fieldV t0 0) = .ok t1) → ((Outcome.isOk (fieldV t0 1) = true) ∧ (∀ t2 : Value, ((fieldV t0 1) = .ok t2) → ((Value.isInt t1 = true) ∧ (∀ t3 : Int, (t1 = (Value.int t3)) → ((Value.isInt t2 = true) ∧ (∀ t4 : Int, (t2 = (Value.int t4)) → (∀ t5 : Int, (t5 = (t3 + t4)) → ((((-2147483648 : Int) ≤ t5) ∧ (t5 ≤ (2147483647 : Int))) ∧ (∃ (result₁₄ : Int), (Value.int t5) = .int result₁₄ ∧ (isSInt32 result₁₄) ∧ (result₁₄ = 3))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sumOfShifted` meets its contract: every call of `sumOfShifted` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sumOfShifted₁₃_correct : sumOfShifted₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn]) (.cons (.cons (.cons .nil clampX₁_body) lowest₈_body) sumOfShifted₁₃_body) (by simp)

/-- The contract of `next`. -/
def next₁₇_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (p₁₅_0 : Int) (p₁₅_1 : Int), arg0 = .record [.int p₁₅_0, .int p₁₅_1] ∧ isSInt32 p₁₅_0 ∧ isSInt32 p₁₅_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₁₅_0 : Int) (p₁₅_1 : Int) (result₁₈ : Int), arg0 = .record [.int p₁₅_0, .int p₁₅_1] ∧ res = .int result₁₈ ∧ isSInt32 p₁₅_0 ∧ isSInt32 p₁₅_1 ∧ (isSInt32 result₁₈) ∧ (result₁₈ ≥ 0)
      | _, _, _, _ => False }

/-- `let next p = ...`, with its contract. -/
def next₁₇_fn : RecFun where
  name := ⟨17, "next"⟩
  recursive := false
  x := ⟨15, "p"⟩
  body := (.ite (.binop .lt (.field (.var ⟨15, "p"⟩) 0) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨15, "p"⟩) 0) (.int 1)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨13, "sumOfShifted"⟩, sumOfShifted₁₃_fn.clos), (⟨8, "lowest"⟩, lowest₈_fn.clos), (⟨1, "clampX"⟩, clampX₁_fn.clos)]
  spec := next₁₇_spec

/-- The result of `next` is an integer. -/
theorem next₁₇_gives : next₁₇_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [next₁₇_spec] at h
  split at h
  · obtain ⟨_, _, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₁₇_body : next₁₇_fn.BodyOk .none [next₁₇_fn, sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn] := by
  intro p₁₅ μ ⟨p₁₅_0, p₁₅_1, hva, hr0, hr1, hpre⟩
  apply Vc.vc_body [] [⟨15, "p"⟩] [] []
    (fun (result₁₈_v : Value) (μ' : Store) => ∃ (result₁₈ : Int), result₁₈_v = .int result₁₈ ∧ (isSInt32 result₁₈) ∧ (result₁₈ ≥ 0))
    [(⟨17, "next"⟩, none), (⟨13, "sumOfShifted"⟩, none), (⟨8, "lowest"⟩, none), (⟨1, "clampX"⟩, none)] [.value, .value, .value, .value] [] [] true
    (.and (.vok (.field 0 (.var ⟨15, "p"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨15, "p"⟩)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forall_ .int (.veq (.tmp 0) (.int (.tmp 1))) (.and (.imp (.not (.lt (.tmp 1) (.lit 0))) (.vok (.field 0 (.var ⟨15, "p"⟩)))) (.forall_ .val (.imp (.not (.lt (.tmp 1) (.lit 0))) (.vgives (.field 0 (.var ⟨15, "p"⟩)) (.tmp 2))) (.and (.imp (.not (.lt (.tmp 1) (.lit 0))) (.isInt (.tmp 2))) (.forall_ .int (.imp (.not (.lt (.tmp 1) (.lit 0))) (.veq (.tmp 2) (.int (.tmp 3)))) (.forall_ .int (.imp (.not (.lt (.tmp 1) (.lit 0))) (.eq (.tmp 4) (.add (.tmp 3) (.lit 1)))) (.and (.imp (.not (.lt (.tmp 1) (.lit 0))) (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647)))) (.forall_ .int (.and (.imp (.lt (.tmp 1) (.lit 0)) (.eq (.tmp 5) (.lit 0))) (.imp (.not (.lt (.tmp 1) (.lit 0))) (.eq (.tmp 5) (.tmp 4)))) (.post .init [(.int (.tmp 5))]))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₁₈, hres, h⟩ => .intro p₁₅_0 (.intro p₁₅_1 (.intro result₁₈ (⟨hva, hres, hr0, hr1, h⟩))))
  kernel_show (((Outcome.isOk (fieldV p₁₅ 0) = true) ∧ (∀ t0 : Value, ((fieldV p₁₅ 0) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (((¬ (t1 < (0 : Int))) → (Outcome.isOk (fieldV p₁₅ 0) = true)) ∧ (∀ t2 : Value, ((¬ (t1 < (0 : Int))) → ((fieldV p₁₅ 0) = .ok t2)) → (((¬ (t1 < (0 : Int))) → (Value.isInt t2 = true)) ∧ (∀ t3 : Int, ((¬ (t1 < (0 : Int))) → (t2 = (Value.int t3))) → (∀ t4 : Int, ((¬ (t1 < (0 : Int))) → (t4 = (t3 + (1 : Int)))) → (((¬ (t1 < (0 : Int))) → (((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int)))) ∧ (∀ t5 : Int, (((t1 < (0 : Int)) → (t5 = (0 : Int))) ∧ ((¬ (t1 < (0 : Int))) → (t5 = t4))) → (∃ (result₁₈ : Int), (Value.int t5) = .int result₁₈ ∧ (isSInt32 result₁₈) ∧ (result₁₈ ≥ 0))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₁₇_correct : next₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₁₇_fn, sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn]) (.cons (.cons (.cons (.cons .nil clampX₁_body) lowest₈_body) sumOfShifted₁₃_body) next₁₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let p = {(let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)); 4} in (let _ = (clampX p) in (let _ = ((lowest p) 2) in (let _ = (next p) in (sumOfShifted ())))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₁₇_fn, sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn] (.letin ⟨20, "p"⟩ (.record [(.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))), (.int 4)]) (.letin ⟨21, "_"⟩ (.app (.var ⟨1, "clampX"⟩) (.var ⟨20, "p"⟩)) (.letin ⟨22, "_"⟩ (.app (.app (.var ⟨8, "lowest"⟩) (.var ⟨20, "p"⟩)) (.int 2)) (.letin ⟨23, "_"⟩ (.app (.var ⟨17, "next"⟩) (.var ⟨20, "p"⟩)) (.app (.var ⟨13, "sumOfShifted"⟩) .unit))))) (fun _ _ => True) [(⟨17, "next"⟩, next₁₇_fn.clos), (⟨13, "sumOfShifted"⟩, sumOfShifted₁₃_fn.clos), (⟨8, "lowest"⟩, lowest₈_fn.clos), (⟨1, "clampX"⟩, clampX₁_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨17, "next"⟩, some 1), (⟨13, "sumOfShifted"⟩, some 1), (⟨8, "lowest"⟩, some 2), (⟨1, "clampX"⟩, some 1)] [.int, .int, .int, .int] [] []
    (.forall_ .int (.eq (.tmp 0) (.lit (-3))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.forall_ .val (.vgives (.record (.cons (.int (.tmp 0)) (.cons (.int (.lit 4)) .nil))) (.tmp 1)) (.and (.pre 3 [(.tmp 1)] .init) (.forall_ .int .tt (.forall_ .store (.postOf 3 [(.tmp 1)] .init (.int (.tmp 2)) (.tmp 3)) (.forall_ .int (.eq (.tmp 4) (.tmp 2)) (.and (.pre 2 [(.tmp 1), (.int (.lit 2))] (.tmp 3)) (.forall_ .int .tt (.forall_ .store (.postOf 2 [(.tmp 1), (.int (.lit 2))] (.tmp 3) (.int (.tmp 5)) (.tmp 6)) (.forall_ .int (.eq (.tmp 7) (.tmp 5)) (.and (.pre 0 [(.tmp 1)] (.tmp 6)) (.forall_ .int .tt (.forall_ .store (.postOf 0 [(.tmp 1)] (.tmp 6) (.int (.tmp 8)) (.tmp 9)) (.forall_ .int (.eq (.tmp 10) (.tmp 8)) (.and (.pre 1 [.unit] (.tmp 9)) (.forall_ .int .tt (.forall_ .store (.postOf 1 [.unit] (.tmp 9) (.int (.tmp 11)) (.tmp 12)) (.post (.tmp 12) [])))))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨next₁₇_gives, sumOfShifted₁₃_gives, lowest₈_gives, clampX₁_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show (∀ t0 : Int, (t0 = (-3 : Int)) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∀ t1 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int t0) (Value.cons (Value.int (4 : Int)) Value.nil))))) = .ok t1) → ((clampX₁_spec.pre [t1] (μ)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (clampX₁_spec.post [t1] (μ) (Value.int t2) (t3)) → (∀ t4 : Int, (t4 = t2) → ((lowest₈_spec.pre [t1, (Value.int (2 : Int))] (t3)) ∧ (∀ t5 : Int, True → (∀ t6 : Store, (lowest₈_spec.post [t1, (Value.int (2 : Int))] (t3) (Value.int t5) (t6)) → (∀ t7 : Int, (t7 = t5) → ((next₁₇_spec.pre [t1] (t6)) ∧ (∀ t8 : Int, True → (∀ t9 : Store, (next₁₇_spec.post [t1] (t6) (Value.int t8) (t9)) → (∀ t10 : Int, (t10 = t8) → ((sumOfShifted₁₃_spec.pre [Value.unit] (t9)) ∧ (∀ t11 : Int, True → (∀ t12 : Store, (sumOfShifted₁₃_spec.post [Value.unit] (t9) (Value.int t11) (t12)) → True))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, next₁₇_spec, sumOfShifted₁₃_spec, lowest₈_spec, clampX₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let p = {(let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)); 4} in (let _ = (clampX p) in (let _ = ((lowest p) 2) in (let _ = (next p) in (sumOfShifted ())))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨20, "p"⟩ (.record [(.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))), (.int 4)]) (.letin ⟨21, "_"⟩ (.app (.var ⟨1, "clampX"⟩) (.var ⟨20, "p"⟩)) (.letin ⟨22, "_"⟩ (.app (.app (.var ⟨8, "lowest"⟩) (.var ⟨20, "p"⟩)) (.int 2)) (.letin ⟨23, "_"⟩ (.app (.var ⟨17, "next"⟩) (.var ⟨20, "p"⟩)) (.app (.var ⟨13, "sumOfShifted"⟩) .unit))))) (fun _ _ => True) [(⟨17, "next"⟩, next₁₇_fn.clos), (⟨13, "sumOfShifted"⟩, sumOfShifted₁₃_fn.clos), (⟨8, "lowest"⟩, lowest₈_fn.clos), (⟨1, "clampX"⟩, clampX₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₁₇_fn, sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn]) (.cons (.cons (.cons (.cons .nil clampX₁_body) lowest₈_body) sumOfShifted₁₃_body) next₁₇_body) (top1_wp μ)
