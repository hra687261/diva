import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clampX p = ...`, with its contract. -/
def clampX₁_fn : RecFun where
  name := ⟨1, "clampX"⟩
  recursive := false
  x := ⟨0, "p"⟩
  body := (.ite (.binop .lt (.field (.var ⟨0, "p"⟩) 0) (.int 0)) (.int 0) (.field (.var ⟨0, "p"⟩) 0))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₀_0 : Int) (p₀_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₀_0 : Int) (p₀_1 : Int) (result₂ : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ res = .int result₂ ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ (isSInt32 result₂) ∧ (result₂ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `clampX`. If the proof fails, write one by hand. -/
theorem clampX₁_body : clampX₁_fn.BodyOk .none [clampX₁_fn] := by
  intro p₀ μ ⟨p₀_0, p₀_1, hva, hr0, hr1, hpre⟩
  apply Vc.vc_body [] [⟨0, "p"⟩] []
    (fun result₂ : Int => (isSInt32 result₂) ∧ (result₂ ≥ 0))
    [(⟨1, "clampX"⟩, none)] [none] [] []
    (.and (.vok (.field 0 (.var ⟨0, "p"⟩))) (.forallVal (.vgives (.field 0 (.var ⟨0, "p"⟩)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.and (.imp (.not (.lt (.tmp 1) (.lit 0))) (.vok (.field 0 (.var ⟨0, "p"⟩)))) (.forallVal (.imp (.not (.lt (.tmp 1) (.lit 0))) (.vgives (.field 0 (.var ⟨0, "p"⟩)) (.tmp 2))) (.and (.imp (.not (.lt (.tmp 1) (.lit 0))) (.isInt (.tmp 2))) (.forallInt (.imp (.not (.lt (.tmp 1) (.lit 0))) (.veq (.tmp 2) (.int (.tmp 3)))) (.forallInt (.and (.imp (.lt (.tmp 1) (.lit 0)) (.eq (.tmp 4) (.lit 0))) (.imp (.not (.lt (.tmp 1) (.lit 0))) (.eq (.tmp 4) (.tmp 3)))) (.app 0 [(.int (.tmp 4))]))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro p₀_0 (.intro p₀_1 (.intro r (⟨hva, rfl, hr0, hr1, h⟩))))
  kernel_show (((Outcome.isOk (fieldV p₀ 0) = true) ∧ (∀ t0 : Value, ((fieldV p₀ 0) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (((¬ (t1 < (0 : Int))) → (Outcome.isOk (fieldV p₀ 0) = true)) ∧ (∀ t2 : Value, ((¬ (t1 < (0 : Int))) → ((fieldV p₀ 0) = .ok t2)) → (((¬ (t1 < (0 : Int))) → (Value.isInt t2 = true)) ∧ (∀ t3 : Int, ((¬ (t1 < (0 : Int))) → (t2 = (Value.int t3))) → (∀ t4 : Int, (((t1 < (0 : Int)) → (t4 = (0 : Int))) ∧ ((¬ (t1 < (0 : Int))) → (t4 = t3))) → ((isSInt32 t4) ∧ (t4 ≥ 0))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `clampX` meets its contract: every call of `clampX` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clampX₁_correct : clampX₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clampX₁_fn]) (.cons .nil clampX₁_body) (by simp)

/-- `let lowest p d = ...`, with its contract. -/
def lowest₈_fn : RecFun where
  name := ⟨8, "lowest"⟩
  recursive := false
  x := ⟨3, "p"⟩
  rest := [⟨4, "d"⟩]
  body := (.letin ⟨5, "q"⟩ (.var ⟨3, "p"⟩) (.letin ⟨6, "q"⟩ (.setField (.var ⟨5, "q"⟩) 1 (.var ⟨4, "d"⟩)) (.ite (.binop .lt (.field (.var ⟨6, "q"⟩) 0) (.int 0)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.var ⟨4, "d"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨6, "q"⟩) 1))))
  ρ := [(⟨1, "clampX"⟩, clampX₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (p₃_0 : Int) (p₃_1 : Int) (d₄ : Int), arg0 = .record [.int p₃_0, .int p₃_1] ∧ arg1 = .int d₄ ∧ isSInt32 p₃_0 ∧ isSInt32 p₃_1 ∧ (isSInt32 d₄) ∧ ((d₄ ≥ 0) ∧ (d₄ ≤ 10))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (p₃_0 : Int) (p₃_1 : Int) (d₄ : Int) (result₉ : Int), arg0 = .record [.int p₃_0, .int p₃_1] ∧ arg1 = .int d₄ ∧ res = .int result₉ ∧ isSInt32 p₃_0 ∧ isSInt32 p₃_1 ∧ (isSInt32 result₉) ∧ (result₉ ≥ (0 - 10))
      | _, _, _, _ => False }

/-- The proof obligation of `lowest`. If the proof fails, write one by hand. -/
theorem lowest₈_body : lowest₈_fn.BodyOk .none [lowest₈_fn, clampX₁_fn] := by
  intro p₃ va1 μ ⟨p₃_0, p₃_1, d₄, hva0, hva1, hr0, hr1, hpre⟩
  subst hva1
  apply Vc.vc_body [⟨4, "d"⟩] [⟨3, "p"⟩] []
    (fun result₉ : Int => (isSInt32 result₉) ∧ (result₉ ≥ (0 - 10)))
    [(⟨8, "lowest"⟩, none), (⟨1, "clampX"⟩, none)] [none, none] [] []
    (.and (.vok (.setField 1 (.var ⟨3, "p"⟩) (.int (.var ⟨4, "d"⟩)))) (.forallVal (.vgives (.setField 1 (.var ⟨3, "p"⟩) (.int (.var ⟨4, "d"⟩))) (.tmp 0)) (.and (.vok (.field 0 (.tmp 0))) (.forallVal (.vgives (.field 0 (.tmp 0)) (.tmp 1)) (.and (.isInt (.tmp 1)) (.forallInt (.veq (.tmp 1) (.int (.tmp 2))) (.forallInt (.imp (.lt (.tmp 2) (.lit 0)) (.eq (.tmp 3) (.sub (.lit 0) (.var ⟨4, "d"⟩)))) (.and (.imp (.lt (.tmp 2) (.lit 0)) (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647)))) (.and (.imp (.not (.lt (.tmp 2) (.lit 0))) (.vok (.field 1 (.tmp 0)))) (.forallVal (.imp (.not (.lt (.tmp 2) (.lit 0))) (.vgives (.field 1 (.tmp 0)) (.tmp 4))) (.and (.imp (.not (.lt (.tmp 2) (.lit 0))) (.isInt (.tmp 4))) (.forallInt (.imp (.not (.lt (.tmp 2) (.lit 0))) (.veq (.tmp 4) (.int (.tmp 5)))) (.forallInt (.and (.imp (.lt (.tmp 2) (.lit 0)) (.eq (.tmp 6) (.tmp 3))) (.imp (.not (.lt (.tmp 2) (.lit 0))) (.eq (.tmp 6) (.tmp 5)))) (.app 0 [(.int (.tmp 6))]))))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro p₃_0 (.intro p₃_1 (.intro d₄ (.intro r (⟨hva0, rfl, rfl, hr0, hr1, h⟩)))))
  kernel_show (((Outcome.isOk (setFieldV p₃ 1 (Value.int d₄)) = true) ∧ (∀ t0 : Value, ((setFieldV p₃ 1 (Value.int d₄)) = .ok t0) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t1 : Value, ((fieldV t0 0) = .ok t1) → ((Value.isInt t1 = true) ∧ (∀ t2 : Int, (t1 = (Value.int t2)) → (∀ t3 : Int, ((t2 < (0 : Int)) → (t3 = ((0 : Int) - d₄))) → (((t2 < (0 : Int)) → (((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int)))) ∧ (((¬ (t2 < (0 : Int))) → (Outcome.isOk (fieldV t0 1) = true)) ∧ (∀ t4 : Value, ((¬ (t2 < (0 : Int))) → ((fieldV t0 1) = .ok t4)) → (((¬ (t2 < (0 : Int))) → (Value.isInt t4 = true)) ∧ (∀ t5 : Int, ((¬ (t2 < (0 : Int))) → (t4 = (Value.int t5))) → (∀ t6 : Int, (((t2 < (0 : Int)) → (t6 = t3)) ∧ ((¬ (t2 < (0 : Int))) → (t6 = t5))) → ((isSInt32 t6) ∧ (t6 ≥ (0 - 10)))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `lowest` meets its contract: every call of `lowest` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem lowest₈_correct : lowest₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [lowest₈_fn, clampX₁_fn]) (.cons (.cons .nil clampX₁_body) lowest₈_body) (by simp)

/-- `let sumOfShifted _ = ...`, with its contract. -/
def sumOfShifted₁₃_fn : RecFun where
  name := ⟨13, "sumOfShifted"⟩
  recursive := false
  x := ⟨10, "_"⟩
  body := (.letin ⟨11, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨11, "p"⟩) 0) (.field (.var ⟨11, "p"⟩) 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨8, "lowest"⟩, lowest₈_fn.clos), (⟨1, "clampX"⟩, clampX₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => arg0 = .unit ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (result₁₄ : Int), arg0 = .unit ∧ res = .int result₁₄ ∧ (isSInt32 result₁₄) ∧ (result₁₄ = 3)
      | _, _, _, _ => False }

/-- The proof obligation of `sumOfShifted`. If the proof fails, write one by hand. -/
theorem sumOfShifted₁₃_body : sumOfShifted₁₃_fn.BodyOk .none [sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn] := by
  intro va μ ⟨hva, hpre⟩
  subst hva
  apply Vc.vc_body [] [] []
    (fun result₁₄ : Int => (isSInt32 result₁₄) ∧ (result₁₄ = 3))
    [(⟨13, "sumOfShifted"⟩, none), (⟨8, "lowest"⟩, none), (⟨1, "clampX"⟩, none)] [none, none, none] [] []
    (.forallVal (.vgives (.record (.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))) (.tmp 0)) (.and (.vok (.field 0 (.tmp 0))) (.forallVal (.vgives (.field 0 (.tmp 0)) (.tmp 1)) (.and (.vok (.field 1 (.tmp 0))) (.forallVal (.vgives (.field 1 (.tmp 0)) (.tmp 2)) (.and (.isInt (.tmp 1)) (.forallInt (.veq (.tmp 1) (.int (.tmp 3))) (.and (.isInt (.tmp 2)) (.forallInt (.veq (.tmp 2) (.int (.tmp 4))) (.forallInt (.eq (.tmp 5) (.add (.tmp 3) (.tmp 4))) (.and (.and (.le (.lit (-2147483648)) (.tmp 5)) (.le (.tmp 5) (.lit 2147483647))) (.app 0 [(.int (.tmp 5))]))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro r (⟨rfl, rfl, h⟩))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil))))) = .ok t0) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t1 : Value, ((fieldV t0 0) = .ok t1) → ((Outcome.isOk (fieldV t0 1) = true) ∧ (∀ t2 : Value, ((fieldV t0 1) = .ok t2) → ((Value.isInt t1 = true) ∧ (∀ t3 : Int, (t1 = (Value.int t3)) → ((Value.isInt t2 = true) ∧ (∀ t4 : Int, (t2 = (Value.int t4)) → (∀ t5 : Int, (t5 = (t3 + t4)) → ((((-2147483648 : Int) ≤ t5) ∧ (t5 ≤ (2147483647 : Int))) ∧ ((isSInt32 t5) ∧ (t5 = 3))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `sumOfShifted` meets its contract: every call of `sumOfShifted` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sumOfShifted₁₃_correct : sumOfShifted₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn]) (.cons (.cons (.cons .nil clampX₁_body) lowest₈_body) sumOfShifted₁₃_body) (by simp)

/-- `let next p = ...`, with its contract. -/
def next₁₇_fn : RecFun where
  name := ⟨17, "next"⟩
  recursive := false
  x := ⟨15, "p"⟩
  body := (.ite (.binop .lt (.field (.var ⟨15, "p"⟩) 0) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨15, "p"⟩) 0) (.int 1)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨13, "sumOfShifted"⟩, sumOfShifted₁₃_fn.clos), (⟨8, "lowest"⟩, lowest₈_fn.clos), (⟨1, "clampX"⟩, clampX₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₁₅_0 : Int) (p₁₅_1 : Int), arg0 = .record [.int p₁₅_0, .int p₁₅_1] ∧ isSInt32 p₁₅_0 ∧ isSInt32 p₁₅_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₁₅_0 : Int) (p₁₅_1 : Int) (result₁₈ : Int), arg0 = .record [.int p₁₅_0, .int p₁₅_1] ∧ res = .int result₁₈ ∧ isSInt32 p₁₅_0 ∧ isSInt32 p₁₅_1 ∧ (isSInt32 result₁₈) ∧ (result₁₈ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₁₇_body : next₁₇_fn.BodyOk .none [next₁₇_fn, sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn] := by
  intro p₁₅ μ ⟨p₁₅_0, p₁₅_1, hva, hr0, hr1, hpre⟩
  apply Vc.vc_body [] [⟨15, "p"⟩] []
    (fun result₁₈ : Int => (isSInt32 result₁₈) ∧ (result₁₈ ≥ 0))
    [(⟨17, "next"⟩, none), (⟨13, "sumOfShifted"⟩, none), (⟨8, "lowest"⟩, none), (⟨1, "clampX"⟩, none)] [none, none, none, none] [] []
    (.and (.vok (.field 0 (.var ⟨15, "p"⟩))) (.forallVal (.vgives (.field 0 (.var ⟨15, "p"⟩)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.and (.imp (.not (.lt (.tmp 1) (.lit 0))) (.vok (.field 0 (.var ⟨15, "p"⟩)))) (.forallVal (.imp (.not (.lt (.tmp 1) (.lit 0))) (.vgives (.field 0 (.var ⟨15, "p"⟩)) (.tmp 2))) (.and (.imp (.not (.lt (.tmp 1) (.lit 0))) (.isInt (.tmp 2))) (.forallInt (.imp (.not (.lt (.tmp 1) (.lit 0))) (.veq (.tmp 2) (.int (.tmp 3)))) (.forallInt (.imp (.not (.lt (.tmp 1) (.lit 0))) (.eq (.tmp 4) (.add (.tmp 3) (.lit 1)))) (.and (.imp (.not (.lt (.tmp 1) (.lit 0))) (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647)))) (.forallInt (.and (.imp (.lt (.tmp 1) (.lit 0)) (.eq (.tmp 5) (.lit 0))) (.imp (.not (.lt (.tmp 1) (.lit 0))) (.eq (.tmp 5) (.tmp 4)))) (.app 0 [(.int (.tmp 5))]))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro p₁₅_0 (.intro p₁₅_1 (.intro r (⟨hva, rfl, hr0, hr1, h⟩))))
  kernel_show (((Outcome.isOk (fieldV p₁₅ 0) = true) ∧ (∀ t0 : Value, ((fieldV p₁₅ 0) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (((¬ (t1 < (0 : Int))) → (Outcome.isOk (fieldV p₁₅ 0) = true)) ∧ (∀ t2 : Value, ((¬ (t1 < (0 : Int))) → ((fieldV p₁₅ 0) = .ok t2)) → (((¬ (t1 < (0 : Int))) → (Value.isInt t2 = true)) ∧ (∀ t3 : Int, ((¬ (t1 < (0 : Int))) → (t2 = (Value.int t3))) → (∀ t4 : Int, ((¬ (t1 < (0 : Int))) → (t4 = (t3 + (1 : Int)))) → (((¬ (t1 < (0 : Int))) → (((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int)))) ∧ (∀ t5 : Int, (((t1 < (0 : Int)) → (t5 = (0 : Int))) ∧ ((¬ (t1 < (0 : Int))) → (t5 = t4))) → ((isSInt32 t5) ∧ (t5 ≥ 0))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₁₇_correct : next₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₁₇_fn, sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn]) (.cons (.cons (.cons (.cons .nil clampX₁_body) lowest₈_body) sumOfShifted₁₃_body) next₁₇_body) (by simp)

/-- The contract of `next` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def next₁₇_ispec : Vc.IntSpec where
  pre := fun
    | [p₁₅] => ∃ (p₁₅_0 : Int) (p₁₅_1 : Int), p₁₅ = .record [.int p₁₅_0, .int p₁₅_1] ∧ isSInt32 p₁₅_0 ∧ isSInt32 p₁₅_1 ∧ True
    | _ => False
  post := fun
    | [p₁₅, .int result₁₈] => ∃ (p₁₅_0 : Int) (p₁₅_1 : Int), p₁₅ = .record [.int p₁₅_0, .int p₁₅_1] ∧ isSInt32 p₁₅_0 ∧ isSInt32 p₁₅_1 ∧ (isSInt32 result₁₈) ∧ (result₁₈ ≥ 0)
    | _ => False

/-- `next₁₇_ispec` says what the contract of `next` says. -/
theorem next₁₇_link : next₁₇_ispec.Link next₁₇_fn.spec := by
  constructor
  · intro vs _ h
    simp only [next₁₇_ispec] at h
    split at h
    · obtain ⟨_, _, hr0, h⟩ := h
      exact ⟨_, _, hr0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [next₁₇_ispec] at hp
    split at hp
    · obtain ⟨_, _, r, h0, hv, h⟩ := h
      exact ⟨r, hv, _, _, h0, h⟩
    · exact hp.elim

/-- The contract of `sumOfShifted` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def sumOfShifted₁₃_ispec : Vc.IntSpec where
  pre := fun
    | [.unit] => True
    | _ => False
  post := fun
    | [.unit, .int result₁₄] => (isSInt32 result₁₄) ∧ (result₁₄ = 3)
    | _ => False

/-- `sumOfShifted₁₃_ispec` says what the contract of `sumOfShifted` says. -/
theorem sumOfShifted₁₃_link : sumOfShifted₁₃_ispec.Link sumOfShifted₁₃_fn.spec := by
  constructor
  · intro vs _ h
    simp only [sumOfShifted₁₃_ispec] at h
    split at h
    · exact ⟨rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [sumOfShifted₁₃_ispec] at hp
    split at hp
    · obtain ⟨r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `lowest` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def lowest₈_ispec : Vc.IntSpec where
  pre := fun
    | [p₃, .int d₄] => ∃ (p₃_0 : Int) (p₃_1 : Int), p₃ = .record [.int p₃_0, .int p₃_1] ∧ isSInt32 p₃_0 ∧ isSInt32 p₃_1 ∧ (isSInt32 d₄) ∧ ((d₄ ≥ 0) ∧ (d₄ ≤ 10))
    | _ => False
  post := fun
    | [p₃, .int d₄, .int result₉] => ∃ (p₃_0 : Int) (p₃_1 : Int), p₃ = .record [.int p₃_0, .int p₃_1] ∧ isSInt32 p₃_0 ∧ isSInt32 p₃_1 ∧ (isSInt32 result₉) ∧ (result₉ ≥ (0 - 10))
    | _ => False

/-- `lowest₈_ispec` says what the contract of `lowest` says. -/
theorem lowest₈_link : lowest₈_ispec.Link lowest₈_fn.spec := by
  constructor
  · intro vs _ h
    simp only [lowest₈_ispec] at h
    split at h
    · obtain ⟨_, _, hr0, h⟩ := h
      exact ⟨_, _, _, hr0, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [lowest₈_ispec] at hp
    split at hp
    · obtain ⟨_, _, _, r, h0, h1, hv, h⟩ := h
      cases h1
      exact ⟨r, hv, _, _, h0, h⟩
    · exact hp.elim

/-- The contract of `clampX` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def clampX₁_ispec : Vc.IntSpec where
  pre := fun
    | [p₀] => ∃ (p₀_0 : Int) (p₀_1 : Int), p₀ = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ True
    | _ => False
  post := fun
    | [p₀, .int result₂] => ∃ (p₀_0 : Int) (p₀_1 : Int), p₀ = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ (isSInt32 result₂) ∧ (result₂ ≥ 0)
    | _ => False

/-- `clampX₁_ispec` says what the contract of `clampX` says. -/
theorem clampX₁_link : clampX₁_ispec.Link clampX₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [clampX₁_ispec] at h
    split at h
    · obtain ⟨_, _, hr0, h⟩ := h
      exact ⟨_, _, hr0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [clampX₁_ispec] at hp
    split at hp
    · obtain ⟨_, _, r, h0, hv, h⟩ := h
      exact ⟨r, hv, _, _, h0, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let p = {(let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)); 4} in (let _ = (clampX p) in (let _ = ((lowest p) 2) in (let _ = (next p) in (sumOfShifted ())))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₁₇_fn, sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn] (.letin ⟨20, "p"⟩ (.record [(.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))), (.int 4)]) (.letin ⟨21, "_"⟩ (.app (.var ⟨1, "clampX"⟩) (.var ⟨20, "p"⟩)) (.letin ⟨22, "_"⟩ (.app (.app (.var ⟨8, "lowest"⟩) (.var ⟨20, "p"⟩)) (.int 2)) (.letin ⟨23, "_"⟩ (.app (.var ⟨17, "next"⟩) (.var ⟨20, "p"⟩)) (.app (.var ⟨13, "sumOfShifted"⟩) .unit))))) (fun _ _ => True) [(⟨17, "next"⟩, next₁₇_fn.clos), (⟨13, "sumOfShifted"⟩, sumOfShifted₁₃_fn.clos), (⟨8, "lowest"⟩, lowest₈_fn.clos), (⟨1, "clampX"⟩, clampX₁_fn.clos)] μ := by
  apply Vc.vc_top [(⟨17, "next"⟩, some 1), (⟨13, "sumOfShifted"⟩, some 1), (⟨8, "lowest"⟩, some 2), (⟨1, "clampX"⟩, some 1)] [some next₁₇_ispec, some sumOfShifted₁₃_ispec, some lowest₈_ispec, some clampX₁_ispec]
    (.forallInt (.eq (.tmp 0) (.lit (-3))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.forallVal (.vgives (.record (.cons (.int (.tmp 0)) (.cons (.int (.lit 4)) .nil))) (.tmp 1)) (.and (.app 7 [(.tmp 1)]) (.forallInt (.app 8 [(.tmp 1), (.int (.tmp 2))]) (.forallInt (.eq (.tmp 3) (.tmp 2)) (.and (.app 5 [(.tmp 1), (.int (.lit 2))]) (.forallInt (.app 6 [(.tmp 1), (.int (.lit 2)), (.int (.tmp 4))]) (.forallInt (.eq (.tmp 5) (.tmp 4)) (.and (.app 1 [(.tmp 1)]) (.forallInt (.app 2 [(.tmp 1), (.int (.tmp 6))]) (.forallInt (.eq (.tmp 7) (.tmp 6)) (.app 3 [.unit])))))))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨next₁₇_link, sumOfShifted₁₃_link, lowest₈_link, clampX₁_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (∀ t0 : Int, (t0 = (-3 : Int)) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∀ t1 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int t0) (Value.cons (Value.int (4 : Int)) Value.nil))))) = .ok t1) → ((∃ (p₀_0 : Int) (p₀_1 : Int), t1 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ True) ∧ (∀ t2 : Int, (∃ (p₀_0 : Int) (p₀_1 : Int), t1 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ (isSInt32 t2) ∧ (t2 ≥ 0)) → (∀ t3 : Int, (t3 = t2) → ((∃ (p₃_0 : Int) (p₃_1 : Int), t1 = .record [.int p₃_0, .int p₃_1] ∧ isSInt32 p₃_0 ∧ isSInt32 p₃_1 ∧ (isSInt32 (2 : Int)) ∧ (((2 : Int) ≥ 0) ∧ ((2 : Int) ≤ 10))) ∧ (∀ t4 : Int, (∃ (p₃_0 : Int) (p₃_1 : Int), t1 = .record [.int p₃_0, .int p₃_1] ∧ isSInt32 p₃_0 ∧ isSInt32 p₃_1 ∧ (isSInt32 t4) ∧ (t4 ≥ (0 - 10))) → (∀ t5 : Int, (t5 = t4) → ((∃ (p₁₅_0 : Int) (p₁₅_1 : Int), t1 = .record [.int p₁₅_0, .int p₁₅_1] ∧ isSInt32 p₁₅_0 ∧ isSInt32 p₁₅_1 ∧ True) ∧ (∀ t6 : Int, (∃ (p₁₅_0 : Int) (p₁₅_1 : Int), t1 = .record [.int p₁₅_0, .int p₁₅_1] ∧ isSInt32 p₁₅_0 ∧ isSInt32 p₁₅_1 ∧ (isSInt32 t6) ∧ (t6 ≥ 0)) → (∀ t7 : Int, (t7 = t6) → (True)))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let p = {(let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)); 4} in (let _ = (clampX p) in (let _ = ((lowest p) 2) in (let _ = (next p) in (sumOfShifted ())))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨20, "p"⟩ (.record [(.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))), (.int 4)]) (.letin ⟨21, "_"⟩ (.app (.var ⟨1, "clampX"⟩) (.var ⟨20, "p"⟩)) (.letin ⟨22, "_"⟩ (.app (.app (.var ⟨8, "lowest"⟩) (.var ⟨20, "p"⟩)) (.int 2)) (.letin ⟨23, "_"⟩ (.app (.var ⟨17, "next"⟩) (.var ⟨20, "p"⟩)) (.app (.var ⟨13, "sumOfShifted"⟩) .unit))))) (fun _ _ => True) [(⟨17, "next"⟩, next₁₇_fn.clos), (⟨13, "sumOfShifted"⟩, sumOfShifted₁₃_fn.clos), (⟨8, "lowest"⟩, lowest₈_fn.clos), (⟨1, "clampX"⟩, clampX₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₁₇_fn, sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn]) (.cons (.cons (.cons (.cons .nil clampX₁_body) lowest₈_body) sumOfShifted₁₃_body) next₁₇_body) (top1_wp μ)
