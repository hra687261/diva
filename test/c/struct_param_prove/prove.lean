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
  intro va μ ⟨p₀_0, p₀_1, hva, hpre⟩
  subst hva
  simp [clampX₁_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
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
  intro va0 va1 μ ⟨p₃_0, p₃_1, d₄, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [lowest₈_fn, clampX₁_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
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
    [(⟨13, "sumOfShifted"⟩, none), (⟨8, "lowest"⟩, none), (⟨1, "clampX"⟩, none)] [none, none, none] []
    (.allVal (.vgives (.record (.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))) (.tmp 0)) (.and (.vok (.field 0 (.tmp 0))) (.allVal (.vgives (.field 0 (.tmp 0)) (.tmp 1)) (.and (.vok (.field 1 (.tmp 0))) (.allVal (.vgives (.field 1 (.tmp 0)) (.tmp 2)) (.and (.isInt (.tmp 1)) (.allTmp (.veq (.tmp 1) (.int (.tmp 3))) (.and (.isInt (.tmp 2)) (.allTmp (.veq (.tmp 2) (.int (.tmp 4))) (.allTmp (.eq (.tmp 5) (.add (.tmp 3) (.tmp 4))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 5)) (.iff (.not (.eq (.tmp 6) (.lit 0))) (.le (.tmp 5) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 5))) (.iff (.not (.eq (.tmp 6) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 6) (.lit 0))) (.app 0 [(.int (.tmp 5))])))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro r (⟨rfl, rfl, h⟩))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil))))) = .ok t0) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t1 : Value, ((fieldV t0 0) = .ok t1) → ((Outcome.isOk (fieldV t0 1) = true) ∧ (∀ t2 : Value, ((fieldV t0 1) = .ok t2) → ((Value.isInt t1 = true) ∧ (∀ t3 : Int, (t1 = (Value.int t3)) → ((Value.isInt t2 = true) ∧ (∀ t4 : Int, (t2 = (Value.int t4)) → (∀ t5 : Int, (t5 = (t3 + t4)) → (∀ t6 : Int, ((((-2147483648 : Int) ≤ t5) → ((¬ (t6 = (0 : Int))) ↔ (t5 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t5)) → ((¬ (t6 = (0 : Int))) ↔ False))) → ((¬ (t6 = (0 : Int))) ∧ ((isSInt32 t5) ∧ (t5 = 3)))))))))))))))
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
  intro va μ ⟨p₁₅_0, p₁₅_1, hva, hpre⟩
  subst hva
  simp [next₁₇_fn, sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₁₇_correct : next₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₁₇_fn, sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn]) (.cons (.cons (.cons (.cons .nil clampX₁_body) lowest₈_body) sumOfShifted₁₃_body) next₁₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let p = {(let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)); 4} in (let _ = (clampX p) in (let _ = ((lowest p) 2) in (let _ = (next p) in (sumOfShifted ())))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₁₇_fn, sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn] (.letin ⟨20, "p"⟩ (.record [(.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))), (.int 4)]) (.letin ⟨21, "_"⟩ (.app (.var ⟨1, "clampX"⟩) (.var ⟨20, "p"⟩)) (.letin ⟨22, "_"⟩ (.app (.app (.var ⟨8, "lowest"⟩) (.var ⟨20, "p"⟩)) (.int 2)) (.letin ⟨23, "_"⟩ (.app (.var ⟨17, "next"⟩) (.var ⟨20, "p"⟩)) (.app (.var ⟨13, "sumOfShifted"⟩) .unit))))) (fun _ _ => True) [(⟨17, "next"⟩, next₁₇_fn.clos), (⟨13, "sumOfShifted"⟩, sumOfShifted₁₃_fn.clos), (⟨8, "lowest"⟩, lowest₈_fn.clos), (⟨1, "clampX"⟩, clampX₁_fn.clos)] μ := by
  simp [next₁₇_fn, sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let p = {(let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)); 4} in (let _ = (clampX p) in (let _ = ((lowest p) 2) in (let _ = (next p) in (sumOfShifted ())))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨20, "p"⟩ (.record [(.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))), (.int 4)]) (.letin ⟨21, "_"⟩ (.app (.var ⟨1, "clampX"⟩) (.var ⟨20, "p"⟩)) (.letin ⟨22, "_"⟩ (.app (.app (.var ⟨8, "lowest"⟩) (.var ⟨20, "p"⟩)) (.int 2)) (.letin ⟨23, "_"⟩ (.app (.var ⟨17, "next"⟩) (.var ⟨20, "p"⟩)) (.app (.var ⟨13, "sumOfShifted"⟩) .unit))))) (fun _ _ => True) [(⟨17, "next"⟩, next₁₇_fn.clos), (⟨13, "sumOfShifted"⟩, sumOfShifted₁₃_fn.clos), (⟨8, "lowest"⟩, lowest₈_fn.clos), (⟨1, "clampX"⟩, clampX₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₁₇_fn, sumOfShifted₁₃_fn, lowest₈_fn, clampX₁_fn]) (.cons (.cons (.cons (.cons .nil clampX₁_body) lowest₈_body) sumOfShifted₁₃_body) next₁₇_body) (top1_wp μ)
