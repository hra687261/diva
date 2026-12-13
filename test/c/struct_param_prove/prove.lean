import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clampX p = ...`, with its contract. -/
def clampX₇_fn : RecFun where
  name := ⟨7, "clampX"⟩
  recursive := false
  x := ⟨6, "p"⟩
  body := (.ite (.binop .lt (.field (.var ⟨6, "p"⟩) 0) (.int 0)) (.int 0) (.field (.var ⟨6, "p"⟩) 0))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₆_0 : Int) (p₆_1 : Int), arg0 = .record [.int p₆_0, .int p₆_1] ∧ isSInt32 p₆_0 ∧ isSInt32 p₆_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₆_0 : Int) (p₆_1 : Int) (result₈ : Int), arg0 = .record [.int p₆_0, .int p₆_1] ∧ res = .int result₈ ∧ isSInt32 p₆_0 ∧ isSInt32 p₆_1 ∧ (isSInt32 result₈) ∧ (result₈ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `clampX`. If the proof fails, write one by hand. -/
theorem clampX₇_body : clampX₇_fn.BodyOk .none [clampX₇_fn] := by
  intro va μ ⟨p₆_0, p₆_1, hva, hpre⟩
  subst hva
  simp [clampX₇_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clampX` meets its contract: every call of `clampX` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clampX₇_correct : clampX₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clampX₇_fn]) (.cons .nil clampX₇_body) (by simp)

/-- `let lowest p d = ...`, with its contract. -/
def lowest₁₄_fn : RecFun where
  name := ⟨14, "lowest"⟩
  recursive := false
  x := ⟨9, "p"⟩
  rest := [⟨10, "d"⟩]
  body := (.letin ⟨11, "q"⟩ (.var ⟨9, "p"⟩) (.letin ⟨12, "q"⟩ (.setField (.var ⟨11, "q"⟩) 1 (.var ⟨10, "d"⟩)) (.ite (.binop .lt (.field (.var ⟨12, "q"⟩) 0) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.var ⟨10, "d"⟩)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨12, "q"⟩) 1))))
  ρ := [(⟨7, "clampX"⟩, clampX₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (p₉_0 : Int) (p₉_1 : Int) (d₁₀ : Int), arg0 = .record [.int p₉_0, .int p₉_1] ∧ arg1 = .int d₁₀ ∧ isSInt32 p₉_0 ∧ isSInt32 p₉_1 ∧ (isSInt32 d₁₀) ∧ ((d₁₀ ≥ 0) ∧ (d₁₀ ≤ 10))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (p₉_0 : Int) (p₉_1 : Int) (d₁₀ : Int) (result₁₅ : Int), arg0 = .record [.int p₉_0, .int p₉_1] ∧ arg1 = .int d₁₀ ∧ res = .int result₁₅ ∧ isSInt32 p₉_0 ∧ isSInt32 p₉_1 ∧ (isSInt32 result₁₅) ∧ (result₁₅ ≥ (0 - 10))
      | _, _, _, _ => False }

/-- The proof obligation of `lowest`. If the proof fails, write one by hand. -/
theorem lowest₁₄_body : lowest₁₄_fn.BodyOk .none [lowest₁₄_fn, clampX₇_fn] := by
  intro va0 va1 μ ⟨p₉_0, p₉_1, d₁₀, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [lowest₁₄_fn, clampX₇_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `lowest` meets its contract: every call of `lowest` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem lowest₁₄_correct : lowest₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [lowest₁₄_fn, clampX₇_fn]) (.cons (.cons .nil clampX₇_body) lowest₁₄_body) (by simp)

/-- `let sumOfShifted _ = ...`, with its contract. -/
def sumOfShifted₁₉_fn : RecFun where
  name := ⟨19, "sumOfShifted"⟩
  recursive := false
  x := ⟨16, "_"⟩
  body := (.letin ⟨17, "p"⟩ (.record (.cons (.int 1) (.cons (.int 2) .nil))) (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨17, "p"⟩) 0) (.field (.var ⟨17, "p"⟩) 1)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨14, "lowest"⟩, lowest₁₄_fn.clos), (⟨7, "clampX"⟩, clampX₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => arg0 = .unit ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (result₂₀ : Int), arg0 = .unit ∧ res = .int result₂₀ ∧ (isSInt32 result₂₀) ∧ (result₂₀ = 3)
      | _, _, _, _ => False }

/-- The proof obligation of `sumOfShifted`. If the proof fails, write one by hand. -/
theorem sumOfShifted₁₉_body : sumOfShifted₁₉_fn.BodyOk .none [sumOfShifted₁₉_fn, lowest₁₄_fn, clampX₇_fn] := by
  intro va μ ⟨hva, hpre⟩
  subst hva
  simp [sumOfShifted₁₉_fn, lowest₁₄_fn, clampX₇_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sumOfShifted` meets its contract: every call of `sumOfShifted` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sumOfShifted₁₉_correct : sumOfShifted₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sumOfShifted₁₉_fn, lowest₁₄_fn, clampX₇_fn]) (.cons (.cons (.cons .nil clampX₇_body) lowest₁₄_body) sumOfShifted₁₉_body) (by simp)

/-- `let next p = ...`, with its contract. -/
def next₂₃_fn : RecFun where
  name := ⟨23, "next"⟩
  recursive := false
  x := ⟨21, "p"⟩
  body := (.ite (.binop .lt (.field (.var ⟨21, "p"⟩) 0) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨21, "p"⟩) 0) (.int 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨19, "sumOfShifted"⟩, sumOfShifted₁₉_fn.clos), (⟨14, "lowest"⟩, lowest₁₄_fn.clos), (⟨7, "clampX"⟩, clampX₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₂₁_0 : Int) (p₂₁_1 : Int), arg0 = .record [.int p₂₁_0, .int p₂₁_1] ∧ isSInt32 p₂₁_0 ∧ isSInt32 p₂₁_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₂₁_0 : Int) (p₂₁_1 : Int) (result₂₄ : Int), arg0 = .record [.int p₂₁_0, .int p₂₁_1] ∧ res = .int result₂₄ ∧ isSInt32 p₂₁_0 ∧ isSInt32 p₂₁_1 ∧ (isSInt32 result₂₄) ∧ (result₂₄ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₂₃_body : next₂₃_fn.BodyOk .none [next₂₃_fn, sumOfShifted₁₉_fn, lowest₁₄_fn, clampX₇_fn] := by
  intro va μ ⟨p₂₁_0, p₂₁_1, hva, hpre⟩
  subst hva
  simp [next₂₃_fn, sumOfShifted₁₉_fn, lowest₁₄_fn, clampX₇_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₂₃_correct : next₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₂₃_fn, sumOfShifted₁₉_fn, lowest₁₄_fn, clampX₇_fn]) (.cons (.cons (.cons (.cons .nil clampX₇_body) lowest₁₄_body) sumOfShifted₁₉_body) next₂₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let p = {(let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)); 4} in (let _ = (clampX p) in (let _ = ((lowest p) 2) in (let _ = (next p) in (sumOfShifted ())))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₂₃_fn, sumOfShifted₁₉_fn, lowest₁₄_fn, clampX₇_fn] (.letin ⟨26, "p"⟩ (.record (.cons (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.cons (.int 4) .nil))) (.letin ⟨27, "_"⟩ (.app (.var ⟨7, "clampX"⟩) (.var ⟨26, "p"⟩)) (.letin ⟨28, "_"⟩ (.app (.app (.var ⟨14, "lowest"⟩) (.var ⟨26, "p"⟩)) (.int 2)) (.letin ⟨29, "_"⟩ (.app (.var ⟨23, "next"⟩) (.var ⟨26, "p"⟩)) (.app (.var ⟨19, "sumOfShifted"⟩) .unit))))) (fun _ _ => True) [(⟨23, "next"⟩, next₂₃_fn.clos), (⟨19, "sumOfShifted"⟩, sumOfShifted₁₉_fn.clos), (⟨14, "lowest"⟩, lowest₁₄_fn.clos), (⟨7, "clampX"⟩, clampX₇_fn.clos)] μ := by
  simp [next₂₃_fn, sumOfShifted₁₉_fn, lowest₁₄_fn, clampX₇_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let p = {(let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)); 4} in (let _ = (clampX p) in (let _ = ((lowest p) 2) in (let _ = (next p) in (sumOfShifted ())))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨26, "p"⟩ (.record (.cons (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.cons (.int 4) .nil))) (.letin ⟨27, "_"⟩ (.app (.var ⟨7, "clampX"⟩) (.var ⟨26, "p"⟩)) (.letin ⟨28, "_"⟩ (.app (.app (.var ⟨14, "lowest"⟩) (.var ⟨26, "p"⟩)) (.int 2)) (.letin ⟨29, "_"⟩ (.app (.var ⟨23, "next"⟩) (.var ⟨26, "p"⟩)) (.app (.var ⟨19, "sumOfShifted"⟩) .unit))))) (fun _ _ => True) [(⟨23, "next"⟩, next₂₃_fn.clos), (⟨19, "sumOfShifted"⟩, sumOfShifted₁₉_fn.clos), (⟨14, "lowest"⟩, lowest₁₄_fn.clos), (⟨7, "clampX"⟩, clampX₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₂₃_fn, sumOfShifted₁₉_fn, lowest₁₄_fn, clampX₇_fn]) (.cons (.cons (.cons (.cons .nil clampX₇_body) lowest₁₄_body) sumOfShifted₁₉_body) next₂₃_body) (top1_wp μ)
