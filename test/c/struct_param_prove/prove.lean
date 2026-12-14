import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clampX p = ...`, with its contract. -/
def clampX₈_fn : RecFun where
  name := ⟨8, "clampX"⟩
  recursive := false
  x := ⟨7, "p"⟩
  body := (.ite (.binop .lt (.field (.var ⟨7, "p"⟩) 0) (.int 0)) (.int 0) (.field (.var ⟨7, "p"⟩) 0))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₇_0 : Int) (p₇_1 : Int), arg0 = .record [.int p₇_0, .int p₇_1] ∧ isSInt32 p₇_0 ∧ isSInt32 p₇_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₇_0 : Int) (p₇_1 : Int) (result₉ : Int), arg0 = .record [.int p₇_0, .int p₇_1] ∧ res = .int result₉ ∧ isSInt32 p₇_0 ∧ isSInt32 p₇_1 ∧ (isSInt32 result₉) ∧ (result₉ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `clampX`. If the proof fails, write one by hand. -/
theorem clampX₈_body : clampX₈_fn.BodyOk .none [clampX₈_fn] := by
  intro va μ ⟨p₇_0, p₇_1, hva, hpre⟩
  subst hva
  simp [clampX₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clampX` meets its contract: every call of `clampX` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clampX₈_correct : clampX₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clampX₈_fn]) (.cons .nil clampX₈_body) (by simp)

/-- `let lowest p d = ...`, with its contract. -/
def lowest₁₅_fn : RecFun where
  name := ⟨15, "lowest"⟩
  recursive := false
  x := ⟨10, "p"⟩
  rest := [⟨11, "d"⟩]
  body := (.letin ⟨12, "q"⟩ (.var ⟨10, "p"⟩) (.letin ⟨13, "q"⟩ (.setField (.var ⟨12, "q"⟩) 1 (.var ⟨11, "d"⟩)) (.ite (.binop .lt (.field (.var ⟨13, "q"⟩) 0) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.var ⟨11, "d"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨13, "q"⟩) 1))))
  ρ := [(⟨8, "clampX"⟩, clampX₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (p₁₀_0 : Int) (p₁₀_1 : Int) (d₁₁ : Int), arg0 = .record [.int p₁₀_0, .int p₁₀_1] ∧ arg1 = .int d₁₁ ∧ isSInt32 p₁₀_0 ∧ isSInt32 p₁₀_1 ∧ (isSInt32 d₁₁) ∧ ((d₁₁ ≥ 0) ∧ (d₁₁ ≤ 10))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (p₁₀_0 : Int) (p₁₀_1 : Int) (d₁₁ : Int) (result₁₆ : Int), arg0 = .record [.int p₁₀_0, .int p₁₀_1] ∧ arg1 = .int d₁₁ ∧ res = .int result₁₆ ∧ isSInt32 p₁₀_0 ∧ isSInt32 p₁₀_1 ∧ (isSInt32 result₁₆) ∧ (result₁₆ ≥ (0 - 10))
      | _, _, _, _ => False }

/-- The proof obligation of `lowest`. If the proof fails, write one by hand. -/
theorem lowest₁₅_body : lowest₁₅_fn.BodyOk .none [lowest₁₅_fn, clampX₈_fn] := by
  intro va0 va1 μ ⟨p₁₀_0, p₁₀_1, d₁₁, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [lowest₁₅_fn, clampX₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `lowest` meets its contract: every call of `lowest` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem lowest₁₅_correct : lowest₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [lowest₁₅_fn, clampX₈_fn]) (.cons (.cons .nil clampX₈_body) lowest₁₅_body) (by simp)

/-- `let sumOfShifted _ = ...`, with its contract. -/
def sumOfShifted₂₀_fn : RecFun where
  name := ⟨20, "sumOfShifted"⟩
  recursive := false
  x := ⟨17, "_"⟩
  body := (.letin ⟨18, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨18, "p"⟩) 0) (.field (.var ⟨18, "p"⟩) 1)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨15, "lowest"⟩, lowest₁₅_fn.clos), (⟨8, "clampX"⟩, clampX₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => arg0 = .unit ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (result₂₁ : Int), arg0 = .unit ∧ res = .int result₂₁ ∧ (isSInt32 result₂₁) ∧ (result₂₁ = 3)
      | _, _, _, _ => False }

/-- The proof obligation of `sumOfShifted`. If the proof fails, write one by hand. -/
theorem sumOfShifted₂₀_body : sumOfShifted₂₀_fn.BodyOk .none [sumOfShifted₂₀_fn, lowest₁₅_fn, clampX₈_fn] := by
  intro va μ ⟨hva, hpre⟩
  subst hva
  simp [sumOfShifted₂₀_fn, lowest₁₅_fn, clampX₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sumOfShifted` meets its contract: every call of `sumOfShifted` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sumOfShifted₂₀_correct : sumOfShifted₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sumOfShifted₂₀_fn, lowest₁₅_fn, clampX₈_fn]) (.cons (.cons (.cons .nil clampX₈_body) lowest₁₅_body) sumOfShifted₂₀_body) (by simp)

/-- `let next p = ...`, with its contract. -/
def next₂₄_fn : RecFun where
  name := ⟨24, "next"⟩
  recursive := false
  x := ⟨22, "p"⟩
  body := (.ite (.binop .lt (.field (.var ⟨22, "p"⟩) 0) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨22, "p"⟩) 0) (.int 1)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨20, "sumOfShifted"⟩, sumOfShifted₂₀_fn.clos), (⟨15, "lowest"⟩, lowest₁₅_fn.clos), (⟨8, "clampX"⟩, clampX₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₂₂_0 : Int) (p₂₂_1 : Int), arg0 = .record [.int p₂₂_0, .int p₂₂_1] ∧ isSInt32 p₂₂_0 ∧ isSInt32 p₂₂_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₂₂_0 : Int) (p₂₂_1 : Int) (result₂₅ : Int), arg0 = .record [.int p₂₂_0, .int p₂₂_1] ∧ res = .int result₂₅ ∧ isSInt32 p₂₂_0 ∧ isSInt32 p₂₂_1 ∧ (isSInt32 result₂₅) ∧ (result₂₅ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₂₄_body : next₂₄_fn.BodyOk .none [next₂₄_fn, sumOfShifted₂₀_fn, lowest₁₅_fn, clampX₈_fn] := by
  intro va μ ⟨p₂₂_0, p₂₂_1, hva, hpre⟩
  subst hva
  simp [next₂₄_fn, sumOfShifted₂₀_fn, lowest₁₅_fn, clampX₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₂₄_correct : next₂₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₂₄_fn, sumOfShifted₂₀_fn, lowest₁₅_fn, clampX₈_fn]) (.cons (.cons (.cons (.cons .nil clampX₈_body) lowest₁₅_body) sumOfShifted₂₀_body) next₂₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let p = {(let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)); 4} in (let _ = (clampX p) in (let _ = ((lowest p) 2) in (let _ = (next p) in (sumOfShifted ())))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₂₄_fn, sumOfShifted₂₀_fn, lowest₁₅_fn, clampX₈_fn] (.letin ⟨27, "p"⟩ (.record [(.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))), (.int 4)]) (.letin ⟨28, "_"⟩ (.app (.var ⟨8, "clampX"⟩) (.var ⟨27, "p"⟩)) (.letin ⟨29, "_"⟩ (.app (.app (.var ⟨15, "lowest"⟩) (.var ⟨27, "p"⟩)) (.int 2)) (.letin ⟨30, "_"⟩ (.app (.var ⟨24, "next"⟩) (.var ⟨27, "p"⟩)) (.app (.var ⟨20, "sumOfShifted"⟩) .unit))))) (fun _ _ => True) [(⟨24, "next"⟩, next₂₄_fn.clos), (⟨20, "sumOfShifted"⟩, sumOfShifted₂₀_fn.clos), (⟨15, "lowest"⟩, lowest₁₅_fn.clos), (⟨8, "clampX"⟩, clampX₈_fn.clos)] μ := by
  simp [next₂₄_fn, sumOfShifted₂₀_fn, lowest₁₅_fn, clampX₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let p = {(let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)); 4} in (let _ = (clampX p) in (let _ = ((lowest p) 2) in (let _ = (next p) in (sumOfShifted ())))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨27, "p"⟩ (.record [(.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))), (.int 4)]) (.letin ⟨28, "_"⟩ (.app (.var ⟨8, "clampX"⟩) (.var ⟨27, "p"⟩)) (.letin ⟨29, "_"⟩ (.app (.app (.var ⟨15, "lowest"⟩) (.var ⟨27, "p"⟩)) (.int 2)) (.letin ⟨30, "_"⟩ (.app (.var ⟨24, "next"⟩) (.var ⟨27, "p"⟩)) (.app (.var ⟨20, "sumOfShifted"⟩) .unit))))) (fun _ _ => True) [(⟨24, "next"⟩, next₂₄_fn.clos), (⟨20, "sumOfShifted"⟩, sumOfShifted₂₀_fn.clos), (⟨15, "lowest"⟩, lowest₁₅_fn.clos), (⟨8, "clampX"⟩, clampX₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₂₄_fn, sumOfShifted₂₀_fn, lowest₁₅_fn, clampX₈_fn]) (.cons (.cons (.cons (.cons .nil clampX₈_body) lowest₁₅_body) sumOfShifted₂₀_body) next₂₄_body) (top1_wp μ)
