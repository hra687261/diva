import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clampX p = ...`, with its contract. -/
def clampX₉_fn : RecFun where
  name := ⟨9, "clampX"⟩
  recursive := false
  x := ⟨8, "p"⟩
  body := (.ite (.binop .lt (.field (.var ⟨8, "p"⟩) 0) (.int 0)) (.int 0) (.field (.var ⟨8, "p"⟩) 0))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₈_0 : Int) (p₈_1 : Int), arg0 = .record [.int p₈_0, .int p₈_1] ∧ isSInt32 p₈_0 ∧ isSInt32 p₈_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₈_0 : Int) (p₈_1 : Int) (result₁₀ : Int), arg0 = .record [.int p₈_0, .int p₈_1] ∧ res = .int result₁₀ ∧ isSInt32 p₈_0 ∧ isSInt32 p₈_1 ∧ (isSInt32 result₁₀) ∧ (result₁₀ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `clampX`. If the proof fails, write one by hand. -/
theorem clampX₉_body : clampX₉_fn.BodyOk .none [clampX₉_fn] := by
  intro va μ ⟨p₈_0, p₈_1, hva, hpre⟩
  subst hva
  simp [clampX₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clampX` meets its contract: every call of `clampX` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clampX₉_correct : clampX₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clampX₉_fn]) (.cons .nil clampX₉_body) (by simp)

/-- `let lowest p d = ...`, with its contract. -/
def lowest₁₆_fn : RecFun where
  name := ⟨16, "lowest"⟩
  recursive := false
  x := ⟨11, "p"⟩
  rest := [⟨12, "d"⟩]
  body := (.letin ⟨13, "q"⟩ (.var ⟨11, "p"⟩) (.letin ⟨14, "q"⟩ (.setField (.var ⟨13, "q"⟩) 1 (.var ⟨12, "d"⟩)) (.ite (.binop .lt (.field (.var ⟨14, "q"⟩) 0) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.var ⟨12, "d"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨14, "q"⟩) 1))))
  ρ := [(⟨9, "clampX"⟩, clampX₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (p₁₁_0 : Int) (p₁₁_1 : Int) (d₁₂ : Int), arg0 = .record [.int p₁₁_0, .int p₁₁_1] ∧ arg1 = .int d₁₂ ∧ isSInt32 p₁₁_0 ∧ isSInt32 p₁₁_1 ∧ (isSInt32 d₁₂) ∧ ((d₁₂ ≥ 0) ∧ (d₁₂ ≤ 10))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (p₁₁_0 : Int) (p₁₁_1 : Int) (d₁₂ : Int) (result₁₇ : Int), arg0 = .record [.int p₁₁_0, .int p₁₁_1] ∧ arg1 = .int d₁₂ ∧ res = .int result₁₇ ∧ isSInt32 p₁₁_0 ∧ isSInt32 p₁₁_1 ∧ (isSInt32 result₁₇) ∧ (result₁₇ ≥ (0 - 10))
      | _, _, _, _ => False }

/-- The proof obligation of `lowest`. If the proof fails, write one by hand. -/
theorem lowest₁₆_body : lowest₁₆_fn.BodyOk .none [lowest₁₆_fn, clampX₉_fn] := by
  intro va0 va1 μ ⟨p₁₁_0, p₁₁_1, d₁₂, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [lowest₁₆_fn, clampX₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `lowest` meets its contract: every call of `lowest` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem lowest₁₆_correct : lowest₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [lowest₁₆_fn, clampX₉_fn]) (.cons (.cons .nil clampX₉_body) lowest₁₆_body) (by simp)

/-- `let sumOfShifted _ = ...`, with its contract. -/
def sumOfShifted₂₁_fn : RecFun where
  name := ⟨21, "sumOfShifted"⟩
  recursive := false
  x := ⟨18, "_"⟩
  body := (.letin ⟨19, "p"⟩ (.record [(.int 1), (.int 2)]) (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨19, "p"⟩) 0) (.field (.var ⟨19, "p"⟩) 1)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨16, "lowest"⟩, lowest₁₆_fn.clos), (⟨9, "clampX"⟩, clampX₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => arg0 = .unit ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (result₂₂ : Int), arg0 = .unit ∧ res = .int result₂₂ ∧ (isSInt32 result₂₂) ∧ (result₂₂ = 3)
      | _, _, _, _ => False }

/-- The proof obligation of `sumOfShifted`. If the proof fails, write one by hand. -/
theorem sumOfShifted₂₁_body : sumOfShifted₂₁_fn.BodyOk .none [sumOfShifted₂₁_fn, lowest₁₆_fn, clampX₉_fn] := by
  intro va μ ⟨hva, hpre⟩
  subst hva
  simp [sumOfShifted₂₁_fn, lowest₁₆_fn, clampX₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sumOfShifted` meets its contract: every call of `sumOfShifted` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sumOfShifted₂₁_correct : sumOfShifted₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sumOfShifted₂₁_fn, lowest₁₆_fn, clampX₉_fn]) (.cons (.cons (.cons .nil clampX₉_body) lowest₁₆_body) sumOfShifted₂₁_body) (by simp)

/-- `let next p = ...`, with its contract. -/
def next₂₅_fn : RecFun where
  name := ⟨25, "next"⟩
  recursive := false
  x := ⟨23, "p"⟩
  body := (.ite (.binop .lt (.field (.var ⟨23, "p"⟩) 0) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨23, "p"⟩) 0) (.int 1)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨21, "sumOfShifted"⟩, sumOfShifted₂₁_fn.clos), (⟨16, "lowest"⟩, lowest₁₆_fn.clos), (⟨9, "clampX"⟩, clampX₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₂₃_0 : Int) (p₂₃_1 : Int), arg0 = .record [.int p₂₃_0, .int p₂₃_1] ∧ isSInt32 p₂₃_0 ∧ isSInt32 p₂₃_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₂₃_0 : Int) (p₂₃_1 : Int) (result₂₆ : Int), arg0 = .record [.int p₂₃_0, .int p₂₃_1] ∧ res = .int result₂₆ ∧ isSInt32 p₂₃_0 ∧ isSInt32 p₂₃_1 ∧ (isSInt32 result₂₆) ∧ (result₂₆ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₂₅_body : next₂₅_fn.BodyOk .none [next₂₅_fn, sumOfShifted₂₁_fn, lowest₁₆_fn, clampX₉_fn] := by
  intro va μ ⟨p₂₃_0, p₂₃_1, hva, hpre⟩
  subst hva
  simp [next₂₅_fn, sumOfShifted₂₁_fn, lowest₁₆_fn, clampX₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₂₅_correct : next₂₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₂₅_fn, sumOfShifted₂₁_fn, lowest₁₆_fn, clampX₉_fn]) (.cons (.cons (.cons (.cons .nil clampX₉_body) lowest₁₆_body) sumOfShifted₂₁_body) next₂₅_body) (by simp)

/-- The proof obligation of the top-level expression `(let p = {(let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)); 4} in (let _ = (clampX p) in (let _ = ((lowest p) 2) in (let _ = (next p) in (sumOfShifted ())))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₂₅_fn, sumOfShifted₂₁_fn, lowest₁₆_fn, clampX₉_fn] (.letin ⟨28, "p"⟩ (.record [(.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))), (.int 4)]) (.letin ⟨29, "_"⟩ (.app (.var ⟨9, "clampX"⟩) (.var ⟨28, "p"⟩)) (.letin ⟨30, "_"⟩ (.app (.app (.var ⟨16, "lowest"⟩) (.var ⟨28, "p"⟩)) (.int 2)) (.letin ⟨31, "_"⟩ (.app (.var ⟨25, "next"⟩) (.var ⟨28, "p"⟩)) (.app (.var ⟨21, "sumOfShifted"⟩) .unit))))) (fun _ _ => True) [(⟨25, "next"⟩, next₂₅_fn.clos), (⟨21, "sumOfShifted"⟩, sumOfShifted₂₁_fn.clos), (⟨16, "lowest"⟩, lowest₁₆_fn.clos), (⟨9, "clampX"⟩, clampX₉_fn.clos)] μ := by
  simp [next₂₅_fn, sumOfShifted₂₁_fn, lowest₁₆_fn, clampX₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let p = {(let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)); 4} in (let _ = (clampX p) in (let _ = ((lowest p) 2) in (let _ = (next p) in (sumOfShifted ())))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨28, "p"⟩ (.record [(.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))), (.int 4)]) (.letin ⟨29, "_"⟩ (.app (.var ⟨9, "clampX"⟩) (.var ⟨28, "p"⟩)) (.letin ⟨30, "_"⟩ (.app (.app (.var ⟨16, "lowest"⟩) (.var ⟨28, "p"⟩)) (.int 2)) (.letin ⟨31, "_"⟩ (.app (.var ⟨25, "next"⟩) (.var ⟨28, "p"⟩)) (.app (.var ⟨21, "sumOfShifted"⟩) .unit))))) (fun _ _ => True) [(⟨25, "next"⟩, next₂₅_fn.clos), (⟨21, "sumOfShifted"⟩, sumOfShifted₂₁_fn.clos), (⟨16, "lowest"⟩, lowest₁₆_fn.clos), (⟨9, "clampX"⟩, clampX₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₂₅_fn, sumOfShifted₂₁_fn, lowest₁₆_fn, clampX₉_fn]) (.cons (.cons (.cons (.cons .nil clampX₉_body) lowest₁₆_body) sumOfShifted₂₁_body) next₂₅_body) (top1_wp μ)
