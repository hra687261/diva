import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let nextX p = ...`, with its contract. -/
def nextX₈_fn : RecFun where
  name := ⟨8, "nextX"⟩
  recursive := false
  x := ⟨6, "p"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨6, "p"⟩) 0) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₆_0 : Int) (p₆_1 : Int), arg0 = .record [.int p₆_0, .int p₆_1] ∧ isSInt32 p₆_0 ∧ isSInt32 p₆_1 ∧ ((0 ≤ p₆_0) ∧ (p₆_0 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₆_0 : Int) (p₆_1 : Int) (result₉ : Int), arg0 = .record [.int p₆_0, .int p₆_1] ∧ res = .int result₉ ∧ isSInt32 p₆_0 ∧ isSInt32 p₆_1 ∧ (isSInt32 result₉) ∧ (result₉ = (p₆_0 + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `nextX`. If the proof fails, write one by hand. -/
theorem nextX₈_body : nextX₈_fn.BodyOk .none [nextX₈_fn] := by
  intro va μ ⟨p₆_0, p₆_1, hva, hpre⟩
  subst hva
  simp [nextX₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `nextX` meets its contract: every call of `nextX` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem nextX₈_correct : nextX₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [nextX₈_fn]) (.cons .nil nextX₈_body) (by simp)

/-- `let withY p d = ...`, with its contract. -/
def withY₁₃_fn : RecFun where
  name := ⟨13, "withY"⟩
  recursive := false
  x := ⟨10, "p"⟩
  rest := [⟨11, "d"⟩]
  body := (.letin ⟨12, "p"⟩ (.setField (.var ⟨10, "p"⟩) 1 (.var ⟨11, "d"⟩)) (.var ⟨12, "p"⟩))
  ρ := [(⟨8, "nextX"⟩, nextX₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (p₁₀_0 : Int) (p₁₀_1 : Int) (d₁₁ : Int), arg0 = .record [.int p₁₀_0, .int p₁₀_1] ∧ arg1 = .int d₁₁ ∧ isSInt32 p₁₀_0 ∧ isSInt32 p₁₀_1 ∧ (isSInt32 d₁₁) ∧ ((0 ≤ d₁₁) ∧ (d₁₁ ≤ 10))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (p₁₀_0 : Int) (p₁₀_1 : Int) (d₁₁ : Int) (result₁₄_0 : Int) (result₁₄_1 : Int), arg0 = .record [.int p₁₀_0, .int p₁₀_1] ∧ arg1 = .int d₁₁ ∧ res = .record [.int result₁₄_0, .int result₁₄_1] ∧ isSInt32 p₁₀_0 ∧ isSInt32 p₁₀_1 ∧ isSInt32 result₁₄_0 ∧ isSInt32 result₁₄_1 ∧ ((result₁₄_0 = p₁₀_0) ∧ (result₁₄_1 = d₁₁))
      | _, _, _, _ => False }

/-- The proof obligation of `withY`. If the proof fails, write one by hand. -/
theorem withY₁₃_body : withY₁₃_fn.BodyOk .none [withY₁₃_fn, nextX₈_fn] := by
  intro va0 va1 μ ⟨p₁₀_0, p₁₀_1, d₁₁, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [withY₁₃_fn, nextX₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `withY` meets its contract: every call of `withY` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem withY₁₃_correct : withY₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [withY₁₃_fn, nextX₈_fn]) (.cons (.cons .nil nextX₈_body) withY₁₃_body) (by simp)

/-- `let width s = ...`, with its contract. -/
def width₁₇_fn : RecFun where
  name := ⟨17, "width"⟩
  recursive := false
  x := ⟨15, "s"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .sub (.field (.field (.var ⟨15, "s"⟩) 1) 0) (.field (.field (.var ⟨15, "s"⟩) 0) 0)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨13, "withY"⟩, withY₁₃_fn.clos), (⟨8, "nextX"⟩, nextX₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (s₁₅_0_0 : Int) (s₁₅_0_1 : Int) (s₁₅_1_0 : Int) (s₁₅_1_1 : Int), arg0 = .record [.record [.int s₁₅_0_0, .int s₁₅_0_1], .record [.int s₁₅_1_0, .int s₁₅_1_1]] ∧ isSInt32 s₁₅_0_0 ∧ isSInt32 s₁₅_0_1 ∧ isSInt32 s₁₅_1_0 ∧ isSInt32 s₁₅_1_1 ∧ ((s₁₅_0_0 ≤ s₁₅_1_0) ∧ ((0 ≤ s₁₅_0_0) ∧ (s₁₅_1_0 ≤ 1000)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₁₅_0_0 : Int) (s₁₅_0_1 : Int) (s₁₅_1_0 : Int) (s₁₅_1_1 : Int) (result₁₈ : Int), arg0 = .record [.record [.int s₁₅_0_0, .int s₁₅_0_1], .record [.int s₁₅_1_0, .int s₁₅_1_1]] ∧ res = .int result₁₈ ∧ isSInt32 s₁₅_0_0 ∧ isSInt32 s₁₅_0_1 ∧ isSInt32 s₁₅_1_0 ∧ isSInt32 s₁₅_1_1 ∧ (isSInt32 result₁₈) ∧ ((0 ≤ result₁₈) ∧ (result₁₈ ≤ 1000))
      | _, _, _, _ => False }

/-- The proof obligation of `width`. If the proof fails, write one by hand. -/
theorem width₁₇_body : width₁₇_fn.BodyOk .none [width₁₇_fn, withY₁₃_fn, nextX₈_fn] := by
  intro va μ ⟨s₁₅_0_0, s₁₅_0_1, s₁₅_1_0, s₁₅_1_1, hva, hpre⟩
  subst hva
  simp [width₁₇_fn, withY₁₃_fn, nextX₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `width` meets its contract: every call of `width` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem width₁₇_correct : width₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [width₁₇_fn, withY₁₃_fn, nextX₈_fn]) (.cons (.cons (.cons .nil nextX₈_body) withY₁₃_body) width₁₇_body) (by simp)

/-- `let getY p = ...`, with its contract. -/
def getY₂₀_fn : RecFun where
  name := ⟨20, "getY"⟩
  recursive := false
  x := ⟨19, "p"⟩
  body := (.field (.var ⟨19, "p"⟩) 1)
  ρ := [(⟨17, "width"⟩, width₁₇_fn.clos), (⟨13, "withY"⟩, withY₁₃_fn.clos), (⟨8, "nextX"⟩, nextX₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₁₉_0 : Int) (p₁₉_1 : Int), arg0 = .record [.int p₁₉_0, .int p₁₉_1] ∧ isSInt32 p₁₉_0 ∧ isSInt32 p₁₉_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₁₉_0 : Int) (p₁₉_1 : Int) (result₂₁ : Int), arg0 = .record [.int p₁₉_0, .int p₁₉_1] ∧ res = .int result₂₁ ∧ isSInt32 p₁₉_0 ∧ isSInt32 p₁₉_1 ∧ (isSInt32 result₂₁) ∧ (result₂₁ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `getY`. If the proof fails, write one by hand. -/
theorem getY₂₀_body : getY₂₀_fn.BodyOk .none [getY₂₀_fn, width₁₇_fn, withY₁₃_fn, nextX₈_fn] := by
  intro va μ ⟨p₁₉_0, p₁₉_1, hva, hpre⟩
  subst hva
  simp [getY₂₀_fn, width₁₇_fn, withY₁₃_fn, nextX₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `getY` meets its contract: every call of `getY` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem getY₂₀_correct : getY₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [getY₂₀_fn, width₁₇_fn, withY₁₃_fn, nextX₈_fn]) (.cons (.cons (.cons (.cons .nil nextX₈_body) withY₁₃_body) width₁₇_body) getY₂₀_body) (by simp)

/-- The proof obligation of the top-level expression `(let p = {3; 4} in (let s = {p; {10; 0}} in (let q = ((withY p) 7) in (let _ = (getY q) in (let %r = ((let %r = ((nextX p) + (width s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [getY₂₀_fn, width₁₇_fn, withY₁₃_fn, nextX₈_fn] (.letin ⟨22, "p"⟩ (.record (.cons (.int 3) (.cons (.int 4) .nil))) (.letin ⟨23, "s"⟩ (.record (.cons (.var ⟨22, "p"⟩) (.cons (.record (.cons (.int 10) (.cons (.int 0) .nil))) .nil))) (.letin ⟨24, "q"⟩ (.app (.app (.var ⟨13, "withY"⟩) (.var ⟨22, "p"⟩)) (.int 7)) (.letin ⟨25, "_"⟩ (.app (.var ⟨20, "getY"⟩) (.var ⟨24, "q"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨8, "nextX"⟩) (.var ⟨22, "p"⟩)) (.app (.var ⟨17, "width"⟩) (.var ⟨23, "s"⟩))) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨24, "q"⟩) 1)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))) (fun _ _ => True) [(⟨20, "getY"⟩, getY₂₀_fn.clos), (⟨17, "width"⟩, width₁₇_fn.clos), (⟨13, "withY"⟩, withY₁₃_fn.clos), (⟨8, "nextX"⟩, nextX₈_fn.clos)] μ := by
  simp [getY₂₀_fn, width₁₇_fn, withY₁₃_fn, nextX₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let p = {3; 4} in (let s = {p; {10; 0}} in (let q = ((withY p) 7) in (let _ = (getY q) in (let %r = ((let %r = ((nextX p) + (width s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨22, "p"⟩ (.record (.cons (.int 3) (.cons (.int 4) .nil))) (.letin ⟨23, "s"⟩ (.record (.cons (.var ⟨22, "p"⟩) (.cons (.record (.cons (.int 10) (.cons (.int 0) .nil))) .nil))) (.letin ⟨24, "q"⟩ (.app (.app (.var ⟨13, "withY"⟩) (.var ⟨22, "p"⟩)) (.int 7)) (.letin ⟨25, "_"⟩ (.app (.var ⟨20, "getY"⟩) (.var ⟨24, "q"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨8, "nextX"⟩) (.var ⟨22, "p"⟩)) (.app (.var ⟨17, "width"⟩) (.var ⟨23, "s"⟩))) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨24, "q"⟩) 1)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))) (fun _ _ => True) [(⟨20, "getY"⟩, getY₂₀_fn.clos), (⟨17, "width"⟩, width₁₇_fn.clos), (⟨13, "withY"⟩, withY₁₃_fn.clos), (⟨8, "nextX"⟩, nextX₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [getY₂₀_fn, width₁₇_fn, withY₁₃_fn, nextX₈_fn]) (.cons (.cons (.cons (.cons .nil nextX₈_body) withY₁₃_body) width₁₇_body) getY₂₀_body) (top1_wp μ)
