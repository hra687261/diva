import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let nextX p = ...`, with its contract. -/
def nextX₂_fn : RecFun where
  name := ⟨2, "nextX"⟩
  recursive := false
  x := ⟨0, "p"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨0, "p"⟩) 0) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₀_0 : Int) (p₀_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ ((0 ≤ p₀_0) ∧ (p₀_0 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₀_0 : Int) (p₀_1 : Int) (result₃ : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ res = .int result₃ ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ (isSInt32 result₃) ∧ (result₃ = (p₀_0 + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `nextX`. If the proof fails, write one by hand. -/
theorem nextX₂_body : nextX₂_fn.BodyOk .none [nextX₂_fn] := by
  intro va μ ⟨p₀_0, p₀_1, hva, hpre⟩
  subst hva
  simp [nextX₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `nextX` meets its contract: every call of `nextX` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem nextX₂_correct : nextX₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [nextX₂_fn]) (.cons .nil nextX₂_body) (by simp)

/-- `let withY p d = ...`, with its contract. -/
def withY₇_fn : RecFun where
  name := ⟨7, "withY"⟩
  recursive := false
  x := ⟨4, "p"⟩
  rest := [⟨5, "d"⟩]
  body := (.letin ⟨6, "p"⟩ (.setField (.var ⟨4, "p"⟩) 1 (.var ⟨5, "d"⟩)) (.var ⟨6, "p"⟩))
  ρ := [(⟨2, "nextX"⟩, nextX₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (p₄_0 : Int) (p₄_1 : Int) (d₅ : Int), arg0 = .record [.int p₄_0, .int p₄_1] ∧ arg1 = .int d₅ ∧ isSInt32 p₄_0 ∧ isSInt32 p₄_1 ∧ (isSInt32 d₅) ∧ ((0 ≤ d₅) ∧ (d₅ ≤ 10))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (p₄_0 : Int) (p₄_1 : Int) (d₅ : Int) (result₈_0 : Int) (result₈_1 : Int), arg0 = .record [.int p₄_0, .int p₄_1] ∧ arg1 = .int d₅ ∧ res = .record [.int result₈_0, .int result₈_1] ∧ isSInt32 p₄_0 ∧ isSInt32 p₄_1 ∧ isSInt32 result₈_0 ∧ isSInt32 result₈_1 ∧ ((result₈_0 = p₄_0) ∧ (result₈_1 = d₅))
      | _, _, _, _ => False }

/-- The proof obligation of `withY`. If the proof fails, write one by hand. -/
theorem withY₇_body : withY₇_fn.BodyOk .none [withY₇_fn, nextX₂_fn] := by
  intro va0 va1 μ ⟨p₄_0, p₄_1, d₅, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [withY₇_fn, nextX₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `withY` meets its contract: every call of `withY` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem withY₇_correct : withY₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [withY₇_fn, nextX₂_fn]) (.cons (.cons .nil nextX₂_body) withY₇_body) (by simp)

/-- `let width s = ...`, with its contract. -/
def width₁₁_fn : RecFun where
  name := ⟨11, "width"⟩
  recursive := false
  x := ⟨9, "s"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .sub (.field (.field (.var ⟨9, "s"⟩) 1) 0) (.field (.field (.var ⟨9, "s"⟩) 0) 0)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨7, "withY"⟩, withY₇_fn.clos), (⟨2, "nextX"⟩, nextX₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (s₉_0_0 : Int) (s₉_0_1 : Int) (s₉_1_0 : Int) (s₉_1_1 : Int), arg0 = .record [.record [.int s₉_0_0, .int s₉_0_1], .record [.int s₉_1_0, .int s₉_1_1]] ∧ isSInt32 s₉_0_0 ∧ isSInt32 s₉_0_1 ∧ isSInt32 s₉_1_0 ∧ isSInt32 s₉_1_1 ∧ ((s₉_0_0 ≤ s₉_1_0) ∧ ((0 ≤ s₉_0_0) ∧ (s₉_1_0 ≤ 1000)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₉_0_0 : Int) (s₉_0_1 : Int) (s₉_1_0 : Int) (s₉_1_1 : Int) (result₁₂ : Int), arg0 = .record [.record [.int s₉_0_0, .int s₉_0_1], .record [.int s₉_1_0, .int s₉_1_1]] ∧ res = .int result₁₂ ∧ isSInt32 s₉_0_0 ∧ isSInt32 s₉_0_1 ∧ isSInt32 s₉_1_0 ∧ isSInt32 s₉_1_1 ∧ (isSInt32 result₁₂) ∧ ((0 ≤ result₁₂) ∧ (result₁₂ ≤ 1000))
      | _, _, _, _ => False }

/-- The proof obligation of `width`. If the proof fails, write one by hand. -/
theorem width₁₁_body : width₁₁_fn.BodyOk .none [width₁₁_fn, withY₇_fn, nextX₂_fn] := by
  intro va μ ⟨s₉_0_0, s₉_0_1, s₉_1_0, s₉_1_1, hva, hpre⟩
  subst hva
  simp [width₁₁_fn, withY₇_fn, nextX₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `width` meets its contract: every call of `width` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem width₁₁_correct : width₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [width₁₁_fn, withY₇_fn, nextX₂_fn]) (.cons (.cons (.cons .nil nextX₂_body) withY₇_body) width₁₁_body) (by simp)

/-- `let getY p = ...`, with its contract. -/
def getY₁₄_fn : RecFun where
  name := ⟨14, "getY"⟩
  recursive := false
  x := ⟨13, "p"⟩
  body := (.field (.var ⟨13, "p"⟩) 1)
  ρ := [(⟨11, "width"⟩, width₁₁_fn.clos), (⟨7, "withY"⟩, withY₇_fn.clos), (⟨2, "nextX"⟩, nextX₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₁₃_0 : Int) (p₁₃_1 : Int), arg0 = .record [.int p₁₃_0, .int p₁₃_1] ∧ isSInt32 p₁₃_0 ∧ isSInt32 p₁₃_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₁₃_0 : Int) (p₁₃_1 : Int) (result₁₅ : Int), arg0 = .record [.int p₁₃_0, .int p₁₃_1] ∧ res = .int result₁₅ ∧ isSInt32 p₁₃_0 ∧ isSInt32 p₁₃_1 ∧ (isSInt32 result₁₅) ∧ (result₁₅ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `getY`. If the proof fails, write one by hand. -/
theorem getY₁₄_body : getY₁₄_fn.BodyOk .none [getY₁₄_fn, width₁₁_fn, withY₇_fn, nextX₂_fn] := by
  intro va μ ⟨p₁₃_0, p₁₃_1, hva, hpre⟩
  subst hva
  simp [getY₁₄_fn, width₁₁_fn, withY₇_fn, nextX₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `getY` meets its contract: every call of `getY` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem getY₁₄_correct : getY₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [getY₁₄_fn, width₁₁_fn, withY₇_fn, nextX₂_fn]) (.cons (.cons (.cons (.cons .nil nextX₂_body) withY₇_body) width₁₁_body) getY₁₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let p = {3; 4} in (let s = {p; {10; 0}} in (let q = ((withY p) 7) in (let _ = (getY q) in (let %r = ((let %r = ((nextX p) + (width s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [getY₁₄_fn, width₁₁_fn, withY₇_fn, nextX₂_fn] (.letin ⟨16, "p"⟩ (.record [(.int 3), (.int 4)]) (.letin ⟨17, "s"⟩ (.record [(.var ⟨16, "p"⟩), (.record [(.int 10), (.int 0)])]) (.letin ⟨18, "q"⟩ (.app (.app (.var ⟨7, "withY"⟩) (.var ⟨16, "p"⟩)) (.int 7)) (.letin ⟨19, "_"⟩ (.app (.var ⟨14, "getY"⟩) (.var ⟨18, "q"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨2, "nextX"⟩) (.var ⟨16, "p"⟩)) (.app (.var ⟨11, "width"⟩) (.var ⟨17, "s"⟩))) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨18, "q"⟩) 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))) (fun _ _ => True) [(⟨14, "getY"⟩, getY₁₄_fn.clos), (⟨11, "width"⟩, width₁₁_fn.clos), (⟨7, "withY"⟩, withY₇_fn.clos), (⟨2, "nextX"⟩, nextX₂_fn.clos)] μ := by
  simp [getY₁₄_fn, width₁₁_fn, withY₇_fn, nextX₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let p = {3; 4} in (let s = {p; {10; 0}} in (let q = ((withY p) 7) in (let _ = (getY q) in (let %r = ((let %r = ((nextX p) + (width s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨16, "p"⟩ (.record [(.int 3), (.int 4)]) (.letin ⟨17, "s"⟩ (.record [(.var ⟨16, "p"⟩), (.record [(.int 10), (.int 0)])]) (.letin ⟨18, "q"⟩ (.app (.app (.var ⟨7, "withY"⟩) (.var ⟨16, "p"⟩)) (.int 7)) (.letin ⟨19, "_"⟩ (.app (.var ⟨14, "getY"⟩) (.var ⟨18, "q"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨2, "nextX"⟩) (.var ⟨16, "p"⟩)) (.app (.var ⟨11, "width"⟩) (.var ⟨17, "s"⟩))) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨18, "q"⟩) 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))) (fun _ _ => True) [(⟨14, "getY"⟩, getY₁₄_fn.clos), (⟨11, "width"⟩, width₁₁_fn.clos), (⟨7, "withY"⟩, withY₇_fn.clos), (⟨2, "nextX"⟩, nextX₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [getY₁₄_fn, width₁₁_fn, withY₇_fn, nextX₂_fn]) (.cons (.cons (.cons (.cons .nil nextX₂_body) withY₇_body) width₁₁_body) getY₁₄_body) (top1_wp μ)
