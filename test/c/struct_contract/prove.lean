import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let nextX p = ...`, with its contract. -/
def nextX₁₀_fn : RecFun where
  name := ⟨10, "nextX"⟩
  recursive := false
  x := ⟨8, "p"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨8, "p"⟩) 0) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₈_0 : Int) (p₈_1 : Int), arg0 = .record [.int p₈_0, .int p₈_1] ∧ isSInt32 p₈_0 ∧ isSInt32 p₈_1 ∧ ((0 ≤ p₈_0) ∧ (p₈_0 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₈_0 : Int) (p₈_1 : Int) (result₁₁ : Int), arg0 = .record [.int p₈_0, .int p₈_1] ∧ res = .int result₁₁ ∧ isSInt32 p₈_0 ∧ isSInt32 p₈_1 ∧ (isSInt32 result₁₁) ∧ (result₁₁ = (p₈_0 + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `nextX`. If the proof fails, write one by hand. -/
theorem nextX₁₀_body : nextX₁₀_fn.BodyOk .none [nextX₁₀_fn] := by
  intro va μ ⟨p₈_0, p₈_1, hva, hpre⟩
  subst hva
  simp [nextX₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `nextX` meets its contract: every call of `nextX` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem nextX₁₀_correct : nextX₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [nextX₁₀_fn]) (.cons .nil nextX₁₀_body) (by simp)

/-- `let withY p d = ...`, with its contract. -/
def withY₁₅_fn : RecFun where
  name := ⟨15, "withY"⟩
  recursive := false
  x := ⟨12, "p"⟩
  rest := [⟨13, "d"⟩]
  body := (.letin ⟨14, "p"⟩ (.setField (.var ⟨12, "p"⟩) 1 (.var ⟨13, "d"⟩)) (.var ⟨14, "p"⟩))
  ρ := [(⟨10, "nextX"⟩, nextX₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (p₁₂_0 : Int) (p₁₂_1 : Int) (d₁₃ : Int), arg0 = .record [.int p₁₂_0, .int p₁₂_1] ∧ arg1 = .int d₁₃ ∧ isSInt32 p₁₂_0 ∧ isSInt32 p₁₂_1 ∧ (isSInt32 d₁₃) ∧ ((0 ≤ d₁₃) ∧ (d₁₃ ≤ 10))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (p₁₂_0 : Int) (p₁₂_1 : Int) (d₁₃ : Int) (result₁₆_0 : Int) (result₁₆_1 : Int), arg0 = .record [.int p₁₂_0, .int p₁₂_1] ∧ arg1 = .int d₁₃ ∧ res = .record [.int result₁₆_0, .int result₁₆_1] ∧ isSInt32 p₁₂_0 ∧ isSInt32 p₁₂_1 ∧ isSInt32 result₁₆_0 ∧ isSInt32 result₁₆_1 ∧ ((result₁₆_0 = p₁₂_0) ∧ (result₁₆_1 = d₁₃))
      | _, _, _, _ => False }

/-- The proof obligation of `withY`. If the proof fails, write one by hand. -/
theorem withY₁₅_body : withY₁₅_fn.BodyOk .none [withY₁₅_fn, nextX₁₀_fn] := by
  intro va0 va1 μ ⟨p₁₂_0, p₁₂_1, d₁₃, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [withY₁₅_fn, nextX₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `withY` meets its contract: every call of `withY` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem withY₁₅_correct : withY₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [withY₁₅_fn, nextX₁₀_fn]) (.cons (.cons .nil nextX₁₀_body) withY₁₅_body) (by simp)

/-- `let width s = ...`, with its contract. -/
def width₁₉_fn : RecFun where
  name := ⟨19, "width"⟩
  recursive := false
  x := ⟨17, "s"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .sub (.field (.field (.var ⟨17, "s"⟩) 1) 0) (.field (.field (.var ⟨17, "s"⟩) 0) 0)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨15, "withY"⟩, withY₁₅_fn.clos), (⟨10, "nextX"⟩, nextX₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (s₁₇_0_0 : Int) (s₁₇_0_1 : Int) (s₁₇_1_0 : Int) (s₁₇_1_1 : Int), arg0 = .record [.record [.int s₁₇_0_0, .int s₁₇_0_1], .record [.int s₁₇_1_0, .int s₁₇_1_1]] ∧ isSInt32 s₁₇_0_0 ∧ isSInt32 s₁₇_0_1 ∧ isSInt32 s₁₇_1_0 ∧ isSInt32 s₁₇_1_1 ∧ ((s₁₇_0_0 ≤ s₁₇_1_0) ∧ ((0 ≤ s₁₇_0_0) ∧ (s₁₇_1_0 ≤ 1000)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₁₇_0_0 : Int) (s₁₇_0_1 : Int) (s₁₇_1_0 : Int) (s₁₇_1_1 : Int) (result₂₀ : Int), arg0 = .record [.record [.int s₁₇_0_0, .int s₁₇_0_1], .record [.int s₁₇_1_0, .int s₁₇_1_1]] ∧ res = .int result₂₀ ∧ isSInt32 s₁₇_0_0 ∧ isSInt32 s₁₇_0_1 ∧ isSInt32 s₁₇_1_0 ∧ isSInt32 s₁₇_1_1 ∧ (isSInt32 result₂₀) ∧ ((0 ≤ result₂₀) ∧ (result₂₀ ≤ 1000))
      | _, _, _, _ => False }

/-- The proof obligation of `width`. If the proof fails, write one by hand. -/
theorem width₁₉_body : width₁₉_fn.BodyOk .none [width₁₉_fn, withY₁₅_fn, nextX₁₀_fn] := by
  intro va μ ⟨s₁₇_0_0, s₁₇_0_1, s₁₇_1_0, s₁₇_1_1, hva, hpre⟩
  subst hva
  simp [width₁₉_fn, withY₁₅_fn, nextX₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `width` meets its contract: every call of `width` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem width₁₉_correct : width₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [width₁₉_fn, withY₁₅_fn, nextX₁₀_fn]) (.cons (.cons (.cons .nil nextX₁₀_body) withY₁₅_body) width₁₉_body) (by simp)

/-- `let getY p = ...`, with its contract. -/
def getY₂₂_fn : RecFun where
  name := ⟨22, "getY"⟩
  recursive := false
  x := ⟨21, "p"⟩
  body := (.field (.var ⟨21, "p"⟩) 1)
  ρ := [(⟨19, "width"⟩, width₁₉_fn.clos), (⟨15, "withY"⟩, withY₁₅_fn.clos), (⟨10, "nextX"⟩, nextX₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₂₁_0 : Int) (p₂₁_1 : Int), arg0 = .record [.int p₂₁_0, .int p₂₁_1] ∧ isSInt32 p₂₁_0 ∧ isSInt32 p₂₁_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₂₁_0 : Int) (p₂₁_1 : Int) (result₂₃ : Int), arg0 = .record [.int p₂₁_0, .int p₂₁_1] ∧ res = .int result₂₃ ∧ isSInt32 p₂₁_0 ∧ isSInt32 p₂₁_1 ∧ (isSInt32 result₂₃) ∧ (result₂₃ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `getY`. If the proof fails, write one by hand. -/
theorem getY₂₂_body : getY₂₂_fn.BodyOk .none [getY₂₂_fn, width₁₉_fn, withY₁₅_fn, nextX₁₀_fn] := by
  intro va μ ⟨p₂₁_0, p₂₁_1, hva, hpre⟩
  subst hva
  simp [getY₂₂_fn, width₁₉_fn, withY₁₅_fn, nextX₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `getY` meets its contract: every call of `getY` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem getY₂₂_correct : getY₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [getY₂₂_fn, width₁₉_fn, withY₁₅_fn, nextX₁₀_fn]) (.cons (.cons (.cons (.cons .nil nextX₁₀_body) withY₁₅_body) width₁₉_body) getY₂₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let p = {3; 4} in (let s = {p; {10; 0}} in (let q = ((withY p) 7) in (let _ = (getY q) in (let %r = ((let %r = ((nextX p) + (width s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [getY₂₂_fn, width₁₉_fn, withY₁₅_fn, nextX₁₀_fn] (.letin ⟨24, "p"⟩ (.record [(.int 3), (.int 4)]) (.letin ⟨25, "s"⟩ (.record [(.var ⟨24, "p"⟩), (.record [(.int 10), (.int 0)])]) (.letin ⟨26, "q"⟩ (.app (.app (.var ⟨15, "withY"⟩) (.var ⟨24, "p"⟩)) (.int 7)) (.letin ⟨27, "_"⟩ (.app (.var ⟨22, "getY"⟩) (.var ⟨26, "q"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨10, "nextX"⟩) (.var ⟨24, "p"⟩)) (.app (.var ⟨19, "width"⟩) (.var ⟨25, "s"⟩))) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨26, "q"⟩) 1)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))) (fun _ _ => True) [(⟨22, "getY"⟩, getY₂₂_fn.clos), (⟨19, "width"⟩, width₁₉_fn.clos), (⟨15, "withY"⟩, withY₁₅_fn.clos), (⟨10, "nextX"⟩, nextX₁₀_fn.clos)] μ := by
  simp [getY₂₂_fn, width₁₉_fn, withY₁₅_fn, nextX₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let p = {3; 4} in (let s = {p; {10; 0}} in (let q = ((withY p) 7) in (let _ = (getY q) in (let %r = ((let %r = ((nextX p) + (width s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨24, "p"⟩ (.record [(.int 3), (.int 4)]) (.letin ⟨25, "s"⟩ (.record [(.var ⟨24, "p"⟩), (.record [(.int 10), (.int 0)])]) (.letin ⟨26, "q"⟩ (.app (.app (.var ⟨15, "withY"⟩) (.var ⟨24, "p"⟩)) (.int 7)) (.letin ⟨27, "_"⟩ (.app (.var ⟨22, "getY"⟩) (.var ⟨26, "q"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨10, "nextX"⟩) (.var ⟨24, "p"⟩)) (.app (.var ⟨19, "width"⟩) (.var ⟨25, "s"⟩))) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨26, "q"⟩) 1)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))) (fun _ _ => True) [(⟨22, "getY"⟩, getY₂₂_fn.clos), (⟨19, "width"⟩, width₁₉_fn.clos), (⟨15, "withY"⟩, withY₁₅_fn.clos), (⟨10, "nextX"⟩, nextX₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [getY₂₂_fn, width₁₉_fn, withY₁₅_fn, nextX₁₀_fn]) (.cons (.cons (.cons (.cons .nil nextX₁₀_body) withY₁₅_body) width₁₉_body) getY₂₂_body) (top1_wp μ)
