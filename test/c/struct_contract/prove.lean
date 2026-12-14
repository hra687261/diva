import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let nextX p = ...`, with its contract. -/
def nextX₉_fn : RecFun where
  name := ⟨9, "nextX"⟩
  recursive := false
  x := ⟨7, "p"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨7, "p"⟩) 0) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₇_0 : Int) (p₇_1 : Int), arg0 = .record [.int p₇_0, .int p₇_1] ∧ isSInt32 p₇_0 ∧ isSInt32 p₇_1 ∧ ((0 ≤ p₇_0) ∧ (p₇_0 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₇_0 : Int) (p₇_1 : Int) (result₁₀ : Int), arg0 = .record [.int p₇_0, .int p₇_1] ∧ res = .int result₁₀ ∧ isSInt32 p₇_0 ∧ isSInt32 p₇_1 ∧ (isSInt32 result₁₀) ∧ (result₁₀ = (p₇_0 + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `nextX`. If the proof fails, write one by hand. -/
theorem nextX₉_body : nextX₉_fn.BodyOk .none [nextX₉_fn] := by
  intro va μ ⟨p₇_0, p₇_1, hva, hpre⟩
  subst hva
  simp [nextX₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `nextX` meets its contract: every call of `nextX` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem nextX₉_correct : nextX₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [nextX₉_fn]) (.cons .nil nextX₉_body) (by simp)

/-- `let withY p d = ...`, with its contract. -/
def withY₁₄_fn : RecFun where
  name := ⟨14, "withY"⟩
  recursive := false
  x := ⟨11, "p"⟩
  rest := [⟨12, "d"⟩]
  body := (.letin ⟨13, "p"⟩ (.setField (.var ⟨11, "p"⟩) 1 (.var ⟨12, "d"⟩)) (.var ⟨13, "p"⟩))
  ρ := [(⟨9, "nextX"⟩, nextX₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (p₁₁_0 : Int) (p₁₁_1 : Int) (d₁₂ : Int), arg0 = .record [.int p₁₁_0, .int p₁₁_1] ∧ arg1 = .int d₁₂ ∧ isSInt32 p₁₁_0 ∧ isSInt32 p₁₁_1 ∧ (isSInt32 d₁₂) ∧ ((0 ≤ d₁₂) ∧ (d₁₂ ≤ 10))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (p₁₁_0 : Int) (p₁₁_1 : Int) (d₁₂ : Int) (result₁₅_0 : Int) (result₁₅_1 : Int), arg0 = .record [.int p₁₁_0, .int p₁₁_1] ∧ arg1 = .int d₁₂ ∧ res = .record [.int result₁₅_0, .int result₁₅_1] ∧ isSInt32 p₁₁_0 ∧ isSInt32 p₁₁_1 ∧ isSInt32 result₁₅_0 ∧ isSInt32 result₁₅_1 ∧ ((result₁₅_0 = p₁₁_0) ∧ (result₁₅_1 = d₁₂))
      | _, _, _, _ => False }

/-- The proof obligation of `withY`. If the proof fails, write one by hand. -/
theorem withY₁₄_body : withY₁₄_fn.BodyOk .none [withY₁₄_fn, nextX₉_fn] := by
  intro va0 va1 μ ⟨p₁₁_0, p₁₁_1, d₁₂, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [withY₁₄_fn, nextX₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `withY` meets its contract: every call of `withY` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem withY₁₄_correct : withY₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [withY₁₄_fn, nextX₉_fn]) (.cons (.cons .nil nextX₉_body) withY₁₄_body) (by simp)

/-- `let width s = ...`, with its contract. -/
def width₁₈_fn : RecFun where
  name := ⟨18, "width"⟩
  recursive := false
  x := ⟨16, "s"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .sub (.field (.field (.var ⟨16, "s"⟩) 1) 0) (.field (.field (.var ⟨16, "s"⟩) 0) 0)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨14, "withY"⟩, withY₁₄_fn.clos), (⟨9, "nextX"⟩, nextX₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (s₁₆_0_0 : Int) (s₁₆_0_1 : Int) (s₁₆_1_0 : Int) (s₁₆_1_1 : Int), arg0 = .record [.record [.int s₁₆_0_0, .int s₁₆_0_1], .record [.int s₁₆_1_0, .int s₁₆_1_1]] ∧ isSInt32 s₁₆_0_0 ∧ isSInt32 s₁₆_0_1 ∧ isSInt32 s₁₆_1_0 ∧ isSInt32 s₁₆_1_1 ∧ ((s₁₆_0_0 ≤ s₁₆_1_0) ∧ ((0 ≤ s₁₆_0_0) ∧ (s₁₆_1_0 ≤ 1000)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₁₆_0_0 : Int) (s₁₆_0_1 : Int) (s₁₆_1_0 : Int) (s₁₆_1_1 : Int) (result₁₉ : Int), arg0 = .record [.record [.int s₁₆_0_0, .int s₁₆_0_1], .record [.int s₁₆_1_0, .int s₁₆_1_1]] ∧ res = .int result₁₉ ∧ isSInt32 s₁₆_0_0 ∧ isSInt32 s₁₆_0_1 ∧ isSInt32 s₁₆_1_0 ∧ isSInt32 s₁₆_1_1 ∧ (isSInt32 result₁₉) ∧ ((0 ≤ result₁₉) ∧ (result₁₉ ≤ 1000))
      | _, _, _, _ => False }

/-- The proof obligation of `width`. If the proof fails, write one by hand. -/
theorem width₁₈_body : width₁₈_fn.BodyOk .none [width₁₈_fn, withY₁₄_fn, nextX₉_fn] := by
  intro va μ ⟨s₁₆_0_0, s₁₆_0_1, s₁₆_1_0, s₁₆_1_1, hva, hpre⟩
  subst hva
  simp [width₁₈_fn, withY₁₄_fn, nextX₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `width` meets its contract: every call of `width` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem width₁₈_correct : width₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [width₁₈_fn, withY₁₄_fn, nextX₉_fn]) (.cons (.cons (.cons .nil nextX₉_body) withY₁₄_body) width₁₈_body) (by simp)

/-- `let getY p = ...`, with its contract. -/
def getY₂₁_fn : RecFun where
  name := ⟨21, "getY"⟩
  recursive := false
  x := ⟨20, "p"⟩
  body := (.field (.var ⟨20, "p"⟩) 1)
  ρ := [(⟨18, "width"⟩, width₁₈_fn.clos), (⟨14, "withY"⟩, withY₁₄_fn.clos), (⟨9, "nextX"⟩, nextX₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₂₀_0 : Int) (p₂₀_1 : Int), arg0 = .record [.int p₂₀_0, .int p₂₀_1] ∧ isSInt32 p₂₀_0 ∧ isSInt32 p₂₀_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₂₀_0 : Int) (p₂₀_1 : Int) (result₂₂ : Int), arg0 = .record [.int p₂₀_0, .int p₂₀_1] ∧ res = .int result₂₂ ∧ isSInt32 p₂₀_0 ∧ isSInt32 p₂₀_1 ∧ (isSInt32 result₂₂) ∧ (result₂₂ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `getY`. If the proof fails, write one by hand. -/
theorem getY₂₁_body : getY₂₁_fn.BodyOk .none [getY₂₁_fn, width₁₈_fn, withY₁₄_fn, nextX₉_fn] := by
  intro va μ ⟨p₂₀_0, p₂₀_1, hva, hpre⟩
  subst hva
  simp [getY₂₁_fn, width₁₈_fn, withY₁₄_fn, nextX₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `getY` meets its contract: every call of `getY` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem getY₂₁_correct : getY₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [getY₂₁_fn, width₁₈_fn, withY₁₄_fn, nextX₉_fn]) (.cons (.cons (.cons (.cons .nil nextX₉_body) withY₁₄_body) width₁₈_body) getY₂₁_body) (by simp)

/-- The proof obligation of the top-level expression `(let p = {3; 4} in (let s = {p; {10; 0}} in (let q = ((withY p) 7) in (let _ = (getY q) in (let %r = ((let %r = ((nextX p) + (width s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [getY₂₁_fn, width₁₈_fn, withY₁₄_fn, nextX₉_fn] (.letin ⟨23, "p"⟩ (.record [(.int 3), (.int 4)]) (.letin ⟨24, "s"⟩ (.record [(.var ⟨23, "p"⟩), (.record [(.int 10), (.int 0)])]) (.letin ⟨25, "q"⟩ (.app (.app (.var ⟨14, "withY"⟩) (.var ⟨23, "p"⟩)) (.int 7)) (.letin ⟨26, "_"⟩ (.app (.var ⟨21, "getY"⟩) (.var ⟨25, "q"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨9, "nextX"⟩) (.var ⟨23, "p"⟩)) (.app (.var ⟨18, "width"⟩) (.var ⟨24, "s"⟩))) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨25, "q"⟩) 1)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))) (fun _ _ => True) [(⟨21, "getY"⟩, getY₂₁_fn.clos), (⟨18, "width"⟩, width₁₈_fn.clos), (⟨14, "withY"⟩, withY₁₄_fn.clos), (⟨9, "nextX"⟩, nextX₉_fn.clos)] μ := by
  simp [getY₂₁_fn, width₁₈_fn, withY₁₄_fn, nextX₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let p = {3; 4} in (let s = {p; {10; 0}} in (let q = ((withY p) 7) in (let _ = (getY q) in (let %r = ((let %r = ((nextX p) + (width s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨23, "p"⟩ (.record [(.int 3), (.int 4)]) (.letin ⟨24, "s"⟩ (.record [(.var ⟨23, "p"⟩), (.record [(.int 10), (.int 0)])]) (.letin ⟨25, "q"⟩ (.app (.app (.var ⟨14, "withY"⟩) (.var ⟨23, "p"⟩)) (.int 7)) (.letin ⟨26, "_"⟩ (.app (.var ⟨21, "getY"⟩) (.var ⟨25, "q"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨9, "nextX"⟩) (.var ⟨23, "p"⟩)) (.app (.var ⟨18, "width"⟩) (.var ⟨24, "s"⟩))) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨25, "q"⟩) 1)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))) (fun _ _ => True) [(⟨21, "getY"⟩, getY₂₁_fn.clos), (⟨18, "width"⟩, width₁₈_fn.clos), (⟨14, "withY"⟩, withY₁₄_fn.clos), (⟨9, "nextX"⟩, nextX₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [getY₂₁_fn, width₁₈_fn, withY₁₄_fn, nextX₉_fn]) (.cons (.cons (.cons (.cons .nil nextX₉_body) withY₁₄_body) width₁₈_body) getY₂₁_body) (top1_wp μ)
