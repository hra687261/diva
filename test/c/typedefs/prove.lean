import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next a = ...`, with its contract. -/
def next₁₀_fn : RecFun where
  name := ⟨10, "next"⟩
  recursive := false
  x := ⟨8, "a"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "a"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₈ : Int), arg0 = .int a₈ ∧ (isSInt32 a₈) ∧ (a₈ < 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₈ : Int) (result₁₁ : Int), arg0 = .int a₈ ∧ res = .int result₁₁ ∧ (isSInt32 result₁₁) ∧ (result₁₁ = (a₈ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₁₀_body : next₁₀_fn.BodyOk .none [next₁₀_fn] := by
  intro va μ ⟨a₈, hva, hpre⟩
  subst hva
  simp [next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₁₀_correct : next₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₁₀_fn]) (.cons .nil next₁₀_body) (by simp)

/-- `first`, which has no contract. -/
def first₁₄_val : Value := .clos [] ⟨12, "p"⟩ (.letin ⟨13, "x"⟩ (.field (.var ⟨12, "p"⟩) 0) (.var ⟨13, "x"⟩)) [(⟨10, "next"⟩, next₁₀_fn.clos)]

/-- `let twice a = ...`, with its contract. -/
def twice₁₇_fn : RecFun where
  name := ⟨17, "twice"⟩
  recursive := false
  x := ⟨15, "a"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .mul (.int 2) (.var ⟨15, "a"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨14, "first"⟩, first₁₄_val), (⟨10, "next"⟩, next₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₅ : Int), arg0 = .int a₁₅ ∧ (isSInt32 a₁₅) ∧ (((0 - 1000) < a₁₅) ∧ (a₁₅ < 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₅ : Int) (result₁₈ : Int), arg0 = .int a₁₅ ∧ res = .int result₁₈ ∧ (isSInt32 result₁₈) ∧ (result₁₈ = (2 * a₁₅))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₇_body : twice₁₇_fn.BodyOk .none [twice₁₇_fn, next₁₀_fn] := by
  intro va μ ⟨a₁₅, hva, hpre⟩
  subst hva
  simp [twice₁₇_fn, first₁₄_val, next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₇_correct : twice₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₁₇_fn, next₁₀_fn]) (.cons (.cons .nil next₁₀_body) twice₁₇_body) (by simp)

/-- `let swapped p = ...`, with its contract. -/
def swapped₂₁_fn : RecFun where
  name := ⟨21, "swapped"⟩
  recursive := false
  x := ⟨19, "p"⟩
  body := (.letin ⟨20, "q"⟩ (.record [(.field (.var ⟨19, "p"⟩) 1), (.int 0)]) (.var ⟨20, "q"⟩))
  ρ := [(⟨17, "twice"⟩, twice₁₇_fn.clos), (⟨14, "first"⟩, first₁₄_val), (⟨10, "next"⟩, next₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₁₉_0 : Int) (p₁₉_1 : Int), arg0 = .record [.int p₁₉_0, .int p₁₉_1] ∧ isSInt32 p₁₉_0 ∧ isSInt32 p₁₉_1 ∧ ((0 ≤ p₁₉_1) ∧ (p₁₉_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₁₉_0 : Int) (p₁₉_1 : Int) (result₂₂_0 : Int) (result₂₂_1 : Int), arg0 = .record [.int p₁₉_0, .int p₁₉_1] ∧ res = .record [.int result₂₂_0, .int result₂₂_1] ∧ isSInt32 p₁₉_0 ∧ isSInt32 p₁₉_1 ∧ isSInt32 result₂₂_0 ∧ isSInt32 result₂₂_1 ∧ ((result₂₂_0 = p₁₉_1) ∧ (result₂₂_1 = 0))
      | _, _, _, _ => False }

/-- The proof obligation of `swapped`. If the proof fails, write one by hand. -/
theorem swapped₂₁_body : swapped₂₁_fn.BodyOk .none [swapped₂₁_fn, twice₁₇_fn, next₁₀_fn] := by
  intro va μ ⟨p₁₉_0, p₁₉_1, hva, hpre⟩
  subst hva
  simp [swapped₂₁_fn, twice₁₇_fn, first₁₄_val, next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `swapped` meets its contract: every call of `swapped` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swapped₂₁_correct : swapped₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swapped₂₁_fn, twice₁₇_fn, next₁₀_fn]) (.cons (.cons (.cons .nil next₁₀_body) twice₁₇_body) swapped₂₁_body) (by simp)

/-- The proof obligation of the top-level expression `(let small = (((255 mod 256) + 256) mod 256) in (let small = ((((let %r = (small + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) mod 256) + 256) mod 256) in (let t = (twice 4) in (let p = {(next t); 3} in (let s = (swapped p) in (let %r = ((let %r = (p.0 + p.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [swapped₂₁_fn, twice₁₇_fn, next₁₀_fn] (.letin ⟨23, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨25, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨23, "small"⟩) (.int 1)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨26, "t"⟩ (.app (.var ⟨17, "twice"⟩) (.int 4)) (.letin ⟨27, "p"⟩ (.record [(.app (.var ⟨10, "next"⟩) (.var ⟨26, "t"⟩)), (.int 3)]) (.letin ⟨28, "s"⟩ (.app (.var ⟨21, "swapped"⟩) (.var ⟨27, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨27, "p"⟩) 0) (.field (.var ⟨27, "p"⟩) 1)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨28, "s"⟩) 0)) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (fun _ _ => True) [(⟨21, "swapped"⟩, swapped₂₁_fn.clos), (⟨17, "twice"⟩, twice₁₇_fn.clos), (⟨14, "first"⟩, first₁₄_val), (⟨10, "next"⟩, next₁₀_fn.clos)] μ := by
  simp [swapped₂₁_fn, twice₁₇_fn, first₁₄_val, next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let small = (((255 mod 256) + 256) mod 256) in (let small = ((((let %r = (small + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) mod 256) + 256) mod 256) in (let t = (twice 4) in (let p = {(next t); 3} in (let s = (swapped p) in (let %r = ((let %r = (p.0 + p.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨23, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨25, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨23, "small"⟩) (.int 1)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨26, "t"⟩ (.app (.var ⟨17, "twice"⟩) (.int 4)) (.letin ⟨27, "p"⟩ (.record [(.app (.var ⟨10, "next"⟩) (.var ⟨26, "t"⟩)), (.int 3)]) (.letin ⟨28, "s"⟩ (.app (.var ⟨21, "swapped"⟩) (.var ⟨27, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨27, "p"⟩) 0) (.field (.var ⟨27, "p"⟩) 1)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨28, "s"⟩) 0)) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (fun _ _ => True) [(⟨21, "swapped"⟩, swapped₂₁_fn.clos), (⟨17, "twice"⟩, twice₁₇_fn.clos), (⟨14, "first"⟩, first₁₄_val), (⟨10, "next"⟩, next₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [swapped₂₁_fn, twice₁₇_fn, next₁₀_fn]) (.cons (.cons (.cons .nil next₁₀_body) twice₁₇_body) swapped₂₁_body) (top1_wp μ)
