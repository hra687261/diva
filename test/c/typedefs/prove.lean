import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next a = ...`, with its contract. -/
def next₉_fn : RecFun where
  name := ⟨9, "next"⟩
  recursive := false
  x := ⟨7, "a"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "a"⟩) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₇ : Int), arg0 = .int a₇ ∧ (isSInt32 a₇) ∧ (a₇ < 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₇ : Int) (result₁₀ : Int), arg0 = .int a₇ ∧ res = .int result₁₀ ∧ (isSInt32 result₁₀) ∧ (result₁₀ = (a₇ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₉_body : next₉_fn.BodyOk .none [next₉_fn] := by
  intro va μ ⟨a₇, hva, hpre⟩
  subst hva
  simp [next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₉_correct : next₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₉_fn]) (.cons .nil next₉_body) (by simp)

/-- `first`, which has no contract. -/
def first₁₃_val : Value := .clos [] ⟨11, "p"⟩ (.letin ⟨12, "x"⟩ (.field (.var ⟨11, "p"⟩) 0) (.var ⟨12, "x"⟩)) [(⟨9, "next"⟩, next₉_fn.clos)]

/-- `let twice a = ...`, with its contract. -/
def twice₁₆_fn : RecFun where
  name := ⟨16, "twice"⟩
  recursive := false
  x := ⟨14, "a"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .mul (.int 2) (.var ⟨14, "a"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨13, "first"⟩, first₁₃_val), (⟨9, "next"⟩, next₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₄ : Int), arg0 = .int a₁₄ ∧ (isSInt32 a₁₄) ∧ (((0 - 1000) < a₁₄) ∧ (a₁₄ < 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₄ : Int) (result₁₇ : Int), arg0 = .int a₁₄ ∧ res = .int result₁₇ ∧ (isSInt32 result₁₇) ∧ (result₁₇ = (2 * a₁₄))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₆_body : twice₁₆_fn.BodyOk .none [twice₁₆_fn, next₉_fn] := by
  intro va μ ⟨a₁₄, hva, hpre⟩
  subst hva
  simp [twice₁₆_fn, first₁₃_val, next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₆_correct : twice₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₁₆_fn, next₉_fn]) (.cons (.cons .nil next₉_body) twice₁₆_body) (by simp)

/-- `let swapped p = ...`, with its contract. -/
def swapped₂₀_fn : RecFun where
  name := ⟨20, "swapped"⟩
  recursive := false
  x := ⟨18, "p"⟩
  body := (.letin ⟨19, "q"⟩ (.record [(.field (.var ⟨18, "p"⟩) 1), (.int 0)]) (.var ⟨19, "q"⟩))
  ρ := [(⟨16, "twice"⟩, twice₁₆_fn.clos), (⟨13, "first"⟩, first₁₃_val), (⟨9, "next"⟩, next₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₁₈_0 : Int) (p₁₈_1 : Int), arg0 = .record [.int p₁₈_0, .int p₁₈_1] ∧ isSInt32 p₁₈_0 ∧ isSInt32 p₁₈_1 ∧ ((0 ≤ p₁₈_1) ∧ (p₁₈_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₁₈_0 : Int) (p₁₈_1 : Int) (result₂₁_0 : Int) (result₂₁_1 : Int), arg0 = .record [.int p₁₈_0, .int p₁₈_1] ∧ res = .record [.int result₂₁_0, .int result₂₁_1] ∧ isSInt32 p₁₈_0 ∧ isSInt32 p₁₈_1 ∧ isSInt32 result₂₁_0 ∧ isSInt32 result₂₁_1 ∧ ((result₂₁_0 = p₁₈_1) ∧ (result₂₁_1 = 0))
      | _, _, _, _ => False }

/-- The proof obligation of `swapped`. If the proof fails, write one by hand. -/
theorem swapped₂₀_body : swapped₂₀_fn.BodyOk .none [swapped₂₀_fn, twice₁₆_fn, next₉_fn] := by
  intro va μ ⟨p₁₈_0, p₁₈_1, hva, hpre⟩
  subst hva
  simp [swapped₂₀_fn, twice₁₆_fn, first₁₃_val, next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `swapped` meets its contract: every call of `swapped` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swapped₂₀_correct : swapped₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swapped₂₀_fn, twice₁₆_fn, next₉_fn]) (.cons (.cons (.cons .nil next₉_body) twice₁₆_body) swapped₂₀_body) (by simp)

/-- The proof obligation of the top-level expression `(let small = (((255 mod 256) + 256) mod 256) in (let small = ((((let %r = (small + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) mod 256) + 256) mod 256) in (let t = (twice 4) in (let p = {(next t); 3} in (let s = (swapped p) in (let %r = ((let %r = (p.0 + p.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [swapped₂₀_fn, twice₁₆_fn, next₉_fn] (.letin ⟨22, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨24, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨22, "small"⟩) (.int 1)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨25, "t"⟩ (.app (.var ⟨16, "twice"⟩) (.int 4)) (.letin ⟨26, "p"⟩ (.record [(.app (.var ⟨9, "next"⟩) (.var ⟨25, "t"⟩)), (.int 3)]) (.letin ⟨27, "s"⟩ (.app (.var ⟨20, "swapped"⟩) (.var ⟨26, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨26, "p"⟩) 0) (.field (.var ⟨26, "p"⟩) 1)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨27, "s"⟩) 0)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (fun _ _ => True) [(⟨20, "swapped"⟩, swapped₂₀_fn.clos), (⟨16, "twice"⟩, twice₁₆_fn.clos), (⟨13, "first"⟩, first₁₃_val), (⟨9, "next"⟩, next₉_fn.clos)] μ := by
  simp [swapped₂₀_fn, twice₁₆_fn, first₁₃_val, next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let small = (((255 mod 256) + 256) mod 256) in (let small = ((((let %r = (small + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) mod 256) + 256) mod 256) in (let t = (twice 4) in (let p = {(next t); 3} in (let s = (swapped p) in (let %r = ((let %r = (p.0 + p.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨22, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨24, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨22, "small"⟩) (.int 1)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨25, "t"⟩ (.app (.var ⟨16, "twice"⟩) (.int 4)) (.letin ⟨26, "p"⟩ (.record [(.app (.var ⟨9, "next"⟩) (.var ⟨25, "t"⟩)), (.int 3)]) (.letin ⟨27, "s"⟩ (.app (.var ⟨20, "swapped"⟩) (.var ⟨26, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨26, "p"⟩) 0) (.field (.var ⟨26, "p"⟩) 1)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨27, "s"⟩) 0)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (fun _ _ => True) [(⟨20, "swapped"⟩, swapped₂₀_fn.clos), (⟨16, "twice"⟩, twice₁₆_fn.clos), (⟨13, "first"⟩, first₁₃_val), (⟨9, "next"⟩, next₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [swapped₂₀_fn, twice₁₆_fn, next₉_fn]) (.cons (.cons (.cons .nil next₉_body) twice₁₆_body) swapped₂₀_body) (top1_wp μ)
