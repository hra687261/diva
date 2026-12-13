import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next a = ...`, with its contract. -/
def next₈_fn : RecFun where
  name := ⟨8, "next"⟩
  recursive := false
  x := ⟨6, "a"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "a"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₆ : Int), arg0 = .int a₆ ∧ (isSInt32 a₆) ∧ (a₆ < 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₆ : Int) (result₉ : Int), arg0 = .int a₆ ∧ res = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ = (a₆ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₈_body : next₈_fn.BodyOk .none [next₈_fn] := by
  intro va μ ⟨a₆, hva, hpre⟩
  subst hva
  simp [next₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₈_correct : next₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₈_fn]) (.cons .nil next₈_body) (by simp)

/-- `first`, which has no contract. -/
def first₁₂_val : Value := .clos [] ⟨10, "p"⟩ (.letin ⟨11, "x"⟩ (.field (.var ⟨10, "p"⟩) 0) (.var ⟨11, "x"⟩)) [(⟨8, "next"⟩, next₈_fn.clos)]

/-- `let twice a = ...`, with its contract. -/
def twice₁₅_fn : RecFun where
  name := ⟨15, "twice"⟩
  recursive := false
  x := ⟨13, "a"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .mul (.int 2) (.var ⟨13, "a"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨12, "first"⟩, first₁₂_val), (⟨8, "next"⟩, next₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₃ : Int), arg0 = .int a₁₃ ∧ (isSInt32 a₁₃) ∧ (((0 - 1000) < a₁₃) ∧ (a₁₃ < 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₃ : Int) (result₁₆ : Int), arg0 = .int a₁₃ ∧ res = .int result₁₆ ∧ (isSInt32 result₁₆) ∧ (result₁₆ = (2 * a₁₃))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₅_body : twice₁₅_fn.BodyOk .none [twice₁₅_fn, next₈_fn] := by
  intro va μ ⟨a₁₃, hva, hpre⟩
  subst hva
  simp [twice₁₅_fn, first₁₂_val, next₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₅_correct : twice₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₁₅_fn, next₈_fn]) (.cons (.cons .nil next₈_body) twice₁₅_body) (by simp)

/-- `let swapped p = ...`, with its contract. -/
def swapped₁₉_fn : RecFun where
  name := ⟨19, "swapped"⟩
  recursive := false
  x := ⟨17, "p"⟩
  body := (.letin ⟨18, "q"⟩ (.record (.cons (.field (.var ⟨17, "p"⟩) 1) (.cons (.int 0) .nil))) (.var ⟨18, "q"⟩))
  ρ := [(⟨15, "twice"⟩, twice₁₅_fn.clos), (⟨12, "first"⟩, first₁₂_val), (⟨8, "next"⟩, next₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₁₇_0 : Int) (p₁₇_1 : Int), arg0 = .record [.int p₁₇_0, .int p₁₇_1] ∧ isSInt32 p₁₇_0 ∧ isSInt32 p₁₇_1 ∧ ((0 ≤ p₁₇_1) ∧ (p₁₇_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₁₇_0 : Int) (p₁₇_1 : Int) (result₂₀_0 : Int) (result₂₀_1 : Int), arg0 = .record [.int p₁₇_0, .int p₁₇_1] ∧ res = .record [.int result₂₀_0, .int result₂₀_1] ∧ isSInt32 p₁₇_0 ∧ isSInt32 p₁₇_1 ∧ isSInt32 result₂₀_0 ∧ isSInt32 result₂₀_1 ∧ ((result₂₀_0 = p₁₇_1) ∧ (result₂₀_1 = 0))
      | _, _, _, _ => False }

/-- The proof obligation of `swapped`. If the proof fails, write one by hand. -/
theorem swapped₁₉_body : swapped₁₉_fn.BodyOk .none [swapped₁₉_fn, twice₁₅_fn, next₈_fn] := by
  intro va μ ⟨p₁₇_0, p₁₇_1, hva, hpre⟩
  subst hva
  simp [swapped₁₉_fn, twice₁₅_fn, first₁₂_val, next₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `swapped` meets its contract: every call of `swapped` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swapped₁₉_correct : swapped₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swapped₁₉_fn, twice₁₅_fn, next₈_fn]) (.cons (.cons (.cons .nil next₈_body) twice₁₅_body) swapped₁₉_body) (by simp)

/-- The proof obligation of the top-level expression `(let small = (((255 mod 256) + 256) mod 256) in (let small = ((((let %r = (small + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) mod 256) + 256) mod 256) in (let t = (twice 4) in (let p = {(next t); 3} in (let s = (swapped p) in (let %r = ((let %r = (p.0 + p.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [swapped₁₉_fn, twice₁₅_fn, next₈_fn] (.letin ⟨21, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨23, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨21, "small"⟩) (.int 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨24, "t"⟩ (.app (.var ⟨15, "twice"⟩) (.int 4)) (.letin ⟨25, "p"⟩ (.record (.cons (.app (.var ⟨8, "next"⟩) (.var ⟨24, "t"⟩)) (.cons (.int 3) .nil))) (.letin ⟨26, "s"⟩ (.app (.var ⟨19, "swapped"⟩) (.var ⟨25, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨25, "p"⟩) 0) (.field (.var ⟨25, "p"⟩) 1)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨26, "s"⟩) 0)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (fun _ _ => True) [(⟨19, "swapped"⟩, swapped₁₉_fn.clos), (⟨15, "twice"⟩, twice₁₅_fn.clos), (⟨12, "first"⟩, first₁₂_val), (⟨8, "next"⟩, next₈_fn.clos)] μ := by
  simp [swapped₁₉_fn, twice₁₅_fn, first₁₂_val, next₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let small = (((255 mod 256) + 256) mod 256) in (let small = ((((let %r = (small + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) mod 256) + 256) mod 256) in (let t = (twice 4) in (let p = {(next t); 3} in (let s = (swapped p) in (let %r = ((let %r = (p.0 + p.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨21, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨23, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨21, "small"⟩) (.int 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨24, "t"⟩ (.app (.var ⟨15, "twice"⟩) (.int 4)) (.letin ⟨25, "p"⟩ (.record (.cons (.app (.var ⟨8, "next"⟩) (.var ⟨24, "t"⟩)) (.cons (.int 3) .nil))) (.letin ⟨26, "s"⟩ (.app (.var ⟨19, "swapped"⟩) (.var ⟨25, "p"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨25, "p"⟩) 0) (.field (.var ⟨25, "p"⟩) 1)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨26, "s"⟩) 0)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (fun _ _ => True) [(⟨19, "swapped"⟩, swapped₁₉_fn.clos), (⟨15, "twice"⟩, twice₁₅_fn.clos), (⟨12, "first"⟩, first₁₂_val), (⟨8, "next"⟩, next₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [swapped₁₉_fn, twice₁₅_fn, next₈_fn]) (.cons (.cons (.cons .nil next₈_body) twice₁₅_body) swapped₁₉_body) (top1_wp μ)
