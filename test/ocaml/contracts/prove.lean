import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let both a b = ...`, with its contract. -/
def both₁₀_fn : RecFun where
  name := ⟨10, "both"⟩
  recursive := false
  x := ⟨8, "a"⟩
  rest := [⟨9, "b"⟩]
  body := (.ite (.var ⟨8, "a"⟩) (.var ⟨9, "b"⟩) (.bool false))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₈ : Bool) (b₉ : Bool), arg0 = .bool a₈ ∧ arg1 = .bool b₉ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₈ : Bool) (b₉ : Bool) (r₁₁ : Bool), arg0 = .bool a₈ ∧ arg1 = .bool b₉ ∧ res = .bool r₁₁ ∧ ((r₁₁ = true) ↔ ((a₈ = true) ∧ (b₉ = true)))
      | _, _, _, _ => False }

/-- The proof obligation of `both`. If the proof fails, write one by hand. -/
theorem both₁₀_body : both₁₀_fn.BodyOk .none [both₁₀_fn] := by
  intro va0 va1 μ ⟨a₈, b₉, hva0, hva1, hpre⟩
  subst hva0 hva1
  cases a₈
  cases b₉
  all_goals simp [both₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_omega

/-- `both` meets its contract: every call of `both` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem both₁₀_correct : both₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [both₁₀_fn]) (.cons .nil both₁₀_body) (by simp)

/-- `let rec length l = ...`, with its contract. -/
def length₁₂_fn : RecFun where
  name := ⟨12, "length"⟩
  recursive := true
  x := ⟨13, "l"⟩
  body := (.matchList (.var ⟨13, "l"⟩) (.int 0) ⟨14, "_"⟩ ⟨15, "t"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨12, "length"⟩) (.var ⟨15, "t"⟩))) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨10, "both"⟩, both₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₃ : Diva.Value), arg0 = l₁₃ ∧ l₁₃.isProperList = true ∧ ((Diva.Value.length l₁₃) ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₃ : Diva.Value) (r₁₇ : Int), arg0 = l₁₃ ∧ l₁₃.isProperList = true ∧ res = .int r₁₇ ∧ ((-4611686018427387904) ≤ r₁₇) ∧ (r₁₇ ≤ 4611686018427387903) ∧ (r₁₇ = (Diva.Value.length l₁₃))
      | _, _, _, _ => False }

/-- The proof obligation of `length`. If the proof fails, write one by hand. -/
theorem length₁₂_body : length₁₂_fn.BodyOk .none [length₁₂_fn, both₁₀_fn] := by
  intro va μ ⟨l₁₃, hva, hpre⟩
  subst hva
  cases va
  all_goals simp [length₁₂_fn, both₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_lists

/-- `length` meets its contract: every call of `length` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem length₁₂_correct : length₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [length₁₂_fn, both₁₀_fn]) (.cons (.cons .nil both₁₀_body) length₁₂_body) (by simp)

/-- `let has_two l = ...`, with its contract. -/
def has_two₂₃_fn : RecFun where
  name := ⟨23, "has_two"⟩
  recursive := false
  x := ⟨18, "l"⟩
  body := (.matchList (.var ⟨18, "l"⟩) (.bool false) ⟨19, "_"⟩ ⟨20, "%t1"⟩ (.matchList (.var ⟨20, "%t1"⟩) (.bool false) ⟨21, "_"⟩ ⟨22, "_"⟩ (.bool true)))
  ρ := [(⟨12, "length"⟩, length₁₂_fn.clos), (⟨10, "both"⟩, both₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₈ : Diva.Value), arg0 = l₁₈ ∧ l₁₈.isProperList = true ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₈ : Diva.Value) (r₂₄ : Bool), arg0 = l₁₈ ∧ l₁₈.isProperList = true ∧ res = .bool r₂₄ ∧ ((r₂₄ = true) ↔ ((Diva.Value.length l₁₈) ≥ 2))
      | _, _, _, _ => False }

/-- The proof obligation of `has_two`. If the proof fails, write one by hand. -/
theorem has_two₂₃_body : has_two₂₃_fn.BodyOk .none [has_two₂₃_fn, length₁₂_fn, both₁₀_fn] := by
  intro va μ ⟨l₁₈, hva, hpre⟩
  subst hva
  cases va
  all_goals simp [has_two₂₃_fn, length₁₂_fn, both₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_lists

/-- `has_two` meets its contract: every call of `has_two` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem has_two₂₃_correct : has_two₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [has_two₂₃_fn, length₁₂_fn, both₁₀_fn]) (.cons (.cons (.cons .nil both₁₀_body) length₁₂_body) has_two₂₃_body) (by simp)

/-- The proof obligation of the top-level expression `(if ((both true) (has_two (3 :: (4 :: [])))) then (let _ = (length (1 :: (2 :: []))) in ()) else ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [has_two₂₃_fn, length₁₂_fn, both₁₀_fn] (.ite (.app (.app (.var ⟨10, "both"⟩) (.bool true)) (.app (.var ⟨23, "has_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.letin ⟨25, "_"⟩ (.app (.var ⟨12, "length"⟩) (.cons (.int 1) (.cons (.int 2) .nil))) .unit) .unit) (fun _ _ => True) [(⟨23, "has_two"⟩, has_two₂₃_fn.clos), (⟨12, "length"⟩, length₁₂_fn.clos), (⟨10, "both"⟩, both₁₀_fn.clos)] μ := by
  simp [has_two₂₃_fn, length₁₂_fn, both₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(if ((both true) (has_two (3 :: (4 :: [])))) then (let _ = (length (1 :: (2 :: []))) in ()) else ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.ite (.app (.app (.var ⟨10, "both"⟩) (.bool true)) (.app (.var ⟨23, "has_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.letin ⟨25, "_"⟩ (.app (.var ⟨12, "length"⟩) (.cons (.int 1) (.cons (.int 2) .nil))) .unit) .unit) (fun _ _ => True) [(⟨23, "has_two"⟩, has_two₂₃_fn.clos), (⟨12, "length"⟩, length₁₂_fn.clos), (⟨10, "both"⟩, both₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [has_two₂₃_fn, length₁₂_fn, both₁₀_fn]) (.cons (.cons (.cons .nil both₁₀_body) length₁₂_body) has_two₂₃_body) (top1_wp μ)
