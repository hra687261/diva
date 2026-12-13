import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let both a b = ...`, with its contract. -/
def both₈_fn : RecFun where
  name := ⟨8, "both"⟩
  recursive := false
  x := ⟨6, "a"⟩
  rest := [⟨7, "b"⟩]
  body := (.ite (.var ⟨6, "a"⟩) (.var ⟨7, "b"⟩) (.bool false))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₆ : Bool) (b₇ : Bool), arg0 = .bool a₆ ∧ arg1 = .bool b₇ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₆ : Bool) (b₇ : Bool) (r₉ : Bool), arg0 = .bool a₆ ∧ arg1 = .bool b₇ ∧ res = .bool r₉ ∧ ((r₉ = true) ↔ ((a₆ = true) ∧ (b₇ = true)))
      | _, _, _, _ => False }

/-- The proof obligation of `both`. If the proof fails, write one by hand. -/
theorem both₈_body : both₈_fn.BodyOk .none [both₈_fn] := by
  intro va0 va1 μ ⟨a₆, b₇, hva0, hva1, hpre⟩
  subst hva0 hva1
  cases a₆
  cases b₇
  all_goals simp [both₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at *
  all_goals split_omega

/-- `both` meets its contract: every call of `both` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem both₈_correct : both₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [both₈_fn]) (.cons .nil both₈_body) (by simp)

/-- `let rec length l = ...`, with its contract. -/
def length₁₀_fn : RecFun where
  name := ⟨10, "length"⟩
  recursive := true
  x := ⟨11, "l"⟩
  body := (.matchList (.var ⟨11, "l"⟩) (.int 0) ⟨12, "_"⟩ ⟨13, "t"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨10, "length"⟩) (.var ⟨13, "t"⟩))) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨8, "both"⟩, both₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₁ : Diva.Value), arg0 = l₁₁ ∧ l₁₁.isProperList = true ∧ ((Diva.Value.length l₁₁) ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₁ : Diva.Value) (r₁₅ : Int), arg0 = l₁₁ ∧ l₁₁.isProperList = true ∧ res = .int r₁₅ ∧ ((-4611686018427387904) ≤ r₁₅) ∧ (r₁₅ ≤ 4611686018427387903) ∧ (r₁₅ = (Diva.Value.length l₁₁))
      | _, _, _, _ => False }

/-- The proof obligation of `length`. If the proof fails, write one by hand. -/
theorem length₁₀_body : length₁₀_fn.BodyOk .none [length₁₀_fn, both₈_fn] := by
  intro va μ ⟨l₁₁, hva, hpre⟩
  subst hva
  cases va
  all_goals simp [length₁₀_fn, both₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at *
  all_goals split_lists

/-- `length` meets its contract: every call of `length` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem length₁₀_correct : length₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [length₁₀_fn, both₈_fn]) (.cons (.cons .nil both₈_body) length₁₀_body) (by simp)

/-- `let has_two l = ...`, with its contract. -/
def has_two₂₁_fn : RecFun where
  name := ⟨21, "has_two"⟩
  recursive := false
  x := ⟨16, "l"⟩
  body := (.matchList (.var ⟨16, "l"⟩) (.bool false) ⟨17, "_"⟩ ⟨18, "%t1"⟩ (.matchList (.var ⟨18, "%t1"⟩) (.bool false) ⟨19, "_"⟩ ⟨20, "_"⟩ (.bool true)))
  ρ := [(⟨10, "length"⟩, length₁₀_fn.clos), (⟨8, "both"⟩, both₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₆ : Diva.Value), arg0 = l₁₆ ∧ l₁₆.isProperList = true ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₆ : Diva.Value) (r₂₂ : Bool), arg0 = l₁₆ ∧ l₁₆.isProperList = true ∧ res = .bool r₂₂ ∧ ((r₂₂ = true) ↔ ((Diva.Value.length l₁₆) ≥ 2))
      | _, _, _, _ => False }

/-- The proof obligation of `has_two`. If the proof fails, write one by hand. -/
theorem has_two₂₁_body : has_two₂₁_fn.BodyOk .none [has_two₂₁_fn, length₁₀_fn, both₈_fn] := by
  intro va μ ⟨l₁₆, hva, hpre⟩
  subst hva
  cases va
  all_goals simp [has_two₂₁_fn, length₁₀_fn, both₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at *
  all_goals split_lists

/-- `has_two` meets its contract: every call of `has_two` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem has_two₂₁_correct : has_two₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [has_two₂₁_fn, length₁₀_fn, both₈_fn]) (.cons (.cons (.cons .nil both₈_body) length₁₀_body) has_two₂₁_body) (by simp)

/-- The proof obligation of the top-level expression `(if ((both true) (has_two (3 :: (4 :: [])))) then (let _ = (length (1 :: (2 :: []))) in ()) else ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [has_two₂₁_fn, length₁₀_fn, both₈_fn] (.ite (.app (.app (.var ⟨8, "both"⟩) (.bool true)) (.app (.var ⟨21, "has_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.letin ⟨23, "_"⟩ (.app (.var ⟨10, "length"⟩) (.cons (.int 1) (.cons (.int 2) .nil))) .unit) .unit) (fun _ _ => True) [(⟨21, "has_two"⟩, has_two₂₁_fn.clos), (⟨10, "length"⟩, length₁₀_fn.clos), (⟨8, "both"⟩, both₈_fn.clos)] μ := by
  simp [has_two₂₁_fn, length₁₀_fn, both₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(if ((both true) (has_two (3 :: (4 :: [])))) then (let _ = (length (1 :: (2 :: []))) in ()) else ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.ite (.app (.app (.var ⟨8, "both"⟩) (.bool true)) (.app (.var ⟨21, "has_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.letin ⟨23, "_"⟩ (.app (.var ⟨10, "length"⟩) (.cons (.int 1) (.cons (.int 2) .nil))) .unit) .unit) (fun _ _ => True) [(⟨21, "has_two"⟩, has_two₂₁_fn.clos), (⟨10, "length"⟩, length₁₀_fn.clos), (⟨8, "both"⟩, both₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [has_two₂₁_fn, length₁₀_fn, both₈_fn]) (.cons (.cons (.cons .nil both₈_body) length₁₀_body) has_two₂₁_body) (top1_wp μ)
