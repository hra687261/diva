import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let both a b = ...`, with its contract. -/
def both₉_fn : RecFun where
  name := ⟨9, "both"⟩
  recursive := false
  x := ⟨7, "a"⟩
  rest := [⟨8, "b"⟩]
  body := (.ite (.var ⟨7, "a"⟩) (.var ⟨8, "b"⟩) (.bool false))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₇ : Bool) (b₈ : Bool), arg0 = .bool a₇ ∧ arg1 = .bool b₈ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₇ : Bool) (b₈ : Bool) (r₁₀ : Bool), arg0 = .bool a₇ ∧ arg1 = .bool b₈ ∧ res = .bool r₁₀ ∧ ((r₁₀ = true) ↔ ((a₇ = true) ∧ (b₈ = true)))
      | _, _, _, _ => False }

/-- The proof obligation of `both`. If the proof fails, write one by hand. -/
theorem both₉_body : both₉_fn.BodyOk .none [both₉_fn] := by
  intro va0 va1 μ ⟨a₇, b₈, hva0, hva1, hpre⟩
  subst hva0 hva1
  cases a₇
  cases b₈
  all_goals simp [both₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_omega

/-- `both` meets its contract: every call of `both` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem both₉_correct : both₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [both₉_fn]) (.cons .nil both₉_body) (by simp)

/-- `let rec length l = ...`, with its contract. -/
def length₁₁_fn : RecFun where
  name := ⟨11, "length"⟩
  recursive := true
  x := ⟨12, "l"⟩
  body := (.matchList (.var ⟨12, "l"⟩) (.int 0) ⟨13, "_"⟩ ⟨14, "t"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨11, "length"⟩) (.var ⟨14, "t"⟩))) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨9, "both"⟩, both₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₂ : Diva.Value), arg0 = l₁₂ ∧ l₁₂.isProperList = true ∧ ((Diva.Value.length l₁₂) ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₂ : Diva.Value) (r₁₆ : Int), arg0 = l₁₂ ∧ l₁₂.isProperList = true ∧ res = .int r₁₆ ∧ ((-4611686018427387904) ≤ r₁₆) ∧ (r₁₆ ≤ 4611686018427387903) ∧ (r₁₆ = (Diva.Value.length l₁₂))
      | _, _, _, _ => False }

/-- The proof obligation of `length`. If the proof fails, write one by hand. -/
theorem length₁₁_body : length₁₁_fn.BodyOk .none [length₁₁_fn, both₉_fn] := by
  intro va μ ⟨l₁₂, hva, hpre⟩
  subst hva
  cases va
  all_goals simp [length₁₁_fn, both₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_lists

/-- `length` meets its contract: every call of `length` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem length₁₁_correct : length₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [length₁₁_fn, both₉_fn]) (.cons (.cons .nil both₉_body) length₁₁_body) (by simp)

/-- `let has_two l = ...`, with its contract. -/
def has_two₂₂_fn : RecFun where
  name := ⟨22, "has_two"⟩
  recursive := false
  x := ⟨17, "l"⟩
  body := (.matchList (.var ⟨17, "l"⟩) (.bool false) ⟨18, "_"⟩ ⟨19, "%t1"⟩ (.matchList (.var ⟨19, "%t1"⟩) (.bool false) ⟨20, "_"⟩ ⟨21, "_"⟩ (.bool true)))
  ρ := [(⟨11, "length"⟩, length₁₁_fn.clos), (⟨9, "both"⟩, both₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₇ : Diva.Value), arg0 = l₁₇ ∧ l₁₇.isProperList = true ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₇ : Diva.Value) (r₂₃ : Bool), arg0 = l₁₇ ∧ l₁₇.isProperList = true ∧ res = .bool r₂₃ ∧ ((r₂₃ = true) ↔ ((Diva.Value.length l₁₇) ≥ 2))
      | _, _, _, _ => False }

/-- The proof obligation of `has_two`. If the proof fails, write one by hand. -/
theorem has_two₂₂_body : has_two₂₂_fn.BodyOk .none [has_two₂₂_fn, length₁₁_fn, both₉_fn] := by
  intro va μ ⟨l₁₇, hva, hpre⟩
  subst hva
  cases va
  all_goals simp [has_two₂₂_fn, length₁₁_fn, both₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_lists

/-- `has_two` meets its contract: every call of `has_two` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem has_two₂₂_correct : has_two₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [has_two₂₂_fn, length₁₁_fn, both₉_fn]) (.cons (.cons (.cons .nil both₉_body) length₁₁_body) has_two₂₂_body) (by simp)

/-- The proof obligation of the top-level expression `(if ((both true) (has_two (3 :: (4 :: [])))) then (let _ = (length (1 :: (2 :: []))) in ()) else ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [has_two₂₂_fn, length₁₁_fn, both₉_fn] (.ite (.app (.app (.var ⟨9, "both"⟩) (.bool true)) (.app (.var ⟨22, "has_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.letin ⟨24, "_"⟩ (.app (.var ⟨11, "length"⟩) (.cons (.int 1) (.cons (.int 2) .nil))) .unit) .unit) (fun _ _ => True) [(⟨22, "has_two"⟩, has_two₂₂_fn.clos), (⟨11, "length"⟩, length₁₁_fn.clos), (⟨9, "both"⟩, both₉_fn.clos)] μ := by
  simp [has_two₂₂_fn, length₁₁_fn, both₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(if ((both true) (has_two (3 :: (4 :: [])))) then (let _ = (length (1 :: (2 :: []))) in ()) else ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.ite (.app (.app (.var ⟨9, "both"⟩) (.bool true)) (.app (.var ⟨22, "has_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.letin ⟨24, "_"⟩ (.app (.var ⟨11, "length"⟩) (.cons (.int 1) (.cons (.int 2) .nil))) .unit) .unit) (fun _ _ => True) [(⟨22, "has_two"⟩, has_two₂₂_fn.clos), (⟨11, "length"⟩, length₁₁_fn.clos), (⟨9, "both"⟩, both₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [has_two₂₂_fn, length₁₁_fn, both₉_fn]) (.cons (.cons (.cons .nil both₉_body) length₁₁_body) has_two₂₂_body) (top1_wp μ)
