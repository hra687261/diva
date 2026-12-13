import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let pick b x y = ...`, with its contract. -/
def pick₉_fn : RecFun where
  name := ⟨9, "pick"⟩
  recursive := false
  x := ⟨6, "b"⟩
  rest := [⟨7, "x"⟩, ⟨8, "y"⟩]
  body := (.ite (.var ⟨6, "b"⟩) (.var ⟨7, "x"⟩) (.var ⟨8, "y"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (b₆ : Bool) (x₇ : Int) (y₈ : Int), arg0 = .bool b₆ ∧ arg1 = .int x₇ ∧ arg2 = .int y₈ ∧ ((b₆ = true) ∨ (x₇ = y₈))
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (b₆ : Bool) (x₇ : Int) (y₈ : Int) (r₁₀ : Int), arg0 = .bool b₆ ∧ arg1 = .int x₇ ∧ arg2 = .int y₈ ∧ res = .int r₁₀ ∧ (r₁₀ = x₇)
      | _, _, _, _ => False }

/-- The proof obligation of `pick`. If the proof fails, write one by hand. -/
theorem pick₉_body : pick₉_fn.BodyOk .none [pick₉_fn] := by
  intro va0 va1 va2 μ ⟨b₆, x₇, y₈, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  cases b₆
  all_goals simp [pick₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at *
  all_goals split_omega

/-- `pick` meets its contract: every call of `pick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pick₉_correct : pick₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [pick₉_fn]) (.cons .nil pick₉_body) (by simp)

/-- `let negate b = ...`, with its contract. -/
def negate₁₂_fn : RecFun where
  name := ⟨12, "negate"⟩
  recursive := false
  x := ⟨11, "b"⟩
  body := (.ite (.var ⟨11, "b"⟩) (.bool false) (.bool true))
  ρ := [(⟨9, "pick"⟩, pick₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (b₁₁ : Bool), arg0 = .bool b₁₁ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (b₁₁ : Bool) (r₁₃ : Bool), arg0 = .bool b₁₁ ∧ res = .bool r₁₃ ∧ ((r₁₃ = true) ↔ (¬ (b₁₁ = true)))
      | _, _, _, _ => False }

/-- The proof obligation of `negate`. If the proof fails, write one by hand. -/
theorem negate₁₂_body : negate₁₂_fn.BodyOk .none [negate₁₂_fn, pick₉_fn] := by
  intro va μ ⟨b₁₁, hva, hpre⟩
  subst hva
  cases b₁₁
  all_goals simp [negate₁₂_fn, pick₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at *
  all_goals split_omega

/-- `negate` meets its contract: every call of `negate` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem negate₁₂_correct : negate₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [negate₁₂_fn, pick₉_fn]) (.cons (.cons .nil pick₉_body) negate₁₂_body) (by simp)

/-- `let is_empty l = ...`, with its contract. -/
def is_empty₁₇_fn : RecFun where
  name := ⟨17, "is_empty"⟩
  recursive := false
  x := ⟨14, "l"⟩
  body := (.matchList (.var ⟨14, "l"⟩) (.bool true) ⟨15, "_"⟩ ⟨16, "_"⟩ (.bool false))
  ρ := [(⟨12, "negate"⟩, negate₁₂_fn.clos), (⟨9, "pick"⟩, pick₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₄ : Diva.Value), arg0 = l₁₄ ∧ l₁₄.isProperList = true ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₄ : Diva.Value) (r₁₈ : Bool), arg0 = l₁₄ ∧ l₁₄.isProperList = true ∧ res = .bool r₁₈ ∧ ((r₁₈ = true) ↔ ((Diva.Value.length l₁₄) = 0))
      | _, _, _, _ => False }

/-- The proof obligation of `is_empty`. If the proof fails, write one by hand. -/
theorem is_empty₁₇_body : is_empty₁₇_fn.BodyOk .none [is_empty₁₇_fn, negate₁₂_fn, pick₉_fn] := by
  intro va μ ⟨l₁₄, hva, hpre⟩
  subst hva
  cases va
  all_goals simp [is_empty₁₇_fn, negate₁₂_fn, pick₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at *
  all_goals split_lists

/-- `is_empty` meets its contract: every call of `is_empty` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem is_empty₁₇_correct : is_empty₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [is_empty₁₇_fn, negate₁₂_fn, pick₉_fn]) (.cons (.cons (.cons .nil pick₉_body) negate₁₂_body) is_empty₁₇_body) (by simp)

/-- `let at_least_two l = ...`, with its contract. -/
def at_least_two₂₄_fn : RecFun where
  name := ⟨24, "at_least_two"⟩
  recursive := false
  x := ⟨19, "l"⟩
  body := (.matchList (.var ⟨19, "l"⟩) (.int 0) ⟨20, "_"⟩ ⟨21, "t"⟩ (.matchList (.var ⟨21, "t"⟩) (.int 1) ⟨22, "_"⟩ ⟨23, "_"⟩ (.int 2)))
  ρ := [(⟨17, "is_empty"⟩, is_empty₁₇_fn.clos), (⟨12, "negate"⟩, negate₁₂_fn.clos), (⟨9, "pick"⟩, pick₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₉ : Diva.Value), arg0 = l₁₉ ∧ l₁₉.isProperList = true ∧ ((Diva.Value.length l₁₉) ≥ 2)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₉ : Diva.Value) (r₂₅ : Int), arg0 = l₁₉ ∧ l₁₉.isProperList = true ∧ res = .int r₂₅ ∧ (r₂₅ = 2)
      | _, _, _, _ => False }

/-- The proof obligation of `at_least_two`. If the proof fails, write one by hand. -/
theorem at_least_two₂₄_body : at_least_two₂₄_fn.BodyOk .none [at_least_two₂₄_fn, is_empty₁₇_fn, negate₁₂_fn, pick₉_fn] := by
  intro va μ ⟨l₁₉, hva, hpre⟩
  subst hva
  cases va
  all_goals simp [at_least_two₂₄_fn, is_empty₁₇_fn, negate₁₂_fn, pick₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at *
  all_goals split_lists

/-- `at_least_two` meets its contract: every call of `at_least_two` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem at_least_two₂₄_correct : at_least_two₂₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [at_least_two₂₄_fn, is_empty₁₇_fn, negate₁₂_fn, pick₉_fn]) (.cons (.cons (.cons (.cons .nil pick₉_body) negate₁₂_body) is_empty₁₇_body) at_least_two₂₄_body) (by simp)

/-- The proof obligation of the top-level expression `(((((pick (negate false)) 1) 2) + (at_least_two (3 :: (4 :: [])))) + (if (is_empty []) then 1 else 0))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [at_least_two₂₄_fn, is_empty₁₇_fn, negate₁₂_fn, pick₉_fn] (.binop .add (.binop .add (.app (.app (.app (.var ⟨9, "pick"⟩) (.app (.var ⟨12, "negate"⟩) (.bool false))) (.int 1)) (.int 2)) (.app (.var ⟨24, "at_least_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.ite (.app (.var ⟨17, "is_empty"⟩) .nil) (.int 1) (.int 0))) (fun _ _ => True) [(⟨24, "at_least_two"⟩, at_least_two₂₄_fn.clos), (⟨17, "is_empty"⟩, is_empty₁₇_fn.clos), (⟨12, "negate"⟩, negate₁₂_fn.clos), (⟨9, "pick"⟩, pick₉_fn.clos)] μ := by
  simp [at_least_two₂₄_fn, is_empty₁₇_fn, negate₁₂_fn, pick₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(((((pick (negate false)) 1) 2) + (at_least_two (3 :: (4 :: [])))) + (if (is_empty []) then 1 else 0))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.binop .add (.binop .add (.app (.app (.app (.var ⟨9, "pick"⟩) (.app (.var ⟨12, "negate"⟩) (.bool false))) (.int 1)) (.int 2)) (.app (.var ⟨24, "at_least_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.ite (.app (.var ⟨17, "is_empty"⟩) .nil) (.int 1) (.int 0))) (fun _ _ => True) [(⟨24, "at_least_two"⟩, at_least_two₂₄_fn.clos), (⟨17, "is_empty"⟩, is_empty₁₇_fn.clos), (⟨12, "negate"⟩, negate₁₂_fn.clos), (⟨9, "pick"⟩, pick₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [at_least_two₂₄_fn, is_empty₁₇_fn, negate₁₂_fn, pick₉_fn]) (.cons (.cons (.cons (.cons .nil pick₉_body) negate₁₂_body) is_empty₁₇_body) at_least_two₂₄_body) (top1_wp μ)
