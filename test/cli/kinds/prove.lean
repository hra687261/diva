import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let pick b x y = ...`, with its contract. -/
def pick₁₀_fn : RecFun where
  name := ⟨10, "pick"⟩
  recursive := false
  x := ⟨7, "b"⟩
  rest := [⟨8, "x"⟩, ⟨9, "y"⟩]
  body := (.ite (.var ⟨7, "b"⟩) (.var ⟨8, "x"⟩) (.var ⟨9, "y"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (b₇ : Bool) (x₈ : Int) (y₉ : Int), arg0 = .bool b₇ ∧ arg1 = .int x₈ ∧ arg2 = .int y₉ ∧ ((b₇ = true) ∨ (x₈ = y₉))
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (b₇ : Bool) (x₈ : Int) (y₉ : Int) (r₁₁ : Int), arg0 = .bool b₇ ∧ arg1 = .int x₈ ∧ arg2 = .int y₉ ∧ res = .int r₁₁ ∧ (r₁₁ = x₈)
      | _, _, _, _ => False }

/-- The proof obligation of `pick`. If the proof fails, write one by hand. -/
theorem pick₁₀_body : pick₁₀_fn.BodyOk .none [pick₁₀_fn] := by
  intro va0 va1 va2 μ ⟨b₇, x₈, y₉, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  cases b₇
  all_goals simp [pick₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_omega

/-- `pick` meets its contract: every call of `pick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pick₁₀_correct : pick₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [pick₁₀_fn]) (.cons .nil pick₁₀_body) (by simp)

/-- `let negate b = ...`, with its contract. -/
def negate₁₃_fn : RecFun where
  name := ⟨13, "negate"⟩
  recursive := false
  x := ⟨12, "b"⟩
  body := (.ite (.var ⟨12, "b"⟩) (.bool false) (.bool true))
  ρ := [(⟨10, "pick"⟩, pick₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (b₁₂ : Bool), arg0 = .bool b₁₂ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (b₁₂ : Bool) (r₁₄ : Bool), arg0 = .bool b₁₂ ∧ res = .bool r₁₄ ∧ ((r₁₄ = true) ↔ (¬ (b₁₂ = true)))
      | _, _, _, _ => False }

/-- The proof obligation of `negate`. If the proof fails, write one by hand. -/
theorem negate₁₃_body : negate₁₃_fn.BodyOk .none [negate₁₃_fn, pick₁₀_fn] := by
  intro va μ ⟨b₁₂, hva, hpre⟩
  subst hva
  cases b₁₂
  all_goals simp [negate₁₃_fn, pick₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_omega

/-- `negate` meets its contract: every call of `negate` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem negate₁₃_correct : negate₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [negate₁₃_fn, pick₁₀_fn]) (.cons (.cons .nil pick₁₀_body) negate₁₃_body) (by simp)

/-- `let is_empty l = ...`, with its contract. -/
def is_empty₁₈_fn : RecFun where
  name := ⟨18, "is_empty"⟩
  recursive := false
  x := ⟨15, "l"⟩
  body := (.matchList (.var ⟨15, "l"⟩) (.bool true) ⟨16, "_"⟩ ⟨17, "_"⟩ (.bool false))
  ρ := [(⟨13, "negate"⟩, negate₁₃_fn.clos), (⟨10, "pick"⟩, pick₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₅ : Diva.Value), arg0 = l₁₅ ∧ l₁₅.isProperList = true ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₅ : Diva.Value) (r₁₉ : Bool), arg0 = l₁₅ ∧ l₁₅.isProperList = true ∧ res = .bool r₁₉ ∧ ((r₁₉ = true) ↔ ((Diva.Value.length l₁₅) = 0))
      | _, _, _, _ => False }

/-- The proof obligation of `is_empty`. If the proof fails, write one by hand. -/
theorem is_empty₁₈_body : is_empty₁₈_fn.BodyOk .none [is_empty₁₈_fn, negate₁₃_fn, pick₁₀_fn] := by
  intro va μ ⟨l₁₅, hva, hpre⟩
  subst hva
  cases va
  all_goals simp [is_empty₁₈_fn, negate₁₃_fn, pick₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_lists

/-- `is_empty` meets its contract: every call of `is_empty` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem is_empty₁₈_correct : is_empty₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [is_empty₁₈_fn, negate₁₃_fn, pick₁₀_fn]) (.cons (.cons (.cons .nil pick₁₀_body) negate₁₃_body) is_empty₁₈_body) (by simp)

/-- `let at_least_two l = ...`, with its contract. -/
def at_least_two₂₅_fn : RecFun where
  name := ⟨25, "at_least_two"⟩
  recursive := false
  x := ⟨20, "l"⟩
  body := (.matchList (.var ⟨20, "l"⟩) (.int 0) ⟨21, "_"⟩ ⟨22, "t"⟩ (.matchList (.var ⟨22, "t"⟩) (.int 1) ⟨23, "_"⟩ ⟨24, "_"⟩ (.int 2)))
  ρ := [(⟨18, "is_empty"⟩, is_empty₁₈_fn.clos), (⟨13, "negate"⟩, negate₁₃_fn.clos), (⟨10, "pick"⟩, pick₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₂₀ : Diva.Value), arg0 = l₂₀ ∧ l₂₀.isProperList = true ∧ ((Diva.Value.length l₂₀) ≥ 2)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₂₀ : Diva.Value) (r₂₆ : Int), arg0 = l₂₀ ∧ l₂₀.isProperList = true ∧ res = .int r₂₆ ∧ (r₂₆ = 2)
      | _, _, _, _ => False }

/-- The proof obligation of `at_least_two`. If the proof fails, write one by hand. -/
theorem at_least_two₂₅_body : at_least_two₂₅_fn.BodyOk .none [at_least_two₂₅_fn, is_empty₁₈_fn, negate₁₃_fn, pick₁₀_fn] := by
  intro va μ ⟨l₂₀, hva, hpre⟩
  subst hva
  cases va
  all_goals simp [at_least_two₂₅_fn, is_empty₁₈_fn, negate₁₃_fn, pick₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_lists

/-- `at_least_two` meets its contract: every call of `at_least_two` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem at_least_two₂₅_correct : at_least_two₂₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [at_least_two₂₅_fn, is_empty₁₈_fn, negate₁₃_fn, pick₁₀_fn]) (.cons (.cons (.cons (.cons .nil pick₁₀_body) negate₁₃_body) is_empty₁₈_body) at_least_two₂₅_body) (by simp)

/-- The proof obligation of the top-level expression `(((((pick (negate false)) 1) 2) + (at_least_two (3 :: (4 :: [])))) + (if (is_empty []) then 1 else 0))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [at_least_two₂₅_fn, is_empty₁₈_fn, negate₁₃_fn, pick₁₀_fn] (.binop .add (.binop .add (.app (.app (.app (.var ⟨10, "pick"⟩) (.app (.var ⟨13, "negate"⟩) (.bool false))) (.int 1)) (.int 2)) (.app (.var ⟨25, "at_least_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.ite (.app (.var ⟨18, "is_empty"⟩) .nil) (.int 1) (.int 0))) (fun _ _ => True) [(⟨25, "at_least_two"⟩, at_least_two₂₅_fn.clos), (⟨18, "is_empty"⟩, is_empty₁₈_fn.clos), (⟨13, "negate"⟩, negate₁₃_fn.clos), (⟨10, "pick"⟩, pick₁₀_fn.clos)] μ := by
  simp [at_least_two₂₅_fn, is_empty₁₈_fn, negate₁₃_fn, pick₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(((((pick (negate false)) 1) 2) + (at_least_two (3 :: (4 :: [])))) + (if (is_empty []) then 1 else 0))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.binop .add (.binop .add (.app (.app (.app (.var ⟨10, "pick"⟩) (.app (.var ⟨13, "negate"⟩) (.bool false))) (.int 1)) (.int 2)) (.app (.var ⟨25, "at_least_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.ite (.app (.var ⟨18, "is_empty"⟩) .nil) (.int 1) (.int 0))) (fun _ _ => True) [(⟨25, "at_least_two"⟩, at_least_two₂₅_fn.clos), (⟨18, "is_empty"⟩, is_empty₁₈_fn.clos), (⟨13, "negate"⟩, negate₁₃_fn.clos), (⟨10, "pick"⟩, pick₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [at_least_two₂₅_fn, is_empty₁₈_fn, negate₁₃_fn, pick₁₀_fn]) (.cons (.cons (.cons (.cons .nil pick₁₀_body) negate₁₃_body) is_empty₁₈_body) at_least_two₂₅_body) (top1_wp μ)
