import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let pick b x y = ...`, with its contract. -/
def pick₁₁_fn : RecFun where
  name := ⟨11, "pick"⟩
  recursive := false
  x := ⟨8, "b"⟩
  rest := [⟨9, "x"⟩, ⟨10, "y"⟩]
  body := (.ite (.var ⟨8, "b"⟩) (.var ⟨9, "x"⟩) (.var ⟨10, "y"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (b₈ : Bool) (x₉ : Int) (y₁₀ : Int), arg0 = .bool b₈ ∧ arg1 = .int x₉ ∧ arg2 = .int y₁₀ ∧ ((b₈ = true) ∨ (x₉ = y₁₀))
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (b₈ : Bool) (x₉ : Int) (y₁₀ : Int) (r₁₂ : Int), arg0 = .bool b₈ ∧ arg1 = .int x₉ ∧ arg2 = .int y₁₀ ∧ res = .int r₁₂ ∧ (r₁₂ = x₉)
      | _, _, _, _ => False }

/-- The proof obligation of `pick`. If the proof fails, write one by hand. -/
theorem pick₁₁_body : pick₁₁_fn.BodyOk .none [pick₁₁_fn] := by
  intro va0 va1 va2 μ ⟨b₈, x₉, y₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  cases b₈
  all_goals simp [pick₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_omega

/-- `pick` meets its contract: every call of `pick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pick₁₁_correct : pick₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [pick₁₁_fn]) (.cons .nil pick₁₁_body) (by simp)

/-- `let negate b = ...`, with its contract. -/
def negate₁₄_fn : RecFun where
  name := ⟨14, "negate"⟩
  recursive := false
  x := ⟨13, "b"⟩
  body := (.ite (.var ⟨13, "b"⟩) (.bool false) (.bool true))
  ρ := [(⟨11, "pick"⟩, pick₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (b₁₃ : Bool), arg0 = .bool b₁₃ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (b₁₃ : Bool) (r₁₅ : Bool), arg0 = .bool b₁₃ ∧ res = .bool r₁₅ ∧ ((r₁₅ = true) ↔ (¬ (b₁₃ = true)))
      | _, _, _, _ => False }

/-- The proof obligation of `negate`. If the proof fails, write one by hand. -/
theorem negate₁₄_body : negate₁₄_fn.BodyOk .none [negate₁₄_fn, pick₁₁_fn] := by
  intro va μ ⟨b₁₃, hva, hpre⟩
  subst hva
  cases b₁₃
  all_goals simp [negate₁₄_fn, pick₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_omega

/-- `negate` meets its contract: every call of `negate` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem negate₁₄_correct : negate₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [negate₁₄_fn, pick₁₁_fn]) (.cons (.cons .nil pick₁₁_body) negate₁₄_body) (by simp)

/-- `let is_empty l = ...`, with its contract. -/
def is_empty₁₉_fn : RecFun where
  name := ⟨19, "is_empty"⟩
  recursive := false
  x := ⟨16, "l"⟩
  body := (.matchList (.var ⟨16, "l"⟩) (.bool true) ⟨17, "_"⟩ ⟨18, "_"⟩ (.bool false))
  ρ := [(⟨14, "negate"⟩, negate₁₄_fn.clos), (⟨11, "pick"⟩, pick₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₆ : Diva.Value), arg0 = l₁₆ ∧ l₁₆.isProperList = true ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₆ : Diva.Value) (r₂₀ : Bool), arg0 = l₁₆ ∧ l₁₆.isProperList = true ∧ res = .bool r₂₀ ∧ ((r₂₀ = true) ↔ ((Diva.Value.length l₁₆) = 0))
      | _, _, _, _ => False }

/-- The proof obligation of `is_empty`. If the proof fails, write one by hand. -/
theorem is_empty₁₉_body : is_empty₁₉_fn.BodyOk .none [is_empty₁₉_fn, negate₁₄_fn, pick₁₁_fn] := by
  intro va μ ⟨l₁₆, hva, hpre⟩
  subst hva
  cases va
  all_goals simp [is_empty₁₉_fn, negate₁₄_fn, pick₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_lists

/-- `is_empty` meets its contract: every call of `is_empty` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem is_empty₁₉_correct : is_empty₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [is_empty₁₉_fn, negate₁₄_fn, pick₁₁_fn]) (.cons (.cons (.cons .nil pick₁₁_body) negate₁₄_body) is_empty₁₉_body) (by simp)

/-- `let at_least_two l = ...`, with its contract. -/
def at_least_two₂₆_fn : RecFun where
  name := ⟨26, "at_least_two"⟩
  recursive := false
  x := ⟨21, "l"⟩
  body := (.matchList (.var ⟨21, "l"⟩) (.int 0) ⟨22, "_"⟩ ⟨23, "t"⟩ (.matchList (.var ⟨23, "t"⟩) (.int 1) ⟨24, "_"⟩ ⟨25, "_"⟩ (.int 2)))
  ρ := [(⟨19, "is_empty"⟩, is_empty₁₉_fn.clos), (⟨14, "negate"⟩, negate₁₄_fn.clos), (⟨11, "pick"⟩, pick₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₂₁ : Diva.Value), arg0 = l₂₁ ∧ l₂₁.isProperList = true ∧ ((Diva.Value.length l₂₁) ≥ 2)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₂₁ : Diva.Value) (r₂₇ : Int), arg0 = l₂₁ ∧ l₂₁.isProperList = true ∧ res = .int r₂₇ ∧ (r₂₇ = 2)
      | _, _, _, _ => False }

/-- The proof obligation of `at_least_two`. If the proof fails, write one by hand. -/
theorem at_least_two₂₆_body : at_least_two₂₆_fn.BodyOk .none [at_least_two₂₆_fn, is_empty₁₉_fn, negate₁₄_fn, pick₁₁_fn] := by
  intro va μ ⟨l₂₁, hva, hpre⟩
  subst hva
  cases va
  all_goals simp [at_least_two₂₆_fn, is_empty₁₉_fn, negate₁₄_fn, pick₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_lists

/-- `at_least_two` meets its contract: every call of `at_least_two` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem at_least_two₂₆_correct : at_least_two₂₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [at_least_two₂₆_fn, is_empty₁₉_fn, negate₁₄_fn, pick₁₁_fn]) (.cons (.cons (.cons (.cons .nil pick₁₁_body) negate₁₄_body) is_empty₁₉_body) at_least_two₂₆_body) (by simp)

/-- The proof obligation of the top-level expression `(((((pick (negate false)) 1) 2) + (at_least_two (3 :: (4 :: [])))) + (if (is_empty []) then 1 else 0))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [at_least_two₂₆_fn, is_empty₁₉_fn, negate₁₄_fn, pick₁₁_fn] (.binop .add (.binop .add (.app (.app (.app (.var ⟨11, "pick"⟩) (.app (.var ⟨14, "negate"⟩) (.bool false))) (.int 1)) (.int 2)) (.app (.var ⟨26, "at_least_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.ite (.app (.var ⟨19, "is_empty"⟩) .nil) (.int 1) (.int 0))) (fun _ _ => True) [(⟨26, "at_least_two"⟩, at_least_two₂₆_fn.clos), (⟨19, "is_empty"⟩, is_empty₁₉_fn.clos), (⟨14, "negate"⟩, negate₁₄_fn.clos), (⟨11, "pick"⟩, pick₁₁_fn.clos)] μ := by
  simp [at_least_two₂₆_fn, is_empty₁₉_fn, negate₁₄_fn, pick₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(((((pick (negate false)) 1) 2) + (at_least_two (3 :: (4 :: [])))) + (if (is_empty []) then 1 else 0))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.binop .add (.binop .add (.app (.app (.app (.var ⟨11, "pick"⟩) (.app (.var ⟨14, "negate"⟩) (.bool false))) (.int 1)) (.int 2)) (.app (.var ⟨26, "at_least_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.ite (.app (.var ⟨19, "is_empty"⟩) .nil) (.int 1) (.int 0))) (fun _ _ => True) [(⟨26, "at_least_two"⟩, at_least_two₂₆_fn.clos), (⟨19, "is_empty"⟩, is_empty₁₉_fn.clos), (⟨14, "negate"⟩, negate₁₄_fn.clos), (⟨11, "pick"⟩, pick₁₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [at_least_two₂₆_fn, is_empty₁₉_fn, negate₁₄_fn, pick₁₁_fn]) (.cons (.cons (.cons (.cons .nil pick₁₁_body) negate₁₄_body) is_empty₁₉_body) at_least_two₂₆_body) (top1_wp μ)
