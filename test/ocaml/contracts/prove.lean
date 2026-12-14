import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let both a b = ...`, with its contract. -/
def both₂_fn : RecFun where
  name := ⟨2, "both"⟩
  recursive := false
  x := ⟨0, "a"⟩
  rest := [⟨1, "b"⟩]
  body := (.ite (.var ⟨0, "a"⟩) (.var ⟨1, "b"⟩) (.bool false))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₀ : Bool) (b₁ : Bool), arg0 = .bool a₀ ∧ arg1 = .bool b₁ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₀ : Bool) (b₁ : Bool) (r₃ : Bool), arg0 = .bool a₀ ∧ arg1 = .bool b₁ ∧ res = .bool r₃ ∧ ((r₃ = true) ↔ ((a₀ = true) ∧ (b₁ = true)))
      | _, _, _, _ => False }

/-- The proof obligation of `both`. If the proof fails, write one by hand. -/
theorem both₂_body : both₂_fn.BodyOk .none [both₂_fn] := by
  intro va0 va1 μ ⟨a₀, b₁, hva0, hva1, hpre⟩
  subst hva0 hva1
  cases a₀
  cases b₁
  all_goals simp [both₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_omega

/-- `both` meets its contract: every call of `both` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem both₂_correct : both₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [both₂_fn]) (.cons .nil both₂_body) (by simp)

/-- `let rec length l = ...`, with its contract. -/
def length₄_fn : RecFun where
  name := ⟨4, "length"⟩
  recursive := true
  x := ⟨5, "l"⟩
  body := (.matchList (.var ⟨5, "l"⟩) (.int 0) ⟨6, "_"⟩ ⟨7, "t"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨4, "length"⟩) (.var ⟨7, "t"⟩))) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨2, "both"⟩, both₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₅ : Diva.Value), arg0 = l₅ ∧ l₅.isProperList = true ∧ ((Diva.Value.length l₅) ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₅ : Diva.Value) (r₉ : Int), arg0 = l₅ ∧ l₅.isProperList = true ∧ res = .int r₉ ∧ ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ = (Diva.Value.length l₅))
      | _, _, _, _ => False }

/-- The proof obligation of `length`. If the proof fails, write one by hand. -/
theorem length₄_body : length₄_fn.BodyOk .none [length₄_fn, both₂_fn] := by
  intro va μ ⟨l₅, hva, hpre⟩
  subst hva
  cases va
  all_goals simp [length₄_fn, both₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_lists

/-- `length` meets its contract: every call of `length` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem length₄_correct : length₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [length₄_fn, both₂_fn]) (.cons (.cons .nil both₂_body) length₄_body) (by simp)

/-- `let has_two l = ...`, with its contract. -/
def has_two₁₅_fn : RecFun where
  name := ⟨15, "has_two"⟩
  recursive := false
  x := ⟨10, "l"⟩
  body := (.matchList (.var ⟨10, "l"⟩) (.bool false) ⟨11, "_"⟩ ⟨12, "%t1"⟩ (.matchList (.var ⟨12, "%t1"⟩) (.bool false) ⟨13, "_"⟩ ⟨14, "_"⟩ (.bool true)))
  ρ := [(⟨4, "length"⟩, length₄_fn.clos), (⟨2, "both"⟩, both₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₀ : Diva.Value), arg0 = l₁₀ ∧ l₁₀.isProperList = true ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₀ : Diva.Value) (r₁₆ : Bool), arg0 = l₁₀ ∧ l₁₀.isProperList = true ∧ res = .bool r₁₆ ∧ ((r₁₆ = true) ↔ ((Diva.Value.length l₁₀) ≥ 2))
      | _, _, _, _ => False }

/-- The proof obligation of `has_two`. If the proof fails, write one by hand. -/
theorem has_two₁₅_body : has_two₁₅_fn.BodyOk .none [has_two₁₅_fn, length₄_fn, both₂_fn] := by
  intro va μ ⟨l₁₀, hva, hpre⟩
  subst hva
  cases va
  all_goals simp [has_two₁₅_fn, length₄_fn, both₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at *
  all_goals split_lists

/-- `has_two` meets its contract: every call of `has_two` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem has_two₁₅_correct : has_two₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [has_two₁₅_fn, length₄_fn, both₂_fn]) (.cons (.cons (.cons .nil both₂_body) length₄_body) has_two₁₅_body) (by simp)

/-- The proof obligation of the top-level expression `(if ((both true) (has_two (3 :: (4 :: [])))) then (let _ = (length (1 :: (2 :: []))) in ()) else ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [has_two₁₅_fn, length₄_fn, both₂_fn] (.ite (.app (.app (.var ⟨2, "both"⟩) (.bool true)) (.app (.var ⟨15, "has_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.letin ⟨17, "_"⟩ (.app (.var ⟨4, "length"⟩) (.cons (.int 1) (.cons (.int 2) .nil))) .unit) .unit) (fun _ _ => True) [(⟨15, "has_two"⟩, has_two₁₅_fn.clos), (⟨4, "length"⟩, length₄_fn.clos), (⟨2, "both"⟩, both₂_fn.clos)] μ := by
  simp [has_two₁₅_fn, length₄_fn, both₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(if ((both true) (has_two (3 :: (4 :: [])))) then (let _ = (length (1 :: (2 :: []))) in ()) else ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.ite (.app (.app (.var ⟨2, "both"⟩) (.bool true)) (.app (.var ⟨15, "has_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.letin ⟨17, "_"⟩ (.app (.var ⟨4, "length"⟩) (.cons (.int 1) (.cons (.int 2) .nil))) .unit) .unit) (fun _ _ => True) [(⟨15, "has_two"⟩, has_two₁₅_fn.clos), (⟨4, "length"⟩, length₄_fn.clos), (⟨2, "both"⟩, both₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [has_two₁₅_fn, length₄_fn, both₂_fn]) (.cons (.cons (.cons .nil both₂_body) length₄_body) has_two₁₅_body) (top1_wp μ)
