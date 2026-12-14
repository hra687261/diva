import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let inc x = ...`, with its contract. -/
def inc₉_fn : RecFun where
  name := ⟨9, "inc"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "x"⟩) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ ((-4611686018427387904) ≤ x₇) ∧ (x₇ ≤ 4611686018427387903) ∧ ((0 ≤ x₇) ∧ (x₇ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (r₁₀ : Int), arg0 = .int x₇ ∧ res = .int r₁₀ ∧ ((-4611686018427387904) ≤ r₁₀) ∧ (r₁₀ ≤ 4611686018427387903) ∧ (r₁₀ = (x₇ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `inc`. If the proof fails, write one by hand. -/
theorem inc₉_body : inc₉_fn.BodyOk .none [inc₉_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [inc₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `inc` meets its contract: every call of `inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inc₉_correct : inc₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inc₉_fn]) (.cons .nil inc₉_body) (by simp)

/-- `let twice x = ...`, with its contract. -/
def twice₁₂_fn : RecFun where
  name := ⟨12, "twice"⟩
  recursive := false
  x := ⟨11, "x"⟩
  body := (.app (.var ⟨9, "inc"⟩) (.app (.var ⟨9, "inc"⟩) (.var ⟨11, "x"⟩)))
  ρ := [(⟨9, "inc"⟩, inc₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₁ : Int), arg0 = .int x₁₁ ∧ ((-4611686018427387904) ≤ x₁₁) ∧ (x₁₁ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₁) ∧ (x₁₁ < 50))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₁ : Int) (r₁₃ : Int), arg0 = .int x₁₁ ∧ res = .int r₁₃ ∧ ((-4611686018427387904) ≤ r₁₃) ∧ (r₁₃ ≤ 4611686018427387903) ∧ (r₁₃ = (x₁₁ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₂_body : twice₁₂_fn.BodyOk .none [twice₁₂_fn, inc₉_fn] := by
  intro va μ ⟨x₁₁, hva, hpre⟩
  subst hva
  simp [twice₁₂_fn, inc₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₂_correct : twice₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₁₂_fn, inc₉_fn]) (.cons (.cons .nil inc₉_body) twice₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (twice 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [twice₁₂_fn, inc₉_fn] (.letin ⟨14, "_"⟩ (.app (.var ⟨12, "twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨12, "twice"⟩, twice₁₂_fn.clos), (⟨9, "inc"⟩, inc₉_fn.clos)] μ := by
  simp [twice₁₂_fn, inc₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (twice 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨14, "_"⟩ (.app (.var ⟨12, "twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨12, "twice"⟩, twice₁₂_fn.clos), (⟨9, "inc"⟩, inc₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [twice₁₂_fn, inc₉_fn]) (.cons (.cons .nil inc₉_body) twice₁₂_body) (top1_wp μ)
