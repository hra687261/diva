import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let inc x = ...`, with its contract. -/
def inc₁₀_fn : RecFun where
  name := ⟨10, "inc"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ ((-4611686018427387904) ≤ x₈) ∧ (x₈ ≤ 4611686018427387903) ∧ ((0 ≤ x₈) ∧ (x₈ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (r₁₁ : Int), arg0 = .int x₈ ∧ res = .int r₁₁ ∧ ((-4611686018427387904) ≤ r₁₁) ∧ (r₁₁ ≤ 4611686018427387903) ∧ (r₁₁ = (x₈ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `inc`. If the proof fails, write one by hand. -/
theorem inc₁₀_body : inc₁₀_fn.BodyOk .none [inc₁₀_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [inc₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `inc` meets its contract: every call of `inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inc₁₀_correct : inc₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inc₁₀_fn]) (.cons .nil inc₁₀_body) (by simp)

/-- `let twice x = ...`, with its contract. -/
def twice₁₃_fn : RecFun where
  name := ⟨13, "twice"⟩
  recursive := false
  x := ⟨12, "x"⟩
  body := (.app (.var ⟨10, "inc"⟩) (.app (.var ⟨10, "inc"⟩) (.var ⟨12, "x"⟩)))
  ρ := [(⟨10, "inc"⟩, inc₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₂ : Int), arg0 = .int x₁₂ ∧ ((-4611686018427387904) ≤ x₁₂) ∧ (x₁₂ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₂) ∧ (x₁₂ < 50))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₂ : Int) (r₁₄ : Int), arg0 = .int x₁₂ ∧ res = .int r₁₄ ∧ ((-4611686018427387904) ≤ r₁₄) ∧ (r₁₄ ≤ 4611686018427387903) ∧ (r₁₄ = (x₁₂ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₃_body : twice₁₃_fn.BodyOk .none [twice₁₃_fn, inc₁₀_fn] := by
  intro va μ ⟨x₁₂, hva, hpre⟩
  subst hva
  simp [twice₁₃_fn, inc₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₃_correct : twice₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₁₃_fn, inc₁₀_fn]) (.cons (.cons .nil inc₁₀_body) twice₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (twice 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [twice₁₃_fn, inc₁₀_fn] (.letin ⟨15, "_"⟩ (.app (.var ⟨13, "twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨13, "twice"⟩, twice₁₃_fn.clos), (⟨10, "inc"⟩, inc₁₀_fn.clos)] μ := by
  simp [twice₁₃_fn, inc₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (twice 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨15, "_"⟩ (.app (.var ⟨13, "twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨13, "twice"⟩, twice₁₃_fn.clos), (⟨10, "inc"⟩, inc₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [twice₁₃_fn, inc₁₀_fn]) (.cons (.cons .nil inc₁₀_body) twice₁₃_body) (top1_wp μ)
