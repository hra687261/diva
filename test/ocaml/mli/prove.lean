import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let inc x = ...`, with its contract. -/
def inc₈_fn : RecFun where
  name := ⟨8, "inc"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "x"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ ((-4611686018427387904) ≤ x₆) ∧ (x₆ ≤ 4611686018427387903) ∧ ((0 ≤ x₆) ∧ (x₆ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (r₉ : Int), arg0 = .int x₆ ∧ res = .int r₉ ∧ ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ = (x₆ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `inc`. If the proof fails, write one by hand. -/
theorem inc₈_body : inc₈_fn.BodyOk .none [inc₈_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [inc₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `inc` meets its contract: every call of `inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inc₈_correct : inc₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inc₈_fn]) (.cons .nil inc₈_body) (by simp)

/-- `let twice x = ...`, with its contract. -/
def twice₁₁_fn : RecFun where
  name := ⟨11, "twice"⟩
  recursive := false
  x := ⟨10, "x"⟩
  body := (.app (.var ⟨8, "inc"⟩) (.app (.var ⟨8, "inc"⟩) (.var ⟨10, "x"⟩)))
  ρ := [(⟨8, "inc"⟩, inc₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₀ : Int), arg0 = .int x₁₀ ∧ ((-4611686018427387904) ≤ x₁₀) ∧ (x₁₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₀) ∧ (x₁₀ < 50))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₀ : Int) (r₁₂ : Int), arg0 = .int x₁₀ ∧ res = .int r₁₂ ∧ ((-4611686018427387904) ≤ r₁₂) ∧ (r₁₂ ≤ 4611686018427387903) ∧ (r₁₂ = (x₁₀ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₁_body : twice₁₁_fn.BodyOk .none [twice₁₁_fn, inc₈_fn] := by
  intro va μ ⟨x₁₀, hva, hpre⟩
  subst hva
  simp [twice₁₁_fn, inc₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₁_correct : twice₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₁₁_fn, inc₈_fn]) (.cons (.cons .nil inc₈_body) twice₁₁_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (twice 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [twice₁₁_fn, inc₈_fn] (.letin ⟨13, "_"⟩ (.app (.var ⟨11, "twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨11, "twice"⟩, twice₁₁_fn.clos), (⟨8, "inc"⟩, inc₈_fn.clos)] μ := by
  simp [twice₁₁_fn, inc₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (twice 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨13, "_"⟩ (.app (.var ⟨11, "twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨11, "twice"⟩, twice₁₁_fn.clos), (⟨8, "inc"⟩, inc₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [twice₁₁_fn, inc₈_fn]) (.cons (.cons .nil inc₈_body) twice₁₁_body) (top1_wp μ)
