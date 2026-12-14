import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let double x = ...`, with its contract. -/
def double₁₀_fn : RecFun where
  name := ⟨10, "double"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ ((-4611686018427387904) ≤ x₈) ∧ (x₈ ≤ 4611686018427387903) ∧ ((0 ≤ x₈) ∧ (x₈ ≤ 2000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (r₁₁ : Int), arg0 = .int x₈ ∧ res = .int r₁₁ ∧ ((-4611686018427387904) ≤ r₁₁) ∧ (r₁₁ ≤ 4611686018427387903) ∧ (r₁₁ = (x₈ + x₈))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₁₀_body : double₁₀_fn.BodyOk .none [double₁₀_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [double₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₁₀_correct : double₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₁₀_fn]) (.cons .nil double₁₀_body) (by simp)

/-- `let quad x = ...`, with its contract. -/
def quad₁₃_fn : RecFun where
  name := ⟨13, "quad"⟩
  recursive := false
  x := ⟨12, "x"⟩
  body := (.app (.var ⟨10, "double"⟩) (.app (.var ⟨10, "double"⟩) (.var ⟨12, "x"⟩)))
  ρ := [(⟨10, "double"⟩, double₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₂ : Int), arg0 = .int x₁₂ ∧ ((-4611686018427387904) ≤ x₁₂) ∧ (x₁₂ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₂) ∧ (x₁₂ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₂ : Int) (r₁₄ : Int), arg0 = .int x₁₂ ∧ res = .int r₁₄ ∧ ((-4611686018427387904) ≤ r₁₄) ∧ (r₁₄ ≤ 4611686018427387903) ∧ (r₁₄ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₁₃_body : quad₁₃_fn.BodyOk .none [quad₁₃_fn, double₁₀_fn] := by
  intro va μ ⟨x₁₂, hva, hpre⟩
  subst hva
  simp [quad₁₃_fn, double₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₁₃_correct : quad₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₁₃_fn, double₁₀_fn]) (.cons (.cons .nil double₁₀_body) quad₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (quad 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [quad₁₃_fn, double₁₀_fn] (.letin ⟨15, "_"⟩ (.app (.var ⟨13, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨13, "quad"⟩, quad₁₃_fn.clos), (⟨10, "double"⟩, double₁₀_fn.clos)] μ := by
  simp [quad₁₃_fn, double₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (quad 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨15, "_"⟩ (.app (.var ⟨13, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨13, "quad"⟩, quad₁₃_fn.clos), (⟨10, "double"⟩, double₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [quad₁₃_fn, double₁₀_fn]) (.cons (.cons .nil double₁₀_body) quad₁₃_body) (top1_wp μ)
