import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let double x = ...`, with its contract. -/
def double₈_fn : RecFun where
  name := ⟨8, "double"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "x"⟩) (.var ⟨6, "x"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ ((-4611686018427387904) ≤ x₆) ∧ (x₆ ≤ 4611686018427387903) ∧ ((0 ≤ x₆) ∧ (x₆ ≤ 2000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (r₉ : Int), arg0 = .int x₆ ∧ res = .int r₉ ∧ ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ = (x₆ + x₆))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₈_body : double₈_fn.BodyOk .none [double₈_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [double₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₈_correct : double₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₈_fn]) (.cons .nil double₈_body) (by simp)

/-- `let quad x = ...`, with its contract. -/
def quad₁₁_fn : RecFun where
  name := ⟨11, "quad"⟩
  recursive := false
  x := ⟨10, "x"⟩
  body := (.app (.var ⟨8, "double"⟩) (.app (.var ⟨8, "double"⟩) (.var ⟨10, "x"⟩)))
  ρ := [(⟨8, "double"⟩, double₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₀ : Int), arg0 = .int x₁₀ ∧ ((-4611686018427387904) ≤ x₁₀) ∧ (x₁₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₀) ∧ (x₁₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₀ : Int) (r₁₂ : Int), arg0 = .int x₁₀ ∧ res = .int r₁₂ ∧ ((-4611686018427387904) ≤ r₁₂) ∧ (r₁₂ ≤ 4611686018427387903) ∧ (r₁₂ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₁₁_body : quad₁₁_fn.BodyOk .none [quad₁₁_fn, double₈_fn] := by
  intro va μ ⟨x₁₀, hva, hpre⟩
  subst hva
  simp [quad₁₁_fn, double₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₁₁_correct : quad₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₁₁_fn, double₈_fn]) (.cons (.cons .nil double₈_body) quad₁₁_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (quad 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [quad₁₁_fn, double₈_fn] (.letin ⟨13, "_"⟩ (.app (.var ⟨11, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨11, "quad"⟩, quad₁₁_fn.clos), (⟨8, "double"⟩, double₈_fn.clos)] μ := by
  simp [quad₁₁_fn, double₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (quad 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨13, "_"⟩ (.app (.var ⟨11, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨11, "quad"⟩, quad₁₁_fn.clos), (⟨8, "double"⟩, double₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [quad₁₁_fn, double₈_fn]) (.cons (.cons .nil double₈_body) quad₁₁_body) (top1_wp μ)
