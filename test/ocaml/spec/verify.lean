import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let double x = ...`, with its contract. -/
def double₉_fn : RecFun where
  name := ⟨9, "double"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "x"⟩) (.var ⟨7, "x"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ ((-4611686018427387904) ≤ x₇) ∧ (x₇ ≤ 4611686018427387903) ∧ ((0 ≤ x₇) ∧ (x₇ ≤ 2000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (r₁₀ : Int), arg0 = .int x₇ ∧ res = .int r₁₀ ∧ ((-4611686018427387904) ≤ r₁₀) ∧ (r₁₀ ≤ 4611686018427387903) ∧ (r₁₀ = (x₇ + x₇))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₉_body : double₉_fn.BodyOk .none [double₉_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [double₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₉_correct : double₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₉_fn]) (.cons .nil double₉_body) (by simp)

/-- `let quad x = ...`, with its contract. -/
def quad₁₂_fn : RecFun where
  name := ⟨12, "quad"⟩
  recursive := false
  x := ⟨11, "x"⟩
  body := (.app (.var ⟨9, "double"⟩) (.app (.var ⟨9, "double"⟩) (.var ⟨11, "x"⟩)))
  ρ := [(⟨9, "double"⟩, double₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₁ : Int), arg0 = .int x₁₁ ∧ ((-4611686018427387904) ≤ x₁₁) ∧ (x₁₁ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₁) ∧ (x₁₁ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₁ : Int) (r₁₃ : Int), arg0 = .int x₁₁ ∧ res = .int r₁₃ ∧ ((-4611686018427387904) ≤ r₁₃) ∧ (r₁₃ ≤ 4611686018427387903) ∧ (r₁₃ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₁₂_body : quad₁₂_fn.BodyOk .none [quad₁₂_fn, double₉_fn] := by
  intro va μ ⟨x₁₁, hva, hpre⟩
  subst hva
  simp [quad₁₂_fn, double₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₁₂_correct : quad₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₁₂_fn, double₉_fn]) (.cons (.cons .nil double₉_body) quad₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (quad 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [quad₁₂_fn, double₉_fn] (.letin ⟨14, "_"⟩ (.app (.var ⟨12, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨12, "quad"⟩, quad₁₂_fn.clos), (⟨9, "double"⟩, double₉_fn.clos)] μ := by
  simp [quad₁₂_fn, double₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (quad 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨14, "_"⟩ (.app (.var ⟨12, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨12, "quad"⟩, quad₁₂_fn.clos), (⟨9, "double"⟩, double₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [quad₁₂_fn, double₉_fn]) (.cons (.cons .nil double₉_body) quad₁₂_body) (top1_wp μ)
