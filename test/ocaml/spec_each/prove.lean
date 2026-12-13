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
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ ((-4611686018427387904) ≤ x₆) ∧ (x₆ ≤ 4611686018427387903) ∧ ((0 ≤ x₆) ∧ (x₆ ≤ 1000))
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

/-- `let double x = ...`, without a contract: it gets the empty contract. Its proof
    says that `double` doesn't fail on integers. -/
def double₁₂_fn : RecFun where
  name := ⟨12, "double"⟩
  recursive := false
  x := ⟨10, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨10, "x"⟩) (.var ⟨10, "x"⟩)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨8, "inc"⟩, inc₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₀ : Int), arg0 = .int x₁₀ ∧ ((-4611686018427387904) ≤ x₁₀) ∧ (x₁₀ ≤ 4611686018427387903)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₀ : Int) (result₅ : Int), arg0 = .int x₁₀ ∧ res = .int result₅ ∧ ((-4611686018427387904) ≤ result₅) ∧ (result₅ ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₁₂_body : double₁₂_fn.BodyOk .none [double₁₂_fn, inc₈_fn] := by
  intro va μ ⟨x₁₀, hva, hpre⟩
  subst hva
  simp [double₁₂_fn, inc₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₁₂_correct : double₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₁₂_fn, inc₈_fn]) (.cons (.cons .nil inc₈_body) double₁₂_body) (by simp)

/-- `let quad x = ...`, with its contract. -/
def quad₁₄_fn : RecFun where
  name := ⟨14, "quad"⟩
  recursive := false
  x := ⟨13, "x"⟩
  body := (.app (.var ⟨12, "double"⟩) (.app (.var ⟨12, "double"⟩) (.app (.var ⟨8, "inc"⟩) (.var ⟨13, "x"⟩))))
  ρ := [(⟨12, "double"⟩, double₁₂_fn.clos), (⟨8, "inc"⟩, inc₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₃ : Int), arg0 = .int x₁₃ ∧ ((-4611686018427387904) ≤ x₁₃) ∧ (x₁₃ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₃) ∧ (x₁₃ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₃ : Int) (r₁₅ : Int), arg0 = .int x₁₃ ∧ res = .int r₁₅ ∧ ((-4611686018427387904) ≤ r₁₅) ∧ (r₁₅ ≤ 4611686018427387903) ∧ (r₁₅ ≥ 4)
      | _, _, _, _ => False }

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₁₄_body : quad₁₄_fn.BodyOk .none [quad₁₄_fn, double₁₂_fn, inc₈_fn] := by
  intro va μ ⟨x₁₃, hva, hpre⟩
  subst hva
  simp [quad₁₄_fn, double₁₂_fn, inc₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₁₄_correct : quad₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₁₄_fn, double₁₂_fn, inc₈_fn]) (.cons (.cons (.cons .nil inc₈_body) double₁₂_body) quad₁₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (quad 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [quad₁₄_fn, double₁₂_fn, inc₈_fn] (.letin ⟨16, "_"⟩ (.app (.var ⟨14, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨14, "quad"⟩, quad₁₄_fn.clos), (⟨12, "double"⟩, double₁₂_fn.clos), (⟨8, "inc"⟩, inc₈_fn.clos)] μ := by
  simp [quad₁₄_fn, double₁₂_fn, inc₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (quad 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨16, "_"⟩ (.app (.var ⟨14, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨14, "quad"⟩, quad₁₄_fn.clos), (⟨12, "double"⟩, double₁₂_fn.clos), (⟨8, "inc"⟩, inc₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [quad₁₄_fn, double₁₂_fn, inc₈_fn]) (.cons (.cons (.cons .nil inc₈_body) double₁₂_body) quad₁₄_body) (top1_wp μ)
