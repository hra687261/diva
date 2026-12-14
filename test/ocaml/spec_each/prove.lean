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
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ ((-4611686018427387904) ≤ x₈) ∧ (x₈ ≤ 4611686018427387903) ∧ ((0 ≤ x₈) ∧ (x₈ ≤ 1000))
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

/-- `let double x = ...`, without a contract: it gets the empty contract. Its proof
    says that `double` doesn't fail on integers. -/
def double₁₄_fn : RecFun where
  name := ⟨14, "double"⟩
  recursive := false
  x := ⟨12, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨12, "x"⟩) (.var ⟨12, "x"⟩)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨10, "inc"⟩, inc₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₂ : Int), arg0 = .int x₁₂ ∧ ((-4611686018427387904) ≤ x₁₂) ∧ (x₁₂ ≤ 4611686018427387903)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₂ : Int) (result₅ : Int), arg0 = .int x₁₂ ∧ res = .int result₅ ∧ ((-4611686018427387904) ≤ result₅) ∧ (result₅ ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₁₄_body : double₁₄_fn.BodyOk .none [double₁₄_fn, inc₁₀_fn] := by
  intro va μ ⟨x₁₂, hva, hpre⟩
  subst hva
  simp [double₁₄_fn, inc₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₁₄_correct : double₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₁₄_fn, inc₁₀_fn]) (.cons (.cons .nil inc₁₀_body) double₁₄_body) (by simp)

/-- `let quad x = ...`, with its contract. -/
def quad₁₆_fn : RecFun where
  name := ⟨16, "quad"⟩
  recursive := false
  x := ⟨15, "x"⟩
  body := (.app (.var ⟨14, "double"⟩) (.app (.var ⟨14, "double"⟩) (.app (.var ⟨10, "inc"⟩) (.var ⟨15, "x"⟩))))
  ρ := [(⟨14, "double"⟩, double₁₄_fn.clos), (⟨10, "inc"⟩, inc₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₅ : Int), arg0 = .int x₁₅ ∧ ((-4611686018427387904) ≤ x₁₅) ∧ (x₁₅ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₅) ∧ (x₁₅ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₅ : Int) (r₁₇ : Int), arg0 = .int x₁₅ ∧ res = .int r₁₇ ∧ ((-4611686018427387904) ≤ r₁₇) ∧ (r₁₇ ≤ 4611686018427387903) ∧ (r₁₇ ≥ 4)
      | _, _, _, _ => False }

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₁₆_body : quad₁₆_fn.BodyOk .none [quad₁₆_fn, double₁₄_fn, inc₁₀_fn] := by
  intro va μ ⟨x₁₅, hva, hpre⟩
  subst hva
  simp [quad₁₆_fn, double₁₄_fn, inc₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₁₆_correct : quad₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₁₆_fn, double₁₄_fn, inc₁₀_fn]) (.cons (.cons (.cons .nil inc₁₀_body) double₁₄_body) quad₁₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (quad 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [quad₁₆_fn, double₁₄_fn, inc₁₀_fn] (.letin ⟨18, "_"⟩ (.app (.var ⟨16, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨16, "quad"⟩, quad₁₆_fn.clos), (⟨14, "double"⟩, double₁₄_fn.clos), (⟨10, "inc"⟩, inc₁₀_fn.clos)] μ := by
  simp [quad₁₆_fn, double₁₄_fn, inc₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (quad 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨18, "_"⟩ (.app (.var ⟨16, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨16, "quad"⟩, quad₁₆_fn.clos), (⟨14, "double"⟩, double₁₄_fn.clos), (⟨10, "inc"⟩, inc₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [quad₁₆_fn, double₁₄_fn, inc₁₀_fn]) (.cons (.cons (.cons .nil inc₁₀_body) double₁₄_body) quad₁₆_body) (top1_wp μ)
