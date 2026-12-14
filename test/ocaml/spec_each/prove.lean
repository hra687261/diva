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
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ ((-4611686018427387904) ≤ x₇) ∧ (x₇ ≤ 4611686018427387903) ∧ ((0 ≤ x₇) ∧ (x₇ ≤ 1000))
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

/-- `let double x = ...`, without a contract: it gets the empty contract. Its proof
    says that `double` doesn't fail on integers. -/
def double₁₃_fn : RecFun where
  name := ⟨13, "double"⟩
  recursive := false
  x := ⟨11, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨11, "x"⟩) (.var ⟨11, "x"⟩)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨9, "inc"⟩, inc₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₁ : Int), arg0 = .int x₁₁ ∧ ((-4611686018427387904) ≤ x₁₁) ∧ (x₁₁ ≤ 4611686018427387903)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₁ : Int) (result₅ : Int), arg0 = .int x₁₁ ∧ res = .int result₅ ∧ ((-4611686018427387904) ≤ result₅) ∧ (result₅ ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₁₃_body : double₁₃_fn.BodyOk .none [double₁₃_fn, inc₉_fn] := by
  intro va μ ⟨x₁₁, hva, hpre⟩
  subst hva
  simp [double₁₃_fn, inc₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₁₃_correct : double₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₁₃_fn, inc₉_fn]) (.cons (.cons .nil inc₉_body) double₁₃_body) (by simp)

/-- `let quad x = ...`, with its contract. -/
def quad₁₅_fn : RecFun where
  name := ⟨15, "quad"⟩
  recursive := false
  x := ⟨14, "x"⟩
  body := (.app (.var ⟨13, "double"⟩) (.app (.var ⟨13, "double"⟩) (.app (.var ⟨9, "inc"⟩) (.var ⟨14, "x"⟩))))
  ρ := [(⟨13, "double"⟩, double₁₃_fn.clos), (⟨9, "inc"⟩, inc₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₄ : Int), arg0 = .int x₁₄ ∧ ((-4611686018427387904) ≤ x₁₄) ∧ (x₁₄ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₄) ∧ (x₁₄ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₄ : Int) (r₁₆ : Int), arg0 = .int x₁₄ ∧ res = .int r₁₆ ∧ ((-4611686018427387904) ≤ r₁₆) ∧ (r₁₆ ≤ 4611686018427387903) ∧ (r₁₆ ≥ 4)
      | _, _, _, _ => False }

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₁₅_body : quad₁₅_fn.BodyOk .none [quad₁₅_fn, double₁₃_fn, inc₉_fn] := by
  intro va μ ⟨x₁₄, hva, hpre⟩
  subst hva
  simp [quad₁₅_fn, double₁₃_fn, inc₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₁₅_correct : quad₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₁₅_fn, double₁₃_fn, inc₉_fn]) (.cons (.cons (.cons .nil inc₉_body) double₁₃_body) quad₁₅_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (quad 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [quad₁₅_fn, double₁₃_fn, inc₉_fn] (.letin ⟨17, "_"⟩ (.app (.var ⟨15, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨15, "quad"⟩, quad₁₅_fn.clos), (⟨13, "double"⟩, double₁₃_fn.clos), (⟨9, "inc"⟩, inc₉_fn.clos)] μ := by
  simp [quad₁₅_fn, double₁₃_fn, inc₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (quad 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨17, "_"⟩ (.app (.var ⟨15, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨15, "quad"⟩, quad₁₅_fn.clos), (⟨13, "double"⟩, double₁₃_fn.clos), (⟨9, "inc"⟩, inc₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [quad₁₅_fn, double₁₃_fn, inc₉_fn]) (.cons (.cons (.cons .nil inc₉_body) double₁₃_body) quad₁₅_body) (top1_wp μ)
