import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let half x = ...`, without a contract: it gets the empty contract. Its proof
    says that `half` doesn't fail on integers. -/
def half₇_fn : RecFun where
  name := ⟨7, "half"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.binop .div (.var ⟨6, "x"⟩) (.int 2))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (result₅ : Int), arg0 = .int x₆ ∧ res = .int result₅ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `half`. If the proof fails, write one by hand. -/
theorem half₇_body : half₇_fn.BodyOk .none [half₇_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [half₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `half` meets its contract: every call of `half` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem half₇_correct : half₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [half₇_fn]) (.cons .nil half₇_body) (by simp)

/-- `let inv x = ...`, without a contract: it gets the empty contract. Its proof
    says that `inv` doesn't fail on integers. -/
def inv₉_fn : RecFun where
  name := ⟨9, "inv"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.binop .div (.int 100) (.var ⟨8, "x"⟩))
  ρ := [(⟨7, "half"⟩, half₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (result₅ : Int), arg0 = .int x₈ ∧ res = .int result₅ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₉_body : inv₉_fn.BodyOk .none [inv₉_fn, half₇_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [inv₉_fn, half₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₉_correct : inv₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₉_fn, half₇_fn]) (.cons (.cons .nil half₇_body) inv₉_body) (by simp)

/-- `unused`, which has no contract. -/
def unused₁₁_val : Value := .clos [] ⟨10, "x"⟩ (.binop .div (.int 1) (.int 0)) [(⟨9, "inv"⟩, inv₉_fn.clos), (⟨7, "half"⟩, half₇_fn.clos)]

/-- `let f x = ...`, with its contract. -/
def f₁₃_fn : RecFun where
  name := ⟨13, "f"⟩
  recursive := false
  x := ⟨12, "x"⟩
  body := (.binop .add (.app (.var ⟨7, "half"⟩) (.var ⟨12, "x"⟩)) (.app (.var ⟨9, "inv"⟩) (.var ⟨12, "x"⟩)))
  ρ := [(⟨11, "unused"⟩, unused₁₁_val), (⟨9, "inv"⟩, inv₉_fn.clos), (⟨7, "half"⟩, half₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₂ : Int), arg0 = .int x₁₂ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₂ : Int) (r₁₄ : Int), arg0 = .int x₁₂ ∧ res = .int r₁₄ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₁₃_body : f₁₃_fn.BodyOk .none [f₁₃_fn, inv₉_fn, half₇_fn] := by
  intro va μ ⟨x₁₂, hva, hpre⟩
  subst hva
  simp [f₁₃_fn, unused₁₁_val, inv₉_fn, half₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₁₃_correct : f₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₁₃_fn, inv₉_fn, half₇_fn]) (.cons (.cons (.cons .nil half₇_body) inv₉_body) f₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(f 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [f₁₃_fn, inv₉_fn, half₇_fn] (.app (.var ⟨13, "f"⟩) (.int 3)) (fun _ _ => True) [(⟨13, "f"⟩, f₁₃_fn.clos), (⟨11, "unused"⟩, unused₁₁_val), (⟨9, "inv"⟩, inv₉_fn.clos), (⟨7, "half"⟩, half₇_fn.clos)] μ := by
  simp [f₁₃_fn, unused₁₁_val, inv₉_fn, half₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(f 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨13, "f"⟩) (.int 3)) (fun _ _ => True) [(⟨13, "f"⟩, f₁₃_fn.clos), (⟨11, "unused"⟩, unused₁₁_val), (⟨9, "inv"⟩, inv₉_fn.clos), (⟨7, "half"⟩, half₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [f₁₃_fn, inv₉_fn, half₇_fn]) (.cons (.cons (.cons .nil half₇_body) inv₉_body) f₁₃_body) (top1_wp μ)
