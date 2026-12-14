import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let half x = ...`, without a contract: it gets the empty contract. Its proof
    says that `half` doesn't fail on integers. -/
def half₉_fn : RecFun where
  name := ⟨9, "half"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.binop .div (.var ⟨8, "x"⟩) (.int 2))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (result₅ : Int), arg0 = .int x₈ ∧ res = .int result₅ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `half`. If the proof fails, write one by hand. -/
theorem half₉_body : half₉_fn.BodyOk .none [half₉_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [half₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `half` meets its contract: every call of `half` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem half₉_correct : half₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [half₉_fn]) (.cons .nil half₉_body) (by simp)

/-- `let inv x = ...`, without a contract: it gets the empty contract. Its proof
    says that `inv` doesn't fail on integers. -/
def inv₁₁_fn : RecFun where
  name := ⟨11, "inv"⟩
  recursive := false
  x := ⟨10, "x"⟩
  body := (.binop .div (.int 100) (.var ⟨10, "x"⟩))
  ρ := [(⟨9, "half"⟩, half₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₀ : Int), arg0 = .int x₁₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₀ : Int) (result₅ : Int), arg0 = .int x₁₀ ∧ res = .int result₅ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₁₁_body : inv₁₁_fn.BodyOk .none [inv₁₁_fn, half₉_fn] := by
  intro va μ ⟨x₁₀, hva, hpre⟩
  subst hva
  simp [inv₁₁_fn, half₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₁₁_correct : inv₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₁₁_fn, half₉_fn]) (.cons (.cons .nil half₉_body) inv₁₁_body) (by simp)

/-- `unused`, which has no contract. -/
def unused₁₃_val : Value := .clos [] ⟨12, "x"⟩ (.binop .div (.int 1) (.int 0)) [(⟨11, "inv"⟩, inv₁₁_fn.clos), (⟨9, "half"⟩, half₉_fn.clos)]

/-- `let f x = ...`, with its contract. -/
def f₁₅_fn : RecFun where
  name := ⟨15, "f"⟩
  recursive := false
  x := ⟨14, "x"⟩
  body := (.binop .add (.app (.var ⟨9, "half"⟩) (.var ⟨14, "x"⟩)) (.app (.var ⟨11, "inv"⟩) (.var ⟨14, "x"⟩)))
  ρ := [(⟨13, "unused"⟩, unused₁₃_val), (⟨11, "inv"⟩, inv₁₁_fn.clos), (⟨9, "half"⟩, half₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₄ : Int), arg0 = .int x₁₄ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₄ : Int) (r₁₆ : Int), arg0 = .int x₁₄ ∧ res = .int r₁₆ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₁₅_body : f₁₅_fn.BodyOk .none [f₁₅_fn, inv₁₁_fn, half₉_fn] := by
  intro va μ ⟨x₁₄, hva, hpre⟩
  subst hva
  simp [f₁₅_fn, unused₁₃_val, inv₁₁_fn, half₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₁₅_correct : f₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₁₅_fn, inv₁₁_fn, half₉_fn]) (.cons (.cons (.cons .nil half₉_body) inv₁₁_body) f₁₅_body) (by simp)

/-- The proof obligation of the top-level expression `(f 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [f₁₅_fn, inv₁₁_fn, half₉_fn] (.app (.var ⟨15, "f"⟩) (.int 3)) (fun _ _ => True) [(⟨15, "f"⟩, f₁₅_fn.clos), (⟨13, "unused"⟩, unused₁₃_val), (⟨11, "inv"⟩, inv₁₁_fn.clos), (⟨9, "half"⟩, half₉_fn.clos)] μ := by
  simp [f₁₅_fn, unused₁₃_val, inv₁₁_fn, half₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(f 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨15, "f"⟩) (.int 3)) (fun _ _ => True) [(⟨15, "f"⟩, f₁₅_fn.clos), (⟨13, "unused"⟩, unused₁₃_val), (⟨11, "inv"⟩, inv₁₁_fn.clos), (⟨9, "half"⟩, half₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [f₁₅_fn, inv₁₁_fn, half₉_fn]) (.cons (.cons (.cons .nil half₉_body) inv₁₁_body) f₁₅_body) (top1_wp μ)
