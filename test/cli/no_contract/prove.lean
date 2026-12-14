import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let half x = ...`, without a contract: it gets the empty contract. Its proof
    says that `half` doesn't fail on integers. -/
def half₈_fn : RecFun where
  name := ⟨8, "half"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.binop .div (.var ⟨7, "x"⟩) (.int 2))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (result₅ : Int), arg0 = .int x₇ ∧ res = .int result₅ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `half`. If the proof fails, write one by hand. -/
theorem half₈_body : half₈_fn.BodyOk .none [half₈_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [half₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `half` meets its contract: every call of `half` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem half₈_correct : half₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [half₈_fn]) (.cons .nil half₈_body) (by simp)

/-- `let inv x = ...`, without a contract: it gets the empty contract. Its proof
    says that `inv` doesn't fail on integers. -/
def inv₁₀_fn : RecFun where
  name := ⟨10, "inv"⟩
  recursive := false
  x := ⟨9, "x"⟩
  body := (.binop .div (.int 100) (.var ⟨9, "x"⟩))
  ρ := [(⟨8, "half"⟩, half₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₉ : Int), arg0 = .int x₉ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₉ : Int) (result₅ : Int), arg0 = .int x₉ ∧ res = .int result₅ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₁₀_body : inv₁₀_fn.BodyOk .none [inv₁₀_fn, half₈_fn] := by
  intro va μ ⟨x₉, hva, hpre⟩
  subst hva
  simp [inv₁₀_fn, half₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₁₀_correct : inv₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₁₀_fn, half₈_fn]) (.cons (.cons .nil half₈_body) inv₁₀_body) (by simp)

/-- `unused`, which has no contract. -/
def unused₁₂_val : Value := .clos [] ⟨11, "x"⟩ (.binop .div (.int 1) (.int 0)) [(⟨10, "inv"⟩, inv₁₀_fn.clos), (⟨8, "half"⟩, half₈_fn.clos)]

/-- `let f x = ...`, with its contract. -/
def f₁₄_fn : RecFun where
  name := ⟨14, "f"⟩
  recursive := false
  x := ⟨13, "x"⟩
  body := (.binop .add (.app (.var ⟨8, "half"⟩) (.var ⟨13, "x"⟩)) (.app (.var ⟨10, "inv"⟩) (.var ⟨13, "x"⟩)))
  ρ := [(⟨12, "unused"⟩, unused₁₂_val), (⟨10, "inv"⟩, inv₁₀_fn.clos), (⟨8, "half"⟩, half₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₃ : Int), arg0 = .int x₁₃ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₃ : Int) (r₁₅ : Int), arg0 = .int x₁₃ ∧ res = .int r₁₅ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₁₄_body : f₁₄_fn.BodyOk .none [f₁₄_fn, inv₁₀_fn, half₈_fn] := by
  intro va μ ⟨x₁₃, hva, hpre⟩
  subst hva
  simp [f₁₄_fn, unused₁₂_val, inv₁₀_fn, half₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₁₄_correct : f₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₁₄_fn, inv₁₀_fn, half₈_fn]) (.cons (.cons (.cons .nil half₈_body) inv₁₀_body) f₁₄_body) (by simp)

/-- The proof obligation of the top-level expression `(f 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [f₁₄_fn, inv₁₀_fn, half₈_fn] (.app (.var ⟨14, "f"⟩) (.int 3)) (fun _ _ => True) [(⟨14, "f"⟩, f₁₄_fn.clos), (⟨12, "unused"⟩, unused₁₂_val), (⟨10, "inv"⟩, inv₁₀_fn.clos), (⟨8, "half"⟩, half₈_fn.clos)] μ := by
  simp [f₁₄_fn, unused₁₂_val, inv₁₀_fn, half₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(f 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨14, "f"⟩) (.int 3)) (fun _ _ => True) [(⟨14, "f"⟩, f₁₄_fn.clos), (⟨12, "unused"⟩, unused₁₂_val), (⟨10, "inv"⟩, inv₁₀_fn.clos), (⟨8, "half"⟩, half₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [f₁₄_fn, inv₁₀_fn, half₈_fn]) (.cons (.cons (.cons .nil half₈_body) inv₁₀_body) f₁₄_body) (top1_wp μ)
