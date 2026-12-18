import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let half x = ...`, without a contract: it gets the empty contract. Its proof
    says that `half` doesn't fail on integers. -/
def half₁_fn : RecFun where
  name := ⟨1, "half"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .div (.var ⟨0, "x"⟩) (.int 2))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result : Int), arg0 = .int x₀ ∧ res = .int result ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `half`. If the proof fails, write one by hand. -/
theorem half₁_body : half₁_fn.BodyOk .none [half₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] (fun result : Int => True)
    (.and (.and .tt (.and .tt (.not (.eq (.lit 2) (.lit 0))))) (.app 0 [(.div (.var ⟨0, "x"⟩) (.lit 2))]))
    (by decide +kernel) rfl (fun r h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((True ∧ (True ∧ (¬ ((2 : Int) = (0 : Int))))) ∧ True)
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `half` meets its contract: every call of `half` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem half₁_correct : half₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [half₁_fn]) (.cons .nil half₁_body) (by simp)

/-- `let inv x = ...`, without a contract: it gets the empty contract. Its proof
    says that `inv` doesn't fail on integers. -/
def inv₃_fn : RecFun where
  name := ⟨3, "inv"⟩
  recursive := false
  x := ⟨2, "x"⟩
  body := (.binop .div (.int 100) (.var ⟨2, "x"⟩))
  ρ := [(⟨1, "half"⟩, half₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₂ : Int), arg0 = .int x₂ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₂ : Int) (result : Int), arg0 = .int x₂ ∧ res = .int result ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₃_body : inv₃_fn.BodyOk .none [inv₃_fn, half₁_fn] := by
  intro va μ ⟨x₂, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨2, "x"⟩] (fun result : Int => True)
    (.and (.and .tt (.and .tt (.not (.eq (.var ⟨2, "x"⟩) (.lit 0))))) (.app 0 [(.div (.lit 100) (.var ⟨2, "x"⟩))]))
    (by decide +kernel) rfl (fun r h => .intro x₂ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((True ∧ (True ∧ (¬ (x₂ = (0 : Int))))) ∧ True)
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₃_correct : inv₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₃_fn, half₁_fn]) (.cons (.cons .nil half₁_body) inv₃_body) (by simp)

/-- `unused`, which has no contract. -/
def unused₅_val : Value := .clos [] ⟨4, "x"⟩ (.binop .div (.int 1) (.int 0)) [(⟨3, "inv"⟩, inv₃_fn.clos), (⟨1, "half"⟩, half₁_fn.clos)]

/-- `let f x = ...`, with its contract. -/
def f₇_fn : RecFun where
  name := ⟨7, "f"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.binop .add (.app (.var ⟨1, "half"⟩) (.var ⟨6, "x"⟩)) (.app (.var ⟨3, "inv"⟩) (.var ⟨6, "x"⟩)))
  ρ := [(⟨5, "unused"⟩, unused₅_val), (⟨3, "inv"⟩, inv₃_fn.clos), (⟨1, "half"⟩, half₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (r₈ : Int), arg0 = .int x₆ ∧ res = .int r₈ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₇_body : f₇_fn.BodyOk .none [f₇_fn, inv₃_fn, half₁_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [f₇_fn, unused₅_val, inv₃_fn, half₁_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₇_correct : f₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₇_fn, inv₃_fn, half₁_fn]) (.cons (.cons (.cons .nil half₁_body) inv₃_body) f₇_body) (by simp)

/-- The proof obligation of the top-level expression `(f 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [f₇_fn, inv₃_fn, half₁_fn] (.app (.var ⟨7, "f"⟩) (.int 3)) (fun _ _ => True) [(⟨7, "f"⟩, f₇_fn.clos), (⟨5, "unused"⟩, unused₅_val), (⟨3, "inv"⟩, inv₃_fn.clos), (⟨1, "half"⟩, half₁_fn.clos)] μ := by
  simp [f₇_fn, unused₅_val, inv₃_fn, half₁_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(f 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨7, "f"⟩) (.int 3)) (fun _ _ => True) [(⟨7, "f"⟩, f₇_fn.clos), (⟨5, "unused"⟩, unused₅_val), (⟨3, "inv"⟩, inv₃_fn.clos), (⟨1, "half"⟩, half₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [f₇_fn, inv₃_fn, half₁_fn]) (.cons (.cons (.cons .nil half₁_body) inv₃_body) f₇_body) (top1_wp μ)
