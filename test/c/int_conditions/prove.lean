import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let inv d = ...`, with its contract. -/
def inv₁₀_fn : RecFun where
  name := ⟨10, "inv"⟩
  recursive := false
  x := ⟨8, "d"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 100) (.var ⟨8, "d"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (d₈ : Int), arg0 = .int d₈ ∧ (isSInt32 d₈) ∧ (d₈ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (d₈ : Int) (result₁₁ : Int), arg0 = .int d₈ ∧ res = .int result₁₁ ∧ (isSInt32 result₁₁)
      | _, _, _, _ => False }

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₁₀_body : inv₁₀_fn.BodyOk .none [inv₁₀_fn] := by
  intro va μ ⟨d₈, hva, hpre⟩
  subst hva
  simp [inv₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₁₀_correct : inv₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₁₀_fn]) (.cons .nil inv₁₀_body) (by simp)

/-- `let one z = ...`, with its contract. -/
def one₁₄_fn : RecFun where
  name := ⟨14, "one"⟩
  recursive := false
  x := ⟨12, "z"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨12, "z"⟩) (.int 1)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨10, "inv"⟩, inv₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (z₁₂ : Int), arg0 = .int z₁₂ ∧ (isSInt32 z₁₂) ∧ (¬ (z₁₂ ≠ 0))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (z₁₂ : Int) (result₁₅ : Int), arg0 = .int z₁₂ ∧ res = .int result₁₅ ∧ (isSInt32 result₁₅) ∧ (result₁₅ = 1)
      | _, _, _, _ => False }

/-- The proof obligation of `one`. If the proof fails, write one by hand. -/
theorem one₁₄_body : one₁₄_fn.BodyOk .none [one₁₄_fn, inv₁₀_fn] := by
  intro va μ ⟨z₁₂, hva, hpre⟩
  subst hva
  simp [one₁₄_fn, inv₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `one` meets its contract: every call of `one` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem one₁₄_correct : one₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [one₁₄_fn, inv₁₀_fn]) (.cons (.cons .nil inv₁₀_body) one₁₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((one 0) + (inv 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [one₁₄_fn, inv₁₀_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨14, "one"⟩) (.int 0)) (.app (.var ⟨10, "inv"⟩) (.int 0))) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨14, "one"⟩, one₁₄_fn.clos), (⟨10, "inv"⟩, inv₁₀_fn.clos)] μ := by
  simp [one₁₄_fn, inv₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((one 0) + (inv 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨14, "one"⟩) (.int 0)) (.app (.var ⟨10, "inv"⟩) (.int 0))) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨14, "one"⟩, one₁₄_fn.clos), (⟨10, "inv"⟩, inv₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [one₁₄_fn, inv₁₀_fn]) (.cons (.cons .nil inv₁₀_body) one₁₄_body) (top1_wp μ)
