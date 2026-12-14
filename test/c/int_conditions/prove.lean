import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let inv d = ...`, with its contract. -/
def inv₉_fn : RecFun where
  name := ⟨9, "inv"⟩
  recursive := false
  x := ⟨7, "d"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 100) (.var ⟨7, "d"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (d₇ : Int), arg0 = .int d₇ ∧ (isSInt32 d₇) ∧ (d₇ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (d₇ : Int) (result₁₀ : Int), arg0 = .int d₇ ∧ res = .int result₁₀ ∧ (isSInt32 result₁₀)
      | _, _, _, _ => False }

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₉_body : inv₉_fn.BodyOk .none [inv₉_fn] := by
  intro va μ ⟨d₇, hva, hpre⟩
  subst hva
  simp [inv₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₉_correct : inv₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₉_fn]) (.cons .nil inv₉_body) (by simp)

/-- `let one z = ...`, with its contract. -/
def one₁₃_fn : RecFun where
  name := ⟨13, "one"⟩
  recursive := false
  x := ⟨11, "z"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨11, "z"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨9, "inv"⟩, inv₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (z₁₁ : Int), arg0 = .int z₁₁ ∧ (isSInt32 z₁₁) ∧ (¬ (z₁₁ ≠ 0))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (z₁₁ : Int) (result₁₄ : Int), arg0 = .int z₁₁ ∧ res = .int result₁₄ ∧ (isSInt32 result₁₄) ∧ (result₁₄ = 1)
      | _, _, _, _ => False }

/-- The proof obligation of `one`. If the proof fails, write one by hand. -/
theorem one₁₃_body : one₁₃_fn.BodyOk .none [one₁₃_fn, inv₉_fn] := by
  intro va μ ⟨z₁₁, hva, hpre⟩
  subst hva
  simp [one₁₃_fn, inv₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `one` meets its contract: every call of `one` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem one₁₃_correct : one₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [one₁₃_fn, inv₉_fn]) (.cons (.cons .nil inv₉_body) one₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((one 0) + (inv 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [one₁₃_fn, inv₉_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨13, "one"⟩) (.int 0)) (.app (.var ⟨9, "inv"⟩) (.int 0))) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨13, "one"⟩, one₁₃_fn.clos), (⟨9, "inv"⟩, inv₉_fn.clos)] μ := by
  simp [one₁₃_fn, inv₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((one 0) + (inv 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨13, "one"⟩) (.int 0)) (.app (.var ⟨9, "inv"⟩) (.int 0))) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨13, "one"⟩, one₁₃_fn.clos), (⟨9, "inv"⟩, inv₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [one₁₃_fn, inv₉_fn]) (.cons (.cons .nil inv₉_body) one₁₃_body) (top1_wp μ)
