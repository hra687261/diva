import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let inv d = ...`, with its contract. -/
def inv₈_fn : RecFun where
  name := ⟨8, "inv"⟩
  recursive := false
  x := ⟨6, "d"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 100) (.var ⟨6, "d"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (d₆ : Int), arg0 = .int d₆ ∧ (isSInt32 d₆) ∧ (d₆ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (d₆ : Int) (result₉ : Int), arg0 = .int d₆ ∧ res = .int result₉ ∧ (isSInt32 result₉)
      | _, _, _, _ => False }

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₈_body : inv₈_fn.BodyOk .none [inv₈_fn] := by
  intro va μ ⟨d₆, hva, hpre⟩
  subst hva
  simp [inv₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₈_correct : inv₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₈_fn]) (.cons .nil inv₈_body) (by simp)

/-- `let one z = ...`, with its contract. -/
def one₁₂_fn : RecFun where
  name := ⟨12, "one"⟩
  recursive := false
  x := ⟨10, "z"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨10, "z"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨8, "inv"⟩, inv₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (z₁₀ : Int), arg0 = .int z₁₀ ∧ (isSInt32 z₁₀) ∧ (¬ (z₁₀ ≠ 0))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (z₁₀ : Int) (result₁₃ : Int), arg0 = .int z₁₀ ∧ res = .int result₁₃ ∧ (isSInt32 result₁₃) ∧ (result₁₃ = 1)
      | _, _, _, _ => False }

/-- The proof obligation of `one`. If the proof fails, write one by hand. -/
theorem one₁₂_body : one₁₂_fn.BodyOk .none [one₁₂_fn, inv₈_fn] := by
  intro va μ ⟨z₁₀, hva, hpre⟩
  subst hva
  simp [one₁₂_fn, inv₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `one` meets its contract: every call of `one` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem one₁₂_correct : one₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [one₁₂_fn, inv₈_fn]) (.cons (.cons .nil inv₈_body) one₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((one 0) + (inv 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [one₁₂_fn, inv₈_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨12, "one"⟩) (.int 0)) (.app (.var ⟨8, "inv"⟩) (.int 0))) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨12, "one"⟩, one₁₂_fn.clos), (⟨8, "inv"⟩, inv₈_fn.clos)] μ := by
  simp [one₁₂_fn, inv₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((one 0) + (inv 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨12, "one"⟩) (.int 0)) (.app (.var ⟨8, "inv"⟩) (.int 0))) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨12, "one"⟩, one₁₂_fn.clos), (⟨8, "inv"⟩, inv₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [one₁₂_fn, inv₈_fn]) (.cons (.cons .nil inv₈_body) one₁₂_body) (top1_wp μ)
