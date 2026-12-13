import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let digit x = ...`, with its contract. -/
def digit₇_fn : RecFun where
  name := ⟨7, "digit"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.binop .mod (.var ⟨6, "x"⟩) (.int 10))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ (isUInt32 x₆)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (result₈ : Int), arg0 = .int x₆ ∧ res = .int result₈ ∧ (isUInt32 result₈) ∧ (result₈ < 10)
      | _, _, _, _ => False }

/-- The proof obligation of `digit`. If the proof fails, write one by hand. -/
theorem digit₇_body : digit₇_fn.BodyOk .none [digit₇_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [digit₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `digit` meets its contract: every call of `digit` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem digit₇_correct : digit₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [digit₇_fn]) (.cons .nil digit₇_body) (by simp)

/-- `let dec x = ...`, with its contract. -/
def dec₁₀_fn : RecFun where
  name := ⟨10, "dec"⟩
  recursive := false
  x := ⟨9, "x"⟩
  body := (.binop .mod (.binop .add (.binop .sub (.var ⟨9, "x"⟩) (.int 1)) (.int 4294967296)) (.int 4294967296))
  ρ := [(⟨7, "digit"⟩, digit₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₉ : Int), arg0 = .int x₉ ∧ (isUInt32 x₉)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₉ : Int) (result₁₁ : Int), arg0 = .int x₉ ∧ res = .int result₁₁ ∧ (isUInt32 result₁₁) ∧ ((¬ (x₉ > 0)) ∨ (result₁₁ = (x₉ - 1)))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₁₀_body : dec₁₀_fn.BodyOk .none [dec₁₀_fn, digit₇_fn] := by
  intro va μ ⟨x₉, hva, hpre⟩
  subst hva
  simp [dec₁₀_fn, digit₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₁₀_correct : dec₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₁₀_fn, digit₇_fn]) (.cons (.cons .nil digit₇_body) dec₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(let %c = (digit (dec 0)) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dec₁₀_fn, digit₇_fn] (.letin ⟨12, "%c"⟩ (.app (.var ⟨7, "digit"⟩) (.app (.var ⟨10, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨12, "%c"⟩) (.int 2147483647)) (.var ⟨12, "%c"⟩) (.binop .sub (.var ⟨12, "%c"⟩) (.int 4294967296)))) (fun _ _ => True) [(⟨10, "dec"⟩, dec₁₀_fn.clos), (⟨7, "digit"⟩, digit₇_fn.clos)] μ := by
  simp [dec₁₀_fn, digit₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %c = (digit (dec 0)) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨12, "%c"⟩ (.app (.var ⟨7, "digit"⟩) (.app (.var ⟨10, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨12, "%c"⟩) (.int 2147483647)) (.var ⟨12, "%c"⟩) (.binop .sub (.var ⟨12, "%c"⟩) (.int 4294967296)))) (fun _ _ => True) [(⟨10, "dec"⟩, dec₁₀_fn.clos), (⟨7, "digit"⟩, digit₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dec₁₀_fn, digit₇_fn]) (.cons (.cons .nil digit₇_body) dec₁₀_body) (top1_wp μ)
