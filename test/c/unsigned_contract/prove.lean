import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let digit x = ...`, with its contract. -/
def digit₉_fn : RecFun where
  name := ⟨9, "digit"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.binop .mod (.var ⟨8, "x"⟩) (.int 10))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (isUInt32 x₈)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (result₁₀ : Int), arg0 = .int x₈ ∧ res = .int result₁₀ ∧ (isUInt32 result₁₀) ∧ (result₁₀ < 10)
      | _, _, _, _ => False }

/-- The proof obligation of `digit`. If the proof fails, write one by hand. -/
theorem digit₉_body : digit₉_fn.BodyOk .none [digit₉_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [digit₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `digit` meets its contract: every call of `digit` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem digit₉_correct : digit₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [digit₉_fn]) (.cons .nil digit₉_body) (by simp)

/-- `let dec x = ...`, with its contract. -/
def dec₁₂_fn : RecFun where
  name := ⟨12, "dec"⟩
  recursive := false
  x := ⟨11, "x"⟩
  body := (.binop .mod (.binop .add (.binop .sub (.var ⟨11, "x"⟩) (.int 1)) (.int 4294967296)) (.int 4294967296))
  ρ := [(⟨9, "digit"⟩, digit₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₁ : Int), arg0 = .int x₁₁ ∧ (isUInt32 x₁₁)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₁ : Int) (result₁₃ : Int), arg0 = .int x₁₁ ∧ res = .int result₁₃ ∧ (isUInt32 result₁₃) ∧ ((¬ (x₁₁ > 0)) ∨ (result₁₃ = (x₁₁ - 1)))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₁₂_body : dec₁₂_fn.BodyOk .none [dec₁₂_fn, digit₉_fn] := by
  intro va μ ⟨x₁₁, hva, hpre⟩
  subst hva
  simp [dec₁₂_fn, digit₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₁₂_correct : dec₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₁₂_fn, digit₉_fn]) (.cons (.cons .nil digit₉_body) dec₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let %c = (digit (dec 0)) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dec₁₂_fn, digit₉_fn] (.letin ⟨14, "%c"⟩ (.app (.var ⟨9, "digit"⟩) (.app (.var ⟨12, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨14, "%c"⟩) (.int 2147483647)) (.var ⟨14, "%c"⟩) (.binop .sub (.var ⟨14, "%c"⟩) (.int 4294967296)))) (fun _ _ => True) [(⟨12, "dec"⟩, dec₁₂_fn.clos), (⟨9, "digit"⟩, digit₉_fn.clos)] μ := by
  simp [dec₁₂_fn, digit₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %c = (digit (dec 0)) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨14, "%c"⟩ (.app (.var ⟨9, "digit"⟩) (.app (.var ⟨12, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨14, "%c"⟩) (.int 2147483647)) (.var ⟨14, "%c"⟩) (.binop .sub (.var ⟨14, "%c"⟩) (.int 4294967296)))) (fun _ _ => True) [(⟨12, "dec"⟩, dec₁₂_fn.clos), (⟨9, "digit"⟩, digit₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dec₁₂_fn, digit₉_fn]) (.cons (.cons .nil digit₉_body) dec₁₂_body) (top1_wp μ)
