import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let digit x = ...`, with its contract. -/
def digit₈_fn : RecFun where
  name := ⟨8, "digit"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.binop .mod (.var ⟨7, "x"⟩) (.int 10))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ (isUInt32 x₇)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (result₉ : Int), arg0 = .int x₇ ∧ res = .int result₉ ∧ (isUInt32 result₉) ∧ (result₉ < 10)
      | _, _, _, _ => False }

/-- The proof obligation of `digit`. If the proof fails, write one by hand. -/
theorem digit₈_body : digit₈_fn.BodyOk .none [digit₈_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [digit₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `digit` meets its contract: every call of `digit` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem digit₈_correct : digit₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [digit₈_fn]) (.cons .nil digit₈_body) (by simp)

/-- `let dec x = ...`, with its contract. -/
def dec₁₁_fn : RecFun where
  name := ⟨11, "dec"⟩
  recursive := false
  x := ⟨10, "x"⟩
  body := (.binop .mod (.binop .add (.binop .sub (.var ⟨10, "x"⟩) (.int 1)) (.int 4294967296)) (.int 4294967296))
  ρ := [(⟨8, "digit"⟩, digit₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₀ : Int), arg0 = .int x₁₀ ∧ (isUInt32 x₁₀)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₀ : Int) (result₁₂ : Int), arg0 = .int x₁₀ ∧ res = .int result₁₂ ∧ (isUInt32 result₁₂) ∧ ((¬ (x₁₀ > 0)) ∨ (result₁₂ = (x₁₀ - 1)))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₁₁_body : dec₁₁_fn.BodyOk .none [dec₁₁_fn, digit₈_fn] := by
  intro va μ ⟨x₁₀, hva, hpre⟩
  subst hva
  simp [dec₁₁_fn, digit₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₁₁_correct : dec₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₁₁_fn, digit₈_fn]) (.cons (.cons .nil digit₈_body) dec₁₁_body) (by simp)

/-- The proof obligation of the top-level expression `(let %c = (digit (dec 0)) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dec₁₁_fn, digit₈_fn] (.letin ⟨13, "%c"⟩ (.app (.var ⟨8, "digit"⟩) (.app (.var ⟨11, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨13, "%c"⟩) (.int 2147483647)) (.var ⟨13, "%c"⟩) (.binop .sub (.var ⟨13, "%c"⟩) (.int 4294967296)))) (fun _ _ => True) [(⟨11, "dec"⟩, dec₁₁_fn.clos), (⟨8, "digit"⟩, digit₈_fn.clos)] μ := by
  simp [dec₁₁_fn, digit₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %c = (digit (dec 0)) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨13, "%c"⟩ (.app (.var ⟨8, "digit"⟩) (.app (.var ⟨11, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨13, "%c"⟩) (.int 2147483647)) (.var ⟨13, "%c"⟩) (.binop .sub (.var ⟨13, "%c"⟩) (.int 4294967296)))) (fun _ _ => True) [(⟨11, "dec"⟩, dec₁₁_fn.clos), (⟨8, "digit"⟩, digit₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dec₁₁_fn, digit₈_fn]) (.cons (.cons .nil digit₈_body) dec₁₁_body) (top1_wp μ)
