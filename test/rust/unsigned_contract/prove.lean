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
      | [arg0], _, res, _ => ∃ (x₆ : Int) («%result₈» : Int), arg0 = .int x₆ ∧ res = .int «%result₈» ∧ (isUInt32 «%result₈») ∧ («%result₈» < 10)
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
def dec₁₁_fn : RecFun where
  name := ⟨11, "dec"⟩
  recursive := false
  x := ⟨9, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨9, "x"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4294967295)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨7, "digit"⟩, digit₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₉ : Int), arg0 = .int x₉ ∧ (isUInt32 x₉) ∧ (x₉ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₉ : Int) («%result₁₂» : Int), arg0 = .int x₉ ∧ res = .int «%result₁₂» ∧ (isUInt32 «%result₁₂») ∧ («%result₁₂» = (x₉ - 1))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₁₁_body : dec₁₁_fn.BodyOk .none [dec₁₁_fn, digit₇_fn] := by
  intro va μ ⟨x₉, hva, hpre⟩
  subst hva
  simp [dec₁₁_fn, digit₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₁₁_correct : dec₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₁₁_fn, digit₇_fn]) (.cons (.cons .nil digit₇_body) dec₁₁_body) (by simp)

/-- The proof obligation of the top-level expression `(if ((digit (dec 0)) = 9) then 9 else ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dec₁₁_fn, digit₇_fn] (.ite (.binop .eq (.app (.var ⟨7, "digit"⟩) (.app (.var ⟨11, "dec"⟩) (.int 0))) (.int 9)) (.int 9) .unit) (fun _ _ => True) [(⟨11, "dec"⟩, dec₁₁_fn.clos), (⟨7, "digit"⟩, digit₇_fn.clos)] μ := by
  simp [dec₁₁_fn, digit₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(if ((digit (dec 0)) = 9) then 9 else ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.ite (.binop .eq (.app (.var ⟨7, "digit"⟩) (.app (.var ⟨11, "dec"⟩) (.int 0))) (.int 9)) (.int 9) .unit) (fun _ _ => True) [(⟨11, "dec"⟩, dec₁₁_fn.clos), (⟨7, "digit"⟩, digit₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dec₁₁_fn, digit₇_fn]) (.cons (.cons .nil digit₇_body) dec₁₁_body) (top1_wp μ)
