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
      | [arg0], _, res, _ => ∃ (x₈ : Int) («%result₁₀» : Int), arg0 = .int x₈ ∧ res = .int «%result₁₀» ∧ (isUInt32 «%result₁₀») ∧ («%result₁₀» < 10)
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
def dec₁₃_fn : RecFun where
  name := ⟨13, "dec"⟩
  recursive := false
  x := ⟨11, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨11, "x"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4294967295)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨9, "digit"⟩, digit₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₁ : Int), arg0 = .int x₁₁ ∧ (isUInt32 x₁₁) ∧ (x₁₁ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₁ : Int) («%result₁₄» : Int), arg0 = .int x₁₁ ∧ res = .int «%result₁₄» ∧ (isUInt32 «%result₁₄») ∧ («%result₁₄» = (x₁₁ - 1))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₁₃_body : dec₁₃_fn.BodyOk .none [dec₁₃_fn, digit₉_fn] := by
  intro va μ ⟨x₁₁, hva, hpre⟩
  subst hva
  simp [dec₁₃_fn, digit₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₁₃_correct : dec₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₁₃_fn, digit₉_fn]) (.cons (.cons .nil digit₉_body) dec₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(if ((digit (dec 0)) = 9) then 9 else ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dec₁₃_fn, digit₉_fn] (.ite (.binop .eq (.app (.var ⟨9, "digit"⟩) (.app (.var ⟨13, "dec"⟩) (.int 0))) (.int 9)) (.int 9) .unit) (fun _ _ => True) [(⟨13, "dec"⟩, dec₁₃_fn.clos), (⟨9, "digit"⟩, digit₉_fn.clos)] μ := by
  simp [dec₁₃_fn, digit₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(if ((digit (dec 0)) = 9) then 9 else ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.ite (.binop .eq (.app (.var ⟨9, "digit"⟩) (.app (.var ⟨13, "dec"⟩) (.int 0))) (.int 9)) (.int 9) .unit) (fun _ _ => True) [(⟨13, "dec"⟩, dec₁₃_fn.clos), (⟨9, "digit"⟩, digit₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dec₁₃_fn, digit₉_fn]) (.cons (.cons .nil digit₉_body) dec₁₃_body) (top1_wp μ)
