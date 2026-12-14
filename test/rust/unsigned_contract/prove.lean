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
      | [arg0], _, res, _ => ∃ (x₇ : Int) («%result₉» : Int), arg0 = .int x₇ ∧ res = .int «%result₉» ∧ (isUInt32 «%result₉») ∧ («%result₉» < 10)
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
def dec₁₂_fn : RecFun where
  name := ⟨12, "dec"⟩
  recursive := false
  x := ⟨10, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨10, "x"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4294967295)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨8, "digit"⟩, digit₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₀ : Int), arg0 = .int x₁₀ ∧ (isUInt32 x₁₀) ∧ (x₁₀ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₀ : Int) («%result₁₃» : Int), arg0 = .int x₁₀ ∧ res = .int «%result₁₃» ∧ (isUInt32 «%result₁₃») ∧ («%result₁₃» = (x₁₀ - 1))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₁₂_body : dec₁₂_fn.BodyOk .none [dec₁₂_fn, digit₈_fn] := by
  intro va μ ⟨x₁₀, hva, hpre⟩
  subst hva
  simp [dec₁₂_fn, digit₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₁₂_correct : dec₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₁₂_fn, digit₈_fn]) (.cons (.cons .nil digit₈_body) dec₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(if ((digit (dec 0)) = 9) then 9 else ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dec₁₂_fn, digit₈_fn] (.ite (.binop .eq (.app (.var ⟨8, "digit"⟩) (.app (.var ⟨12, "dec"⟩) (.int 0))) (.int 9)) (.int 9) .unit) (fun _ _ => True) [(⟨12, "dec"⟩, dec₁₂_fn.clos), (⟨8, "digit"⟩, digit₈_fn.clos)] μ := by
  simp [dec₁₂_fn, digit₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(if ((digit (dec 0)) = 9) then 9 else ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.ite (.binop .eq (.app (.var ⟨8, "digit"⟩) (.app (.var ⟨12, "dec"⟩) (.int 0))) (.int 9)) (.int 9) .unit) (fun _ _ => True) [(⟨12, "dec"⟩, dec₁₂_fn.clos), (⟨8, "digit"⟩, digit₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dec₁₂_fn, digit₈_fn]) (.cons (.cons .nil digit₈_body) dec₁₂_body) (top1_wp μ)
