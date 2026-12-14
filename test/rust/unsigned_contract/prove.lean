import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let digit x = ...`, with its contract. -/
def digit₁_fn : RecFun where
  name := ⟨1, "digit"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .mod (.var ⟨0, "x"⟩) (.int 10))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isUInt32 x₀)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) («%result₂» : Int), arg0 = .int x₀ ∧ res = .int «%result₂» ∧ (isUInt32 «%result₂») ∧ («%result₂» < 10)
      | _, _, _, _ => False }

/-- The proof obligation of `digit`. If the proof fails, write one by hand. -/
theorem digit₁_body : digit₁_fn.BodyOk .none [digit₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  simp [digit₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `digit` meets its contract: every call of `digit` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem digit₁_correct : digit₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [digit₁_fn]) (.cons .nil digit₁_body) (by simp)

/-- `let dec x = ...`, with its contract. -/
def dec₅_fn : RecFun where
  name := ⟨5, "dec"⟩
  recursive := false
  x := ⟨3, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨3, "x"⟩) (.int 1)) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4294967295)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨1, "digit"⟩, digit₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₃ : Int), arg0 = .int x₃ ∧ (isUInt32 x₃) ∧ (x₃ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₃ : Int) («%result₆» : Int), arg0 = .int x₃ ∧ res = .int «%result₆» ∧ (isUInt32 «%result₆») ∧ («%result₆» = (x₃ - 1))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₅_body : dec₅_fn.BodyOk .none [dec₅_fn, digit₁_fn] := by
  intro va μ ⟨x₃, hva, hpre⟩
  subst hva
  simp [dec₅_fn, digit₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₅_correct : dec₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₅_fn, digit₁_fn]) (.cons (.cons .nil digit₁_body) dec₅_body) (by simp)

/-- The proof obligation of the top-level expression `(if ((digit (dec 0)) = 9) then 9 else ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dec₅_fn, digit₁_fn] (.ite (.binop .eq (.app (.var ⟨1, "digit"⟩) (.app (.var ⟨5, "dec"⟩) (.int 0))) (.int 9)) (.int 9) .unit) (fun _ _ => True) [(⟨5, "dec"⟩, dec₅_fn.clos), (⟨1, "digit"⟩, digit₁_fn.clos)] μ := by
  simp [dec₅_fn, digit₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(if ((digit (dec 0)) = 9) then 9 else ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.ite (.binop .eq (.app (.var ⟨1, "digit"⟩) (.app (.var ⟨5, "dec"⟩) (.int 0))) (.int 9)) (.int 9) .unit) (fun _ _ => True) [(⟨5, "dec"⟩, dec₅_fn.clos), (⟨1, "digit"⟩, digit₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dec₅_fn, digit₁_fn]) (.cons (.cons .nil digit₁_body) dec₅_body) (top1_wp μ)
