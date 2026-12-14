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
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₂ : Int), arg0 = .int x₀ ∧ res = .int result₂ ∧ (isUInt32 result₂) ∧ (result₂ < 10)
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
def dec₄_fn : RecFun where
  name := ⟨4, "dec"⟩
  recursive := false
  x := ⟨3, "x"⟩
  body := (.binop .mod (.binop .add (.binop .sub (.var ⟨3, "x"⟩) (.int 1)) (.int 4294967296)) (.int 4294967296))
  ρ := [(⟨1, "digit"⟩, digit₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₃ : Int), arg0 = .int x₃ ∧ (isUInt32 x₃)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₃ : Int) (result₅ : Int), arg0 = .int x₃ ∧ res = .int result₅ ∧ (isUInt32 result₅) ∧ ((¬ (x₃ > 0)) ∨ (result₅ = (x₃ - 1)))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₄_body : dec₄_fn.BodyOk .none [dec₄_fn, digit₁_fn] := by
  intro va μ ⟨x₃, hva, hpre⟩
  subst hva
  simp [dec₄_fn, digit₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₄_correct : dec₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₄_fn, digit₁_fn]) (.cons (.cons .nil digit₁_body) dec₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let %c = (digit (dec 0)) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dec₄_fn, digit₁_fn] (.letin ⟨6, "%c"⟩ (.app (.var ⟨1, "digit"⟩) (.app (.var ⟨4, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨6, "%c"⟩) (.int 2147483647)) (.var ⟨6, "%c"⟩) (.binop .sub (.var ⟨6, "%c"⟩) (.int 4294967296)))) (fun _ _ => True) [(⟨4, "dec"⟩, dec₄_fn.clos), (⟨1, "digit"⟩, digit₁_fn.clos)] μ := by
  simp [dec₄_fn, digit₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %c = (digit (dec 0)) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨6, "%c"⟩ (.app (.var ⟨1, "digit"⟩) (.app (.var ⟨4, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨6, "%c"⟩) (.int 2147483647)) (.var ⟨6, "%c"⟩) (.binop .sub (.var ⟨6, "%c"⟩) (.int 4294967296)))) (fun _ _ => True) [(⟨4, "dec"⟩, dec₄_fn.clos), (⟨1, "digit"⟩, digit₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dec₄_fn, digit₁_fn]) (.cons (.cons .nil digit₁_body) dec₄_body) (top1_wp μ)
