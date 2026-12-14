import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next result = ...`, with its contract. -/
def next₁₀_fn : RecFun where
  name := ⟨10, "next"⟩
  recursive := false
  x := ⟨8, "result"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "result"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (result₈ : Int), arg0 = .int result₈ ∧ (isSInt32 result₈) ∧ ((0 ≤ result₈) ∧ (result₈ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (result₈ : Int) (result₁₁ : Int), arg0 = .int result₈ ∧ res = .int result₁₁ ∧ (isSInt32 result₁₁) ∧ (result₁₁ = (result₈ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₁₀_body : next₁₀_fn.BodyOk .none [next₁₀_fn] := by
  intro va μ ⟨result₈, hva, hpre⟩
  subst hva
  simp [next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₁₀_correct : next₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₁₀_fn]) (.cons .nil next₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(next 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₁₀_fn] (.app (.var ⟨10, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨10, "next"⟩, next₁₀_fn.clos)] μ := by
  simp [next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(next 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨10, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨10, "next"⟩, next₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₁₀_fn]) (.cons .nil next₁₀_body) (top1_wp μ)
