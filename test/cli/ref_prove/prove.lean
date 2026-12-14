import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let add x = ...`, with its contract. -/
def add₁₀_fn : RecFun where
  name := ⟨10, "add"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letin ⟨8, "r"⟩ (.ref 0 (.int 1)) (.letin ⟨9, "_"⟩ (.assign (.var ⟨8, "r"⟩) (.binop .add (.deref (.var ⟨8, "r"⟩)) (.var ⟨7, "x"⟩))) (.deref (.var ⟨8, "r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ ((0 ≤ x₇) ∧ (x₇ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (result₁₁ : Int), arg0 = .int x₇ ∧ res = .int result₁₁ ∧ (result₁₁ = (x₇ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₁₀_body : add₁₀_fn.BodyOk .none [add₁₀_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [add₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₁₀_correct : add₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add₁₀_fn]) (.cons .nil add₁₀_body) (by simp)
