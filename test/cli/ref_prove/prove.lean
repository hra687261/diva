import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let add x = ...`, with its contract. -/
def add₉_fn : RecFun where
  name := ⟨9, "add"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.letin ⟨7, "r"⟩ (.ref 0 (.int 1)) (.letin ⟨8, "_"⟩ (.assign (.var ⟨7, "r"⟩) (.binop .add (.deref (.var ⟨7, "r"⟩)) (.var ⟨6, "x"⟩))) (.deref (.var ⟨7, "r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ ((0 ≤ x₆) ∧ (x₆ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (result₁₀ : Int), arg0 = .int x₆ ∧ res = .int result₁₀ ∧ (result₁₀ = (x₆ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₉_body : add₉_fn.BodyOk .none [add₉_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [add₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₉_correct : add₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add₉_fn]) (.cons .nil add₉_body) (by simp)
