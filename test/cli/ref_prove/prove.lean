import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let add x = ...`, with its contract. -/
def add₁₁_fn : RecFun where
  name := ⟨11, "add"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨9, "r"⟩ (.ref 0 (.int 1)) (.letin ⟨10, "_"⟩ (.assign (.var ⟨9, "r"⟩) (.binop .add (.deref (.var ⟨9, "r"⟩)) (.var ⟨8, "x"⟩))) (.deref (.var ⟨9, "r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ ((0 ≤ x₈) ∧ (x₈ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (result₁₂ : Int), arg0 = .int x₈ ∧ res = .int result₁₂ ∧ (result₁₂ = (x₈ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₁₁_body : add₁₁_fn.BodyOk .none [add₁₁_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [add₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₁₁_correct : add₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add₁₁_fn]) (.cons .nil add₁₁_body) (by simp)
