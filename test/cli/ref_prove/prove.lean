import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let add x = ...`, with its contract. -/
def add₃_fn : RecFun where
  name := ⟨3, "add"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨1, "r"⟩ (.ref 0 (.int 1)) (.letin ⟨2, "_"⟩ (.assign (.var ⟨1, "r"⟩) (.binop .add (.deref (.var ⟨1, "r"⟩)) (.var ⟨0, "x"⟩))) (.deref (.var ⟨1, "r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₄ : Int), arg0 = .int x₀ ∧ res = .int result₄ ∧ (result₄ = (x₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₃_body : add₃_fn.BodyOk .none [add₃_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  simp [add₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₃_correct : add₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add₃_fn]) (.cons .nil add₃_body) (by simp)
