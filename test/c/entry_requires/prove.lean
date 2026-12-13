import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let twice x = ...`, with its contract. -/
def twice₈_fn : RecFun where
  name := ⟨8, "twice"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨6, "x"⟩) (.int 2)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ (isSInt32 x₆) ∧ ((0 ≤ x₆) ∧ (x₆ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (result₉ : Int), arg0 = .int x₆ ∧ res = .int result₉ ∧ (isSInt32 result₉)
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₈_body : twice₈_fn.BodyOk .none [twice₈_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [twice₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₈_correct : twice₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₈_fn]) (.cons .nil twice₈_body) (by simp)
