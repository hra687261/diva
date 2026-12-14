import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let inv x = ...`, with its contract. -/
def inv₉_fn : RecFun where
  name := ⟨9, "inv"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.binop .div (.int 100) (.var ⟨8, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (x₈ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (r₁₀ : Int), arg0 = .int x₈ ∧ res = .int r₁₀ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₉_body : inv₉_fn.BodyOk .none [inv₉_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [inv₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₉_correct : inv₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₉_fn]) (.cons .nil inv₉_body) (by simp)

/-- The proof obligation of the top-level expression `(inv 0)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [inv₉_fn] (.app (.var ⟨9, "inv"⟩) (.int 0)) (fun _ _ => True) [(⟨9, "inv"⟩, inv₉_fn.clos)] μ := by
  simp [inv₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(inv 0)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨9, "inv"⟩) (.int 0)) (fun _ _ => True) [(⟨9, "inv"⟩, inv₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [inv₉_fn]) (.cons .nil inv₉_body) (top1_wp μ)
