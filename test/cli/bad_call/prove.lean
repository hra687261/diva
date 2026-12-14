import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let inv x = ...`, with its contract. -/
def inv₁_fn : RecFun where
  name := ⟨1, "inv"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .div (.int 100) (.var ⟨0, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (x₀ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `inv`. If the proof fails, write one by hand. -/
theorem inv₁_body : inv₁_fn.BodyOk .none [inv₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  simp [inv₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `inv` meets its contract: every call of `inv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inv₁_correct : inv₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inv₁_fn]) (.cons .nil inv₁_body) (by simp)

/-- The proof obligation of the top-level expression `(inv 0)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [inv₁_fn] (.app (.var ⟨1, "inv"⟩) (.int 0)) (fun _ _ => True) [(⟨1, "inv"⟩, inv₁_fn.clos)] μ := by
  simp [inv₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(inv 0)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨1, "inv"⟩) (.int 0)) (fun _ _ => True) [(⟨1, "inv"⟩, inv₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [inv₁_fn]) (.cons .nil inv₁_body) (top1_wp μ)
