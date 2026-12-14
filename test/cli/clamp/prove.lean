import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clamp x = ...`, with its contract. -/
def clamp₁_fn : RecFun where
  name := ⟨1, "clamp"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.int 0) (.ite (.binop .gt (.var ⟨0, "x"⟩) (.int 100)) (.int 100) (.var ⟨0, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ ((r₂ ≥ 0) ∧ (r₂ ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₁_body : clamp₁_fn.BodyOk .none [clamp₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  simp [clamp₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁_correct : clamp₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁_fn]) (.cons .nil clamp₁_body) (by simp)

/-- The proof obligation of the top-level expression `(clamp 150)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [clamp₁_fn] (.app (.var ⟨1, "clamp"⟩) (.int 150)) (fun _ _ => True) [(⟨1, "clamp"⟩, clamp₁_fn.clos)] μ := by
  simp [clamp₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(clamp 150)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨1, "clamp"⟩) (.int 150)) (fun _ _ => True) [(⟨1, "clamp"⟩, clamp₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [clamp₁_fn]) (.cons .nil clamp₁_body) (top1_wp μ)
