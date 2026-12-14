import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let max a b = ...`, with its contract. -/
def max₁₀_fn : RecFun where
  name := ⟨10, "max"⟩
  recursive := false
  x := ⟨8, "a"⟩
  rest := [⟨9, "b"⟩]
  body := (.ite (.binop .lt (.var ⟨8, "a"⟩) (.var ⟨9, "b"⟩)) (.var ⟨9, "b"⟩) (.var ⟨8, "a"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₈ : Int) (b₉ : Int), arg0 = .int a₈ ∧ arg1 = .int b₉ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₈ : Int) (b₉ : Int) (r₁₁ : Int), arg0 = .int a₈ ∧ arg1 = .int b₉ ∧ res = .int r₁₁ ∧ ((r₁₁ ≥ a₈) ∧ (r₁₁ ≥ b₉))
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₁₀_body : max₁₀_fn.BodyOk .none [max₁₀_fn] := by
  intro va0 va1 μ ⟨a₈, b₉, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [max₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₁₀_correct : max₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₁₀_fn]) (.cons .nil max₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `((max 1) 2)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [max₁₀_fn] (.app (.app (.var ⟨10, "max"⟩) (.int 1)) (.int 2)) (fun _ _ => True) [(⟨10, "max"⟩, max₁₀_fn.clos)] μ := by
  simp [max₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `((max 1) 2)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨10, "max"⟩) (.int 1)) (.int 2)) (fun _ _ => True) [(⟨10, "max"⟩, max₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [max₁₀_fn]) (.cons .nil max₁₀_body) (top1_wp μ)
