import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let max a b = ...`, with its contract. -/
def max₉_fn : RecFun where
  name := ⟨9, "max"⟩
  recursive := false
  x := ⟨7, "a"⟩
  rest := [⟨8, "b"⟩]
  body := (.ite (.binop .gt (.var ⟨7, "a"⟩) (.var ⟨8, "b"⟩)) (.var ⟨7, "a"⟩) (.var ⟨8, "b"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₇ : Int) (b₈ : Int), arg0 = .int a₇ ∧ arg1 = .int b₈ ∧ (isSInt32 a₇) ∧ (isSInt32 b₈)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₇ : Int) (b₈ : Int) («%result₁₀» : Int), arg0 = .int a₇ ∧ arg1 = .int b₈ ∧ res = .int «%result₁₀» ∧ (isSInt32 «%result₁₀») ∧ (((«%result₁₀» ≥ a₇) ∧ («%result₁₀» ≥ b₈)) ∧ ((«%result₁₀» = a₇) ∨ («%result₁₀» = b₈)))
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₉_body : max₉_fn.BodyOk .none [max₉_fn] := by
  intro va0 va1 μ ⟨a₇, b₈, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [max₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₉_correct : max₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₉_fn]) (.cons .nil max₉_body) (by simp)

/-- The proof obligation of the top-level expression `((max 3) 4)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [max₉_fn] (.app (.app (.var ⟨9, "max"⟩) (.int 3)) (.int 4)) (fun _ _ => True) [(⟨9, "max"⟩, max₉_fn.clos)] μ := by
  simp [max₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `((max 3) 4)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨9, "max"⟩) (.int 3)) (.int 4)) (fun _ _ => True) [(⟨9, "max"⟩, max₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [max₉_fn]) (.cons .nil max₉_body) (top1_wp μ)
