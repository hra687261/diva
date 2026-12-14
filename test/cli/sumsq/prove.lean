import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec sumsq n acc = ...`, with the contract that the analysis infers (`diva hints`). -/
def sumsq₀_fn : RecFun where
  name := ⟨0, "sumsq"⟩
  recursive := true
  x := ⟨1, "n"⟩
  rest := [⟨2, "acc"⟩]
  body := (.ite (.binop .eq (.var ⟨1, "n"⟩) (.int 0)) (.var ⟨2, "acc"⟩) (.letin ⟨3, "acc"⟩ (.binop .add (.var ⟨2, "acc"⟩) (.binop .mul (.var ⟨1, "n"⟩) (.var ⟨1, "n"⟩))) (.ite (.binop .lt (.var ⟨3, "acc"⟩) (.int 0)) (.int 0) (.app (.app (.var ⟨0, "sumsq"⟩) (.binop .sub (.var ⟨1, "n"⟩) (.int 1))) (.var ⟨3, "acc"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (n₁ : Int) (acc₂ : Int), arg0 = .int n₁ ∧ arg1 = .int acc₂ ∧ (n₁ ≥ 0) ∧ (n₁ ≤ 10) ∧ (acc₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (n₁ : Int) (acc₂ : Int) (result : Int), arg0 = .int n₁ ∧ arg1 = .int acc₂ ∧ res = .int result ∧ (result ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sumsq`. If the proof fails, write one by hand. -/
theorem sumsq₀_body : sumsq₀_fn.BodyOk .none [sumsq₀_fn] := by
  intro va0 va1 μ ⟨n₁, acc₂, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [sumsq₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sumsq` meets its contract: every call of `sumsq` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sumsq₀_correct : sumsq₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sumsq₀_fn]) (.cons .nil sumsq₀_body) (by simp)

/-- The proof obligation of the top-level expression `((sumsq 10) 0)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sumsq₀_fn] (.app (.app (.var ⟨0, "sumsq"⟩) (.int 10)) (.int 0)) (fun _ _ => True) [(⟨0, "sumsq"⟩, sumsq₀_fn.clos)] μ := by
  simp [sumsq₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `((sumsq 10) 0)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨0, "sumsq"⟩) (.int 10)) (.int 0)) (fun _ _ => True) [(⟨0, "sumsq"⟩, sumsq₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sumsq₀_fn]) (.cons .nil sumsq₀_body) (top1_wp μ)
