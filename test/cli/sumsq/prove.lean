import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec sumsq n acc = ...`, with the contract that the analysis infers (`diva hints`). -/
def sumsq₈_fn : RecFun where
  name := ⟨8, "sumsq"⟩
  recursive := true
  x := ⟨9, "n"⟩
  rest := [⟨10, "acc"⟩]
  body := (.ite (.binop .eq (.var ⟨9, "n"⟩) (.int 0)) (.var ⟨10, "acc"⟩) (.letin ⟨11, "acc"⟩ (.binop .add (.var ⟨10, "acc"⟩) (.binop .mul (.var ⟨9, "n"⟩) (.var ⟨9, "n"⟩))) (.ite (.binop .lt (.var ⟨11, "acc"⟩) (.int 0)) (.int 0) (.app (.app (.var ⟨8, "sumsq"⟩) (.binop .sub (.var ⟨9, "n"⟩) (.int 1))) (.var ⟨11, "acc"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (n₉ : Int) (acc₁₀ : Int), arg0 = .int n₉ ∧ arg1 = .int acc₁₀ ∧ (n₉ ≥ 0) ∧ (n₉ ≤ 10) ∧ (acc₁₀ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (n₉ : Int) (acc₁₀ : Int) (result₅ : Int), arg0 = .int n₉ ∧ arg1 = .int acc₁₀ ∧ res = .int result₅ ∧ (result₅ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sumsq`. If the proof fails, write one by hand. -/
theorem sumsq₈_body : sumsq₈_fn.BodyOk .none [sumsq₈_fn] := by
  intro va0 va1 μ ⟨n₉, acc₁₀, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [sumsq₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sumsq` meets its contract: every call of `sumsq` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sumsq₈_correct : sumsq₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sumsq₈_fn]) (.cons .nil sumsq₈_body) (by simp)

/-- The proof obligation of the top-level expression `((sumsq 10) 0)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sumsq₈_fn] (.app (.app (.var ⟨8, "sumsq"⟩) (.int 10)) (.int 0)) (fun _ _ => True) [(⟨8, "sumsq"⟩, sumsq₈_fn.clos)] μ := by
  simp [sumsq₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `((sumsq 10) 0)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨8, "sumsq"⟩) (.int 10)) (.int 0)) (fun _ _ => True) [(⟨8, "sumsq"⟩, sumsq₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sumsq₈_fn]) (.cons .nil sumsq₈_body) (top1_wp μ)
