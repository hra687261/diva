import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec sumsq n acc = ...`, with the contract that the analysis infers (`diva hints`). -/
def sumsq₆_fn : RecFun where
  name := ⟨6, "sumsq"⟩
  recursive := true
  x := ⟨7, "n"⟩
  rest := [⟨8, "acc"⟩]
  body := (.ite (.binop .eq (.var ⟨7, "n"⟩) (.int 0)) (.var ⟨8, "acc"⟩) (.letin ⟨9, "acc"⟩ (.binop .add (.var ⟨8, "acc"⟩) (.binop .mul (.var ⟨7, "n"⟩) (.var ⟨7, "n"⟩))) (.ite (.binop .lt (.var ⟨9, "acc"⟩) (.int 0)) (.int 0) (.app (.app (.var ⟨6, "sumsq"⟩) (.binop .sub (.var ⟨7, "n"⟩) (.int 1))) (.var ⟨9, "acc"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (n₇ : Int) (acc₈ : Int), arg0 = .int n₇ ∧ arg1 = .int acc₈ ∧ (n₇ ≥ 0) ∧ (n₇ ≤ 10) ∧ (acc₈ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (n₇ : Int) (acc₈ : Int) (result₅ : Int), arg0 = .int n₇ ∧ arg1 = .int acc₈ ∧ res = .int result₅ ∧ (result₅ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sumsq`. If the proof fails, write one by hand. -/
theorem sumsq₆_body : sumsq₆_fn.BodyOk .none [sumsq₆_fn] := by
  intro va0 va1 μ ⟨n₇, acc₈, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [sumsq₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sumsq` meets its contract: every call of `sumsq` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sumsq₆_correct : sumsq₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sumsq₆_fn]) (.cons .nil sumsq₆_body) (by simp)

/-- The proof obligation of the top-level expression `((sumsq 10) 0)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sumsq₆_fn] (.app (.app (.var ⟨6, "sumsq"⟩) (.int 10)) (.int 0)) (fun _ _ => True) [(⟨6, "sumsq"⟩, sumsq₆_fn.clos)] μ := by
  simp [sumsq₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `((sumsq 10) 0)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨6, "sumsq"⟩) (.int 10)) (.int 0)) (fun _ _ => True) [(⟨6, "sumsq"⟩, sumsq₆_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sumsq₆_fn]) (.cons .nil sumsq₆_body) (top1_wp μ)
