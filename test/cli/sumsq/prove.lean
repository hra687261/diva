import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec sumsq n acc = ...`, with the contract that the analysis infers (`diva hints`). -/
def sumsq₇_fn : RecFun where
  name := ⟨7, "sumsq"⟩
  recursive := true
  x := ⟨8, "n"⟩
  rest := [⟨9, "acc"⟩]
  body := (.ite (.binop .eq (.var ⟨8, "n"⟩) (.int 0)) (.var ⟨9, "acc"⟩) (.letin ⟨10, "acc"⟩ (.binop .add (.var ⟨9, "acc"⟩) (.binop .mul (.var ⟨8, "n"⟩) (.var ⟨8, "n"⟩))) (.ite (.binop .lt (.var ⟨10, "acc"⟩) (.int 0)) (.int 0) (.app (.app (.var ⟨7, "sumsq"⟩) (.binop .sub (.var ⟨8, "n"⟩) (.int 1))) (.var ⟨10, "acc"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (n₈ : Int) (acc₉ : Int), arg0 = .int n₈ ∧ arg1 = .int acc₉ ∧ (n₈ ≥ 0) ∧ (n₈ ≤ 10) ∧ (acc₉ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (n₈ : Int) (acc₉ : Int) (result₅ : Int), arg0 = .int n₈ ∧ arg1 = .int acc₉ ∧ res = .int result₅ ∧ (result₅ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sumsq`. If the proof fails, write one by hand. -/
theorem sumsq₇_body : sumsq₇_fn.BodyOk .none [sumsq₇_fn] := by
  intro va0 va1 μ ⟨n₈, acc₉, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [sumsq₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sumsq` meets its contract: every call of `sumsq` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sumsq₇_correct : sumsq₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sumsq₇_fn]) (.cons .nil sumsq₇_body) (by simp)

/-- The proof obligation of the top-level expression `((sumsq 10) 0)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sumsq₇_fn] (.app (.app (.var ⟨7, "sumsq"⟩) (.int 10)) (.int 0)) (fun _ _ => True) [(⟨7, "sumsq"⟩, sumsq₇_fn.clos)] μ := by
  simp [sumsq₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `((sumsq 10) 0)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨7, "sumsq"⟩) (.int 10)) (.int 0)) (fun _ _ => True) [(⟨7, "sumsq"⟩, sumsq₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sumsq₇_fn]) (.cons .nil sumsq₇_body) (top1_wp μ)
