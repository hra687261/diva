import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec sum n = ...`, with its contract. -/
def sum₆_fn : RecFun where
  name := ⟨6, "sum"⟩
  recursive := true
  x := ⟨7, "n"⟩
  body := (.ite (.binop .le (.var ⟨7, "n"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨7, "n"⟩) (.app (.var ⟨6, "sum"⟩) (.binop .sub (.var ⟨7, "n"⟩) (.int 1)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (n₇ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) (r₈ : Int), arg0 = .int n₇ ∧ res = .int r₈ ∧ ((r₈ ≥ 0) ∧ (r₈ ≥ n₇))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₆_body : sum₆_fn.BodyOk .none [sum₆_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  simp [sum₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₆_correct : sum₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₆_fn]) (.cons .nil sum₆_body) (by simp)

/-- The proof obligation of the top-level expression `(sum 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum₆_fn] (.app (.var ⟨6, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨6, "sum"⟩, sum₆_fn.clos)] μ := by
  simp [sum₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(sum 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨6, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨6, "sum"⟩, sum₆_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₆_fn]) (.cons .nil sum₆_body) (top1_wp μ)
