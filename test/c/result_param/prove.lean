import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next result = ...`, with its contract. -/
def next₈_fn : RecFun where
  name := ⟨8, "next"⟩
  recursive := false
  x := ⟨6, "result"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "result"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (result₆ : Int), arg0 = .int result₆ ∧ (isSInt32 result₆) ∧ ((0 ≤ result₆) ∧ (result₆ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (result₆ : Int) (result₉ : Int), arg0 = .int result₆ ∧ res = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ = (result₆ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₈_body : next₈_fn.BodyOk .none [next₈_fn] := by
  intro va μ ⟨result₆, hva, hpre⟩
  subst hva
  simp [next₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₈_correct : next₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₈_fn]) (.cons .nil next₈_body) (by simp)

/-- The proof obligation of the top-level expression `(next 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₈_fn] (.app (.var ⟨8, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨8, "next"⟩, next₈_fn.clos)] μ := by
  simp [next₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(next 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨8, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨8, "next"⟩, next₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₈_fn]) (.cons .nil next₈_body) (top1_wp μ)
