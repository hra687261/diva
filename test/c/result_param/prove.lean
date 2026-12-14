import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next result = ...`, with its contract. -/
def next₉_fn : RecFun where
  name := ⟨9, "next"⟩
  recursive := false
  x := ⟨7, "result"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "result"⟩) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (result₇ : Int), arg0 = .int result₇ ∧ (isSInt32 result₇) ∧ ((0 ≤ result₇) ∧ (result₇ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (result₇ : Int) (result₁₀ : Int), arg0 = .int result₇ ∧ res = .int result₁₀ ∧ (isSInt32 result₁₀) ∧ (result₁₀ = (result₇ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₉_body : next₉_fn.BodyOk .none [next₉_fn] := by
  intro va μ ⟨result₇, hva, hpre⟩
  subst hva
  simp [next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₉_correct : next₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₉_fn]) (.cons .nil next₉_body) (by simp)

/-- The proof obligation of the top-level expression `(next 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₉_fn] (.app (.var ⟨9, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨9, "next"⟩, next₉_fn.clos)] μ := by
  simp [next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(next 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨9, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨9, "next"⟩, next₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₉_fn]) (.cons .nil next₉_body) (top1_wp μ)
