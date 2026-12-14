import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next result = ...`, with its contract. -/
def next₂_fn : RecFun where
  name := ⟨2, "next"⟩
  recursive := false
  x := ⟨0, "result"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "result"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (result₀ : Int), arg0 = .int result₀ ∧ (isSInt32 result₀) ∧ ((0 ≤ result₀) ∧ (result₀ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (result₀ : Int) (result₃ : Int), arg0 = .int result₀ ∧ res = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (result₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₂_body : next₂_fn.BodyOk .none [next₂_fn] := by
  intro va μ ⟨result₀, hva, hpre⟩
  subst hva
  simp [next₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₂_correct : next₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₂_fn]) (.cons .nil next₂_body) (by simp)

/-- The proof obligation of the top-level expression `(next 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₂_fn] (.app (.var ⟨2, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨2, "next"⟩, next₂_fn.clos)] μ := by
  simp [next₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(next 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨2, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨2, "next"⟩, next₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₂_fn]) (.cons .nil next₂_body) (top1_wp μ)
