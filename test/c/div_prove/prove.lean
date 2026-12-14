import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let share a = ...`, with its contract. -/
def share₁₁_fn : RecFun where
  name := ⟨11, "share"⟩
  recursive := false
  x := ⟨8, "a"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 100) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "a"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₈ : Int), arg0 = .int a₈ ∧ (isSInt32 a₈) ∧ ((0 ≤ a₈) ∧ (a₈ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₈ : Int) (result₁₂ : Int), arg0 = .int a₈ ∧ res = .int result₁₂ ∧ (isSInt32 result₁₂) ∧ ((0 ≤ result₁₂) ∧ (result₁₂ ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `share`. If the proof fails, write one by hand. -/
theorem share₁₁_body : share₁₁_fn.BodyOk .none [share₁₁_fn] := by
  intro va μ ⟨a₈, hva, hpre⟩
  subst hva
  simp [share₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `share` meets its contract: every call of `share` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem share₁₁_correct : share₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [share₁₁_fn]) (.cons .nil share₁₁_body) (by simp)

/-- The proof obligation of the top-level expression `(share 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [share₁₁_fn] (.app (.var ⟨11, "share"⟩) (.int 3)) (fun _ _ => True) [(⟨11, "share"⟩, share₁₁_fn.clos)] μ := by
  simp [share₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(share 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨11, "share"⟩) (.int 3)) (fun _ _ => True) [(⟨11, "share"⟩, share₁₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [share₁₁_fn]) (.cons .nil share₁₁_body) (top1_wp μ)
