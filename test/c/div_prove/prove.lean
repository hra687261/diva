import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let share a = ...`, with its contract. -/
def share₃_fn : RecFun where
  name := ⟨3, "share"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.int 100) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "a"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ (isSInt32 a₀) ∧ ((0 ≤ a₀) ∧ (a₀ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₀ : Int) (result₄ : Int), arg0 = .int a₀ ∧ res = .int result₄ ∧ (isSInt32 result₄) ∧ ((0 ≤ result₄) ∧ (result₄ ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `share`. If the proof fails, write one by hand. -/
theorem share₃_body : share₃_fn.BodyOk .none [share₃_fn] := by
  intro va μ ⟨a₀, hva, hpre⟩
  subst hva
  simp [share₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `share` meets its contract: every call of `share` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem share₃_correct : share₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [share₃_fn]) (.cons .nil share₃_body) (by simp)

/-- The proof obligation of the top-level expression `(share 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [share₃_fn] (.app (.var ⟨3, "share"⟩) (.int 3)) (fun _ _ => True) [(⟨3, "share"⟩, share₃_fn.clos)] μ := by
  simp [share₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(share 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨3, "share"⟩) (.int 3)) (fun _ _ => True) [(⟨3, "share"⟩, share₃_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [share₃_fn]) (.cons .nil share₃_body) (top1_wp μ)
