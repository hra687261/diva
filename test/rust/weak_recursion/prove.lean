import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec sum n = ...`, with its contract. -/
def sum₀_fn : RecFun where
  name := ⟨0, "sum"⟩
  recursive := true
  x := ⟨1, "n"⟩
  body := (.ite (.binop .eq (.var ⟨1, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨2, "_"⟩ .unit (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "n"⟩) (.app (.var ⟨0, "sum"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨1, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁ : Int), arg0 = .int n₁ ∧ (isSInt32 n₁) ∧ ((0 ≤ n₁) ∧ (n₁ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁ : Int) («%result₆» : Int), arg0 = .int n₁ ∧ res = .int «%result₆» ∧ (isSInt32 «%result₆») ∧ («%result₆» ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₀_body : sum₀_fn.BodyOk .none [sum₀_fn] := by
  intro va μ ⟨n₁, hva, hpre⟩
  subst hva
  simp [sum₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₀_correct : sum₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₀_fn]) (.cons .nil sum₀_body) (by simp)

/-- The proof obligation of the top-level expression `(sum 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum₀_fn] (.app (.var ⟨0, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨0, "sum"⟩, sum₀_fn.clos)] μ := by
  simp [sum₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(sum 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨0, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨0, "sum"⟩, sum₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₀_fn]) (.cons .nil sum₀_body) (top1_wp μ)
