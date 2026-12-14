import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec sum n = ...`, with its contract. -/
def sum₇_fn : RecFun where
  name := ⟨7, "sum"⟩
  recursive := true
  x := ⟨8, "n"⟩
  body := (.ite (.binop .eq (.var ⟨8, "n"⟩) (.int 0)) (.int 0) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨9, "_"⟩ .unit (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "n"⟩) (.app (.var ⟨7, "sum"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨8, "n"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) («%result₁₃» : Int), arg0 = .int n₈ ∧ res = .int «%result₁₃» ∧ (isSInt32 «%result₁₃») ∧ («%result₁₃» ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₇_body : sum₇_fn.BodyOk .none [sum₇_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  simp [sum₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₇_correct : sum₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₇_fn]) (.cons .nil sum₇_body) (by simp)

/-- The proof obligation of the top-level expression `(sum 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum₇_fn] (.app (.var ⟨7, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨7, "sum"⟩, sum₇_fn.clos)] μ := by
  simp [sum₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(sum 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨7, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨7, "sum"⟩, sum₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₇_fn]) (.cons .nil sum₇_body) (top1_wp μ)
