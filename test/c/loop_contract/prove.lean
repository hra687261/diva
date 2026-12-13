import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 12 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₁₃ : Int) (s₁₄ : Int) (n₆ : Int), arg0 = .int i₁₃ ∧ arg1 = .int s₁₄ ∧ ρ.lookup ⟨6, "n"⟩ = some (.int n₆) ∧ (isSInt32 n₆) ∧ ((0 ≤ n₆) ∧ (n₆ ≤ 100)) ∧ (isSInt32 i₁₃) ∧ (isSInt32 s₁₄)
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₂₀ : Int), res = .int result₂₀ ∧ (isSInt32 result₂₀) ∧ (result₂₀ ≥ 0) }
  | _ => none

/-- `let sum n = ...`, with its contract. -/
def sum₁₉_fn : RecFun where
  name := ⟨19, "sum"⟩
  recursive := false
  x := ⟨6, "n"⟩
  body := (.letin ⟨7, "s"⟩ (.int 0) (.letin ⟨8, "i"⟩ (.int 0) (.letrec ⟨12, "%loop"⟩ ⟨13, "i"⟩ (.lam ⟨14, "s"⟩ (.ite (.binop .lt (.var ⟨13, "i"⟩) (.var ⟨6, "n"⟩)) (.letin ⟨16, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨14, "s"⟩) (.var ⟨13, "i"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨18, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨13, "i"⟩) (.int 1)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨12, "%loop"⟩) (.var ⟨18, "i"⟩)) (.var ⟨16, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨9, "i"⟩ (.var ⟨13, "i"⟩) (.letin ⟨10, "s"⟩ (.var ⟨14, "s"⟩) (.var ⟨10, "s"⟩)))))) (.app (.app (.var ⟨12, "%loop"⟩) (.var ⟨8, "i"⟩)) (.var ⟨7, "s"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₆ : Int), arg0 = .int n₆ ∧ (isSInt32 n₆) ∧ ((0 ≤ n₆) ∧ (n₆ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₆ : Int) (result₂₀ : Int), arg0 = .int n₆ ∧ res = .int result₂₀ ∧ (isSInt32 result₂₀) ∧ (result₂₀ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₁₉_body : sum₁₉_fn.BodyOk loopContracts [sum₁₉_fn] := by
  intro va μ ⟨n₆, hva, hpre⟩
  subst hva
  simp [sum₁₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₁₉_correct : sum₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum₁₉_fn]) (.cons .nil sum₁₉_body) (by simp)

/-- The proof obligation of the top-level expression `(sum 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [sum₁₉_fn] (.app (.var ⟨19, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨19, "sum"⟩, sum₁₉_fn.clos)] μ := by
  simp [sum₁₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(sum 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨19, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨19, "sum"⟩, sum₁₉_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [sum₁₉_fn]) (.cons .nil sum₁₉_body) (top1_wp μ)
