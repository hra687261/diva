import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 14 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₁₅ : Int) (s₁₆ : Int) (n₈ : Int), arg0 = .int i₁₅ ∧ arg1 = .int s₁₆ ∧ ρ.lookup ⟨8, "n"⟩ = some (.int n₈) ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 100)) ∧ (isSInt32 i₁₅) ∧ (isSInt32 s₁₆)
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₂₂ : Int), res = .int result₂₂ ∧ (isSInt32 result₂₂) ∧ (result₂₂ ≥ 0) }
  | _ => none

/-- `let sum n = ...`, with its contract. -/
def sum₂₁_fn : RecFun where
  name := ⟨21, "sum"⟩
  recursive := false
  x := ⟨8, "n"⟩
  body := (.letin ⟨9, "s"⟩ (.int 0) (.letin ⟨10, "i"⟩ (.int 0) (.letrec ⟨14, "%loop"⟩ ⟨15, "i"⟩ (.lam ⟨16, "s"⟩ (.ite (.binop .lt (.var ⟨15, "i"⟩) (.var ⟨8, "n"⟩)) (.letin ⟨18, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨16, "s"⟩) (.var ⟨15, "i"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨20, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨15, "i"⟩) (.int 1)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨14, "%loop"⟩) (.var ⟨20, "i"⟩)) (.var ⟨18, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨11, "i"⟩ (.var ⟨15, "i"⟩) (.letin ⟨12, "s"⟩ (.var ⟨16, "s"⟩) (.var ⟨12, "s"⟩)))))) (.app (.app (.var ⟨14, "%loop"⟩) (.var ⟨10, "i"⟩)) (.var ⟨9, "s"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) (result₂₂ : Int), arg0 = .int n₈ ∧ res = .int result₂₂ ∧ (isSInt32 result₂₂) ∧ (result₂₂ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₂₁_body : sum₂₁_fn.BodyOk loopContracts [sum₂₁_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  simp [sum₂₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₂₁_correct : sum₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum₂₁_fn]) (.cons .nil sum₂₁_body) (by simp)

/-- The proof obligation of the top-level expression `(sum 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [sum₂₁_fn] (.app (.var ⟨21, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨21, "sum"⟩, sum₂₁_fn.clos)] μ := by
  simp [sum₂₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(sum 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨21, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨21, "sum"⟩, sum₂₁_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [sum₂₁_fn]) (.cons .nil sum₂₁_body) (top1_wp μ)
