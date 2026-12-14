import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 13 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₁₄ : Int) (s₁₅ : Int) (n₇ : Int), arg0 = .int i₁₄ ∧ arg1 = .int s₁₅ ∧ ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 100)) ∧ (isSInt32 i₁₄) ∧ (isSInt32 s₁₅)
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₁₉» : Int), res = .int «%result₁₉» ∧ (isSInt32 «%result₁₉») ∧ («%result₁₉» ≥ 0) }
  | _ => none

/-- `let sum n = ...`, with its contract. -/
def sum₁₈_fn : RecFun where
  name := ⟨18, "sum"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨8, "s"⟩ (.int 0) (.letin ⟨11, "%start"⟩ (.int 0) (.letin ⟨12, "%end"⟩ (.var ⟨7, "n"⟩) (.letrec ⟨13, "%loop"⟩ ⟨14, "i"⟩ (.lam ⟨15, "s"⟩ (.ite (.binop .lt (.var ⟨14, "i"⟩) (.var ⟨12, "%end"⟩)) (.letin ⟨17, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨15, "s"⟩) (.var ⟨14, "i"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨13, "%loop"⟩) (.binop .add (.var ⟨14, "i"⟩) (.int 1))) (.var ⟨17, "s"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨9, "s"⟩ (.var ⟨15, "s"⟩) (.var ⟨9, "s"⟩))))) (.app (.app (.var ⟨13, "%loop"⟩) (.var ⟨11, "%start"⟩)) (.var ⟨8, "s"⟩))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) («%result₁₉» : Int), arg0 = .int n₇ ∧ res = .int «%result₁₉» ∧ (isSInt32 «%result₁₉») ∧ («%result₁₉» ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₁₈_body : sum₁₈_fn.BodyOk loopContracts [sum₁₈_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  simp [sum₁₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₁₈_correct : sum₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum₁₈_fn]) (.cons .nil sum₁₈_body) (by simp)

/-- The proof obligation of the top-level expression `(sum 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [sum₁₈_fn] (.app (.var ⟨18, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨18, "sum"⟩, sum₁₈_fn.clos)] μ := by
  simp [sum₁₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(sum 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨18, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨18, "sum"⟩, sum₁₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [sum₁₈_fn]) (.cons .nil sum₁₈_body) (top1_wp μ)
