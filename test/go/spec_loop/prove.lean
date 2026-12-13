import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 10 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₁₁ : Int) (n₆ : Int), arg0 = .int i₁₁ ∧ ρ.lookup ⟨6, "n"⟩ = some (.int n₆) ∧ (isSInt32 n₆) ∧ ((0 ≤ n₆) ∧ (n₆ ≤ 1000)) ∧ (isSInt32 i₁₁) ∧ ((0 ≤ i₁₁) ∧ (i₁₁ ≤ n₆))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₆ : Int) («%result₁₅» : Int), ρ.lookup ⟨6, "n"⟩ = some (.int n₆) ∧ res = .int «%result₁₅» ∧ (isSInt32 «%result₁₅») ∧ («%result₁₅» = n₆) }
  | _ => none

/-- `let count n = ...`, with its contract. -/
def count₁₄_fn : RecFun where
  name := ⟨14, "count"⟩
  recursive := false
  x := ⟨6, "n"⟩
  body := (.letin ⟨7, "i"⟩ (.int 0) (.letrec ⟨10, "%loop"⟩ ⟨11, "i"⟩ (.ite (.binop .lt (.var ⟨11, "i"⟩) (.var ⟨6, "n"⟩)) (.letin ⟨13, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨11, "i"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨10, "%loop"⟩) (.var ⟨13, "i"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨8, "i"⟩ (.var ⟨11, "i"⟩) (.var ⟨8, "i"⟩)))) (.app (.var ⟨10, "%loop"⟩) (.var ⟨7, "i"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₆ : Int), arg0 = .int n₆ ∧ (isSInt32 n₆) ∧ ((0 ≤ n₆) ∧ (n₆ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₆ : Int) («%result₁₅» : Int), arg0 = .int n₆ ∧ res = .int «%result₁₅» ∧ (isSInt32 «%result₁₅») ∧ («%result₁₅» = n₆)
      | _, _, _, _ => False }

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₁₄_body : count₁₄_fn.BodyOk loopContracts [count₁₄_fn] := by
  intro va μ ⟨n₆, hva, hpre⟩
  subst hva
  simp [count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₁₄_correct : count₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [count₁₄_fn]) (.cons .nil count₁₄_body) (by simp)

/-- The proof obligation of the top-level expression `(count 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [count₁₄_fn] (.app (.var ⟨14, "count"⟩) (.int 5)) (fun _ _ => True) [(⟨14, "count"⟩, count₁₄_fn.clos)] μ := by
  simp [count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(count 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨14, "count"⟩) (.int 5)) (fun _ _ => True) [(⟨14, "count"⟩, count₁₄_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [count₁₄_fn]) (.cons .nil count₁₄_body) (top1_wp μ)
