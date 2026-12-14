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
        | [arg0], _ => ∃ (i₁₃ : Int) (n₈ : Int), arg0 = .int i₁₃ ∧ ρ.lookup ⟨8, "n"⟩ = some (.int n₈) ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 1000)) ∧ (isSInt32 i₁₃) ∧ ((0 ≤ i₁₃) ∧ (i₁₃ ≤ n₈))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₈ : Int) («%result₁₇» : Int), ρ.lookup ⟨8, "n"⟩ = some (.int n₈) ∧ res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ («%result₁₇» = n₈) }
  | _ => none

/-- `let count n = ...`, with its contract. -/
def count₁₆_fn : RecFun where
  name := ⟨16, "count"⟩
  recursive := false
  x := ⟨8, "n"⟩
  body := (.letin ⟨9, "i"⟩ (.int 0) (.letrec ⟨12, "%loop"⟩ ⟨13, "i"⟩ (.ite (.binop .lt (.var ⟨13, "i"⟩) (.var ⟨8, "n"⟩)) (.letin ⟨15, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨13, "i"⟩) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨15, "i"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨10, "i"⟩ (.var ⟨13, "i"⟩) (.var ⟨10, "i"⟩)))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨9, "i"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) («%result₁₇» : Int), arg0 = .int n₈ ∧ res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ («%result₁₇» = n₈)
      | _, _, _, _ => False }

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₁₆_body : count₁₆_fn.BodyOk loopContracts [count₁₆_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  simp [count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₁₆_correct : count₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [count₁₆_fn]) (.cons .nil count₁₆_body) (by simp)

/-- The proof obligation of the top-level expression `(count 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [count₁₆_fn] (.app (.var ⟨16, "count"⟩) (.int 5)) (fun _ _ => True) [(⟨16, "count"⟩, count₁₆_fn.clos)] μ := by
  simp [count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(count 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨16, "count"⟩) (.int 5)) (fun _ _ => True) [(⟨16, "count"⟩, count₁₆_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [count₁₆_fn]) (.cons .nil count₁₆_body) (top1_wp μ)
