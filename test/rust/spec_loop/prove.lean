import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 11 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₁₂ : Int) (n₇ : Int), arg0 = .int i₁₂ ∧ ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000)) ∧ (isSInt32 i₁₂) ∧ ((0 ≤ i₁₂) ∧ (i₁₂ ≤ n₇))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₇ : Int) («%result₁₆» : Int), ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ res = .int «%result₁₆» ∧ (isSInt32 «%result₁₆») ∧ («%result₁₆» = n₇) }
  | _ => none

/-- `let count n = ...`, with its contract. -/
def count₁₅_fn : RecFun where
  name := ⟨15, "count"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨8, "i"⟩ (.int 0) (.letrec ⟨11, "%loop"⟩ ⟨12, "i"⟩ (.ite (.binop .lt (.var ⟨12, "i"⟩) (.var ⟨7, "n"⟩)) (.letin ⟨14, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨12, "i"⟩) (.int 1)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨14, "i"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨9, "i"⟩ (.var ⟨12, "i"⟩) (.var ⟨9, "i"⟩)))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨8, "i"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) («%result₁₆» : Int), arg0 = .int n₇ ∧ res = .int «%result₁₆» ∧ (isSInt32 «%result₁₆») ∧ («%result₁₆» = n₇)
      | _, _, _, _ => False }

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₁₅_body : count₁₅_fn.BodyOk loopContracts [count₁₅_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  simp [count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₁₅_correct : count₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [count₁₅_fn]) (.cons .nil count₁₅_body) (by simp)

/-- The proof obligation of the top-level expression `(count 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [count₁₅_fn] (.app (.var ⟨15, "count"⟩) (.int 5)) (fun _ _ => True) [(⟨15, "count"⟩, count₁₅_fn.clos)] μ := by
  simp [count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(count 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨15, "count"⟩) (.int 5)) (fun _ _ => True) [(⟨15, "count"⟩, count₁₅_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [count₁₅_fn]) (.cons .nil count₁₅_body) (top1_wp μ)
