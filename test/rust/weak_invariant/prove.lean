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
        | [arg0, arg1], _ => ∃ (i₁₅ : Int) (s₁₆ : Int) (n₈ : Int), arg0 = .int i₁₅ ∧ arg1 = .int s₁₆ ∧ ρ.lookup ⟨8, "n"⟩ = some (.int n₈) ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 1000)) ∧ (isSInt32 i₁₅) ∧ (isSInt32 s₁₆) ∧ ((0 ≤ i₁₅) ∧ (i₁₅ ≤ n₈))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₈ : Int) («%result₂₀» : Int), ρ.lookup ⟨8, "n"⟩ = some (.int n₈) ∧ res = .int «%result₂₀» ∧ (isSInt32 «%result₂₀») ∧ («%result₂₀» = (2 * n₈)) }
  | _ => none

/-- `let twice n = ...`, with its contract. -/
def twice₁₉_fn : RecFun where
  name := ⟨19, "twice"⟩
  recursive := false
  x := ⟨8, "n"⟩
  body := (.letin ⟨9, "s"⟩ (.int 0) (.letin ⟨12, "%start"⟩ (.int 0) (.letin ⟨13, "%end"⟩ (.var ⟨8, "n"⟩) (.letrec ⟨14, "%loop"⟩ ⟨15, "i"⟩ (.lam ⟨16, "s"⟩ (.ite (.binop .lt (.var ⟨15, "i"⟩) (.var ⟨13, "%end"⟩)) (.letin ⟨18, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨16, "s"⟩) (.int 2)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨14, "%loop"⟩) (.binop .add (.var ⟨15, "i"⟩) (.int 1))) (.var ⟨18, "s"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨10, "s"⟩ (.var ⟨16, "s"⟩) (.var ⟨10, "s"⟩))))) (.app (.app (.var ⟨14, "%loop"⟩) (.var ⟨12, "%start"⟩)) (.var ⟨9, "s"⟩))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) («%result₂₀» : Int), arg0 = .int n₈ ∧ res = .int «%result₂₀» ∧ (isSInt32 «%result₂₀») ∧ («%result₂₀» = (2 * n₈))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₉_body : twice₁₉_fn.BodyOk loopContracts [twice₁₉_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  simp [twice₁₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₉_correct : twice₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₉_fn]) (.cons .nil twice₁₉_body) (by simp)

/-- The proof obligation of the top-level expression `(twice 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₉_fn] (.app (.var ⟨19, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨19, "twice"⟩, twice₁₉_fn.clos)] μ := by
  simp [twice₁₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(twice 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨19, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨19, "twice"⟩, twice₁₉_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₉_fn]) (.cons .nil twice₁₉_body) (top1_wp μ)
