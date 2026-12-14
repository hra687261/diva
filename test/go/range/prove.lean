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
        | [arg0, arg1], _ => ∃ («%i₁₃» : Int) (s₁₄ : Int) (n₇ : Int), arg0 = .int «%i₁₃» ∧ arg1 = .int s₁₄ ∧ ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000)) ∧ (isSInt32 «%i₁₃») ∧ (isSInt32 s₁₄) ∧ (((0 ≤ «%i₁₃») ∧ («%i₁₃» ≤ n₇)) ∧ (s₁₄ = (2 * «%i₁₃»)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₇ : Int) («%result₂₁» : Int), ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ res = .int «%result₂₁» ∧ (isSInt32 «%result₂₁») ∧ («%result₂₁» = (2 * n₇)) }
  | _ => none

/-- `let twice n = ...`, with its contract. -/
def twice₂₀_fn : RecFun where
  name := ⟨20, "twice"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨8, "s"⟩ (.int 0) (.letin ⟨9, "%n"⟩ (.var ⟨7, "n"⟩) (.letrec ⟨12, "%loop"⟩ ⟨13, "%i"⟩ (.lam ⟨14, "s"⟩ (.ite (.binop .lt (.var ⟨13, "%i"⟩) (.var ⟨9, "%n"⟩)) (.letin ⟨15, "i"⟩ (.var ⟨13, "%i"⟩) (.letin ⟨17, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨14, "s"⟩) (.int 2)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨19, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨15, "i"⟩) (.int 100)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨12, "%loop"⟩) (.binop .add (.var ⟨13, "%i"⟩) (.int 1))) (.var ⟨17, "s"⟩))))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨10, "s"⟩ (.var ⟨14, "s"⟩) (.var ⟨10, "s"⟩))))) (.app (.app (.var ⟨12, "%loop"⟩) (.int 0)) (.var ⟨8, "s"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) («%result₂₁» : Int), arg0 = .int n₇ ∧ res = .int «%result₂₁» ∧ (isSInt32 «%result₂₁») ∧ («%result₂₁» = (2 * n₇))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₀_body : twice₂₀_fn.BodyOk loopContracts [twice₂₀_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  simp [twice₂₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₀_correct : twice₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₀_fn]) (.cons .nil twice₂₀_body) (by simp)

/-- The proof obligation of the top-level expression `(twice 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₂₀_fn] (.app (.var ⟨20, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨20, "twice"⟩, twice₂₀_fn.clos)] μ := by
  simp [twice₂₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(twice 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨20, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨20, "twice"⟩, twice₂₀_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₂₀_fn]) (.cons .nil twice₂₀_body) (top1_wp μ)
