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
        | [arg0, arg1], _ => ∃ («%i₁₄» : Int) (s₁₅ : Int) (n₈ : Int), arg0 = .int «%i₁₄» ∧ arg1 = .int s₁₅ ∧ ρ.lookup ⟨8, "n"⟩ = some (.int n₈) ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 1000)) ∧ (isSInt32 «%i₁₄») ∧ (isSInt32 s₁₅) ∧ (((0 ≤ «%i₁₄») ∧ («%i₁₄» ≤ n₈)) ∧ (s₁₅ = (2 * «%i₁₄»)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₈ : Int) («%result₂₂» : Int), ρ.lookup ⟨8, "n"⟩ = some (.int n₈) ∧ res = .int «%result₂₂» ∧ (isSInt32 «%result₂₂») ∧ («%result₂₂» = (2 * n₈)) }
  | _ => none

/-- `let twice n = ...`, with its contract. -/
def twice₂₁_fn : RecFun where
  name := ⟨21, "twice"⟩
  recursive := false
  x := ⟨8, "n"⟩
  body := (.letin ⟨9, "s"⟩ (.int 0) (.letin ⟨10, "%n"⟩ (.var ⟨8, "n"⟩) (.letrec ⟨13, "%loop"⟩ ⟨14, "%i"⟩ (.lam ⟨15, "s"⟩ (.ite (.binop .lt (.var ⟨14, "%i"⟩) (.var ⟨10, "%n"⟩)) (.letin ⟨16, "i"⟩ (.var ⟨14, "%i"⟩) (.letin ⟨18, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨15, "s"⟩) (.int 2)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨20, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨16, "i"⟩) (.int 100)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨13, "%loop"⟩) (.binop .add (.var ⟨14, "%i"⟩) (.int 1))) (.var ⟨18, "s"⟩))))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨11, "s"⟩ (.var ⟨15, "s"⟩) (.var ⟨11, "s"⟩))))) (.app (.app (.var ⟨13, "%loop"⟩) (.int 0)) (.var ⟨9, "s"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) («%result₂₂» : Int), arg0 = .int n₈ ∧ res = .int «%result₂₂» ∧ (isSInt32 «%result₂₂») ∧ («%result₂₂» = (2 * n₈))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₁_body : twice₂₁_fn.BodyOk loopContracts [twice₂₁_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  simp [twice₂₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₁_correct : twice₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₁_fn]) (.cons .nil twice₂₁_body) (by simp)

/-- The proof obligation of the top-level expression `(twice 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₂₁_fn] (.app (.var ⟨21, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨21, "twice"⟩, twice₂₁_fn.clos)] μ := by
  simp [twice₂₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(twice 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨21, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨21, "twice"⟩, twice₂₁_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₂₁_fn]) (.cons .nil twice₂₁_body) (top1_wp μ)
