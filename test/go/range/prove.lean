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
        | [arg0, arg1], _ => ∃ («%i₁₂» : Int) (s₁₃ : Int) (n₆ : Int), arg0 = .int «%i₁₂» ∧ arg1 = .int s₁₃ ∧ ρ.lookup ⟨6, "n"⟩ = some (.int n₆) ∧ (isSInt32 n₆) ∧ ((0 ≤ n₆) ∧ (n₆ ≤ 1000)) ∧ (isSInt32 «%i₁₂») ∧ (isSInt32 s₁₃) ∧ (((0 ≤ «%i₁₂») ∧ («%i₁₂» ≤ n₆)) ∧ (s₁₃ = (2 * «%i₁₂»)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₆ : Int) («%result₂₀» : Int), ρ.lookup ⟨6, "n"⟩ = some (.int n₆) ∧ res = .int «%result₂₀» ∧ (isSInt32 «%result₂₀») ∧ («%result₂₀» = (2 * n₆)) }
  | _ => none

/-- `let twice n = ...`, with its contract. -/
def twice₁₉_fn : RecFun where
  name := ⟨19, "twice"⟩
  recursive := false
  x := ⟨6, "n"⟩
  body := (.letin ⟨7, "s"⟩ (.int 0) (.letin ⟨8, "%n"⟩ (.var ⟨6, "n"⟩) (.letrec ⟨11, "%loop"⟩ ⟨12, "%i"⟩ (.lam ⟨13, "s"⟩ (.ite (.binop .lt (.var ⟨12, "%i"⟩) (.var ⟨8, "%n"⟩)) (.letin ⟨14, "i"⟩ (.var ⟨12, "%i"⟩) (.letin ⟨16, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨13, "s"⟩) (.int 2)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨18, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨14, "i"⟩) (.int 100)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨11, "%loop"⟩) (.binop .add (.var ⟨12, "%i"⟩) (.int 1))) (.var ⟨16, "s"⟩))))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨9, "s"⟩ (.var ⟨13, "s"⟩) (.var ⟨9, "s"⟩))))) (.app (.app (.var ⟨11, "%loop"⟩) (.int 0)) (.var ⟨7, "s"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₆ : Int), arg0 = .int n₆ ∧ (isSInt32 n₆) ∧ ((0 ≤ n₆) ∧ (n₆ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₆ : Int) («%result₂₀» : Int), arg0 = .int n₆ ∧ res = .int «%result₂₀» ∧ (isSInt32 «%result₂₀») ∧ («%result₂₀» = (2 * n₆))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₉_body : twice₁₉_fn.BodyOk loopContracts [twice₁₉_fn] := by
  intro va μ ⟨n₆, hva, hpre⟩
  subst hva
  simp [twice₁₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₉_correct : twice₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₉_fn]) (.cons .nil twice₁₉_body) (by simp)

/-- The proof obligation of the top-level expression `(twice 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₉_fn] (.app (.var ⟨19, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨19, "twice"⟩, twice₁₉_fn.clos)] μ := by
  simp [twice₁₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(twice 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨19, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨19, "twice"⟩, twice₁₉_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₉_fn]) (.cons .nil twice₁₉_body) (top1_wp μ)
