import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 5 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ («%i₆» : Int) (s₇ : Int) (n₀ : Int), arg0 = .int «%i₆» ∧ arg1 = .int s₇ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 «%i₆») ∧ (isSInt32 s₇) ∧ (((0 ≤ «%i₆») ∧ («%i₆» ≤ n₀)) ∧ (s₇ = (2 * «%i₆»)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₀ : Int) («%result₁₄» : Int), ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ res = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») ∧ («%result₁₄» = (2 * n₀)) }
  | _ => none

/-- `let twice n = ...`, with its contract. -/
def twice₁₃_fn : RecFun where
  name := ⟨13, "twice"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "%n"⟩ (.var ⟨0, "n"⟩) (.letrec ⟨5, "%loop"⟩ ⟨6, "%i"⟩ (.lam ⟨7, "s"⟩ (.ite (.binop .lt (.var ⟨6, "%i"⟩) (.var ⟨2, "%n"⟩)) (.letin ⟨8, "i"⟩ (.var ⟨6, "%i"⟩) (.letin ⟨10, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨7, "s"⟩) (.int 2)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨12, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "i"⟩) (.int 100)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨5, "%loop"⟩) (.binop .add (.var ⟨6, "%i"⟩) (.int 1))) (.var ⟨10, "s"⟩))))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨3, "s"⟩ (.var ⟨7, "s"⟩) (.var ⟨3, "s"⟩))))) (.app (.app (.var ⟨5, "%loop"⟩) (.int 0)) (.var ⟨1, "s"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) («%result₁₄» : Int), arg0 = .int n₀ ∧ res = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») ∧ («%result₁₄» = (2 * n₀))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₃_body : twice₁₃_fn.BodyOk loopContracts [twice₁₃_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  simp [twice₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₃_correct : twice₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₃_fn]) (.cons .nil twice₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(twice 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₃_fn] (.app (.var ⟨13, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨13, "twice"⟩, twice₁₃_fn.clos)] μ := by
  simp [twice₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(twice 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨13, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨13, "twice"⟩, twice₁₃_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₃_fn]) (.cons .nil twice₁₃_body) (top1_wp μ)
