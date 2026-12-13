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
        | [arg0], _ => ∃ (c₁₁_0 : Int) (c₁₁_1 : Int) (n₆ : Int), arg0 = .record [.int c₁₁_0, .int c₁₁_1] ∧ ρ.lookup ⟨6, "n"⟩ = some (.int n₆) ∧ isSInt32 c₁₁_0 ∧ isSInt32 c₁₁_1 ∧ (isSInt32 n₆) ∧ ((0 ≤ n₆) ∧ (n₆ ≤ 1000)) ∧ ((0 ≤ c₁₁_0) ∧ (c₁₁_0 ≤ n₆)) ∧ (c₁₁_1 = (2 * c₁₁_0))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₆ : Int) (result₁₇ : Int), ρ.lookup ⟨6, "n"⟩ = some (.int n₆) ∧ res = .int result₁₇ ∧ (isSInt32 result₁₇) ∧ (result₁₇ = (2 * n₆)) }
  | _ => none

/-- `let twice n = ...`, with its contract. -/
def twice₁₆_fn : RecFun where
  name := ⟨16, "twice"⟩
  recursive := false
  x := ⟨6, "n"⟩
  body := (.letin ⟨7, "c"⟩ (.recordOf [(.int 0), (.int 0)]) (.letrec ⟨10, "%loop"⟩ ⟨11, "c"⟩ (.ite (.binop .lt (.field (.var ⟨11, "c"⟩) 0) (.var ⟨6, "n"⟩)) (.letin ⟨13, "c"⟩ (.setField (.var ⟨11, "c"⟩) 1 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨11, "c"⟩) 1) (.int 2)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨15, "c"⟩ (.setField (.var ⟨13, "c"⟩) 0 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨13, "c"⟩) 0) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.app (.var ⟨10, "%loop"⟩) (.var ⟨15, "c"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨8, "c"⟩ (.var ⟨11, "c"⟩) (.field (.var ⟨8, "c"⟩) 1)))) (.app (.var ⟨10, "%loop"⟩) (.var ⟨7, "c"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₆ : Int), arg0 = .int n₆ ∧ (isSInt32 n₆) ∧ ((0 ≤ n₆) ∧ (n₆ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₆ : Int) (result₁₇ : Int), arg0 = .int n₆ ∧ res = .int result₁₇ ∧ (isSInt32 result₁₇) ∧ (result₁₇ = (2 * n₆))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₆_body : twice₁₆_fn.BodyOk loopContracts [twice₁₆_fn] := by
  intro va μ ⟨n₆, hva, hpre⟩
  subst hva
  simp [twice₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₆_correct : twice₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₆_fn]) (.cons .nil twice₁₆_body) (by simp)

/-- The proof obligation of the top-level expression `(twice 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₆_fn] (.app (.var ⟨16, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨16, "twice"⟩, twice₁₆_fn.clos)] μ := by
  simp [twice₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(twice 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨16, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨16, "twice"⟩, twice₁₆_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₆_fn]) (.cons .nil twice₁₆_body) (top1_wp μ)
