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
        | [arg0], _ => ∃ (c₁₂_0 : Int) (c₁₂_1 : Int) (n₇ : Int), arg0 = .record [.int c₁₂_0, .int c₁₂_1] ∧ ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ isSInt32 c₁₂_0 ∧ isSInt32 c₁₂_1 ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000)) ∧ ((0 ≤ c₁₂_0) ∧ (c₁₂_0 ≤ n₇)) ∧ (c₁₂_1 = (2 * c₁₂_0))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₇ : Int) (result₁₈ : Int), ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ res = .int result₁₈ ∧ (isSInt32 result₁₈) ∧ (result₁₈ = (2 * n₇)) }
  | _ => none

/-- `let twice n = ...`, with its contract. -/
def twice₁₇_fn : RecFun where
  name := ⟨17, "twice"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨8, "c"⟩ (.record [(.int 0), (.int 0)]) (.letrec ⟨11, "%loop"⟩ ⟨12, "c"⟩ (.ite (.binop .lt (.field (.var ⟨12, "c"⟩) 0) (.var ⟨7, "n"⟩)) (.letin ⟨14, "c"⟩ (.setField (.var ⟨12, "c"⟩) 1 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨12, "c"⟩) 1) (.int 2)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨16, "c"⟩ (.setField (.var ⟨14, "c"⟩) 0 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨14, "c"⟩) 0) (.int 1)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨16, "c"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨9, "c"⟩ (.var ⟨12, "c"⟩) (.field (.var ⟨9, "c"⟩) 1)))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨8, "c"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) (result₁₈ : Int), arg0 = .int n₇ ∧ res = .int result₁₈ ∧ (isSInt32 result₁₈) ∧ (result₁₈ = (2 * n₇))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₇_body : twice₁₇_fn.BodyOk loopContracts [twice₁₇_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  simp [twice₁₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₇_correct : twice₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₇_fn]) (.cons .nil twice₁₇_body) (by simp)

/-- The proof obligation of the top-level expression `(twice 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₇_fn] (.app (.var ⟨17, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨17, "twice"⟩, twice₁₇_fn.clos)] μ := by
  simp [twice₁₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(twice 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨17, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨17, "twice"⟩, twice₁₇_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₇_fn]) (.cons .nil twice₁₇_body) (top1_wp μ)
