import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 21 => some <| fun _ => {
      pre := fun
        | [arg0], μ => ∃ (count₆ : Int) (total₇ : Int), μ[0]? = some [.int count₆] ∧ μ[1]? = some [.int total₇] ∧ arg0 = .unit ∧ (total₇ ≥ 0) ∧ (isSInt32 count₆) ∧ (isSInt32 total₇)
        | _, _ => False
      post := fun _ μ _ μ' => ∃ (count₆ : Int) (total₇ : Int), μ'[0]? = some [.int count₆] ∧ μ'[1]? = some [.int total₇] ∧ μ'[0]? = μ[0]? ∧ (isSInt32 count₆) ∧ (isSInt32 total₇) ∧ (total₇ = 0) }
  | _ => none

/-- `let tick _ = ...`, with its contract. -/
def tick₁₁_fn : RecFun where
  name := ⟨11, "tick"⟩
  recursive := false
  x := ⟨8, "_"⟩
  body := (.letin ⟨10, "_"⟩ (.assign (.var ⟨6, "count"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨6, "count"⟩)) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) .unit)
  ρ := [(⟨7, "total"⟩, (.ref 1)), (⟨6, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₆ : Int) (total₇ : Int), μ[0]? = some [.int count₆] ∧ μ[1]? = some [.int total₇] ∧ arg0 = .unit ∧ (isSInt32 count₆) ∧ (isSInt32 total₇) ∧ ((0 ≤ count₆) ∧ (count₆ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₆ : Int) (total₇ : Int), μ'[0]? = some [.int count₆] ∧ μ'[1]? = some [.int total₇] ∧ μ'[1]? = μ[1]? ∧ arg0 = .unit ∧ (isSInt32 count₆) ∧ (isSInt32 total₇) ∧ (count₆ ≥ 1)
      | _, _, _, _ => False }

/-- The proof obligation of `tick`. If the proof fails, write one by hand. -/
theorem tick₁₁_body : tick₁₁_fn.BodyOk loopContracts [tick₁₁_fn] := by
  intro va μ ⟨count₆, total₇, hg0, hg1, hva, hpre⟩
  subst hva
  simp [tick₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_omega

/-- `tick` meets its contract: every call of `tick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tick₁₁_correct : tick₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tick₁₁_fn]) (.cons .nil tick₁₁_body) (by simp)

/-- `let add v = ...`, with its contract. -/
def add₁₆_fn : RecFun where
  name := ⟨16, "add"⟩
  recursive := false
  x := ⟨13, "v"⟩
  body := (.letin ⟨15, "_"⟩ (.assign (.var ⟨7, "total"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨7, "total"⟩)) (.var ⟨13, "v"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.deref (.var ⟨7, "total"⟩)))
  ρ := [(⟨11, "tick"⟩, tick₁₁_fn.clos), (⟨7, "total"⟩, (.ref 1)), (⟨6, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (v₁₃ : Int) (count₆ : Int) (total₇ : Int), μ[0]? = some [.int count₆] ∧ μ[1]? = some [.int total₇] ∧ arg0 = .int v₁₃ ∧ (isSInt32 count₆) ∧ (isSInt32 total₇) ∧ (isSInt32 v₁₃) ∧ ((0 ≤ v₁₃) ∧ ((v₁₃ ≤ 100) ∧ ((0 ≤ total₇) ∧ (total₇ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (v₁₃ : Int) (result₁₇ : Int) (count₆ : Int) (total₇ : Int), μ'[0]? = some [.int count₆] ∧ μ'[1]? = some [.int total₇] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int v₁₃ ∧ res = .int result₁₇ ∧ (isSInt32 count₆) ∧ (isSInt32 total₇) ∧ (isSInt32 result₁₇) ∧ (result₁₇ = total₇)
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₁₆_body : add₁₆_fn.BodyOk loopContracts [add₁₆_fn, tick₁₁_fn] := by
  intro va μ ⟨v₁₃, count₆, total₇, hg0, hg1, hva, hpre⟩
  subst hva
  simp [add₁₆_fn, tick₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₁₆_correct : add₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [add₁₆_fn, tick₁₁_fn]) (.cons (.cons .nil tick₁₁_body) add₁₆_body) (by simp)

/-- `let reset _ = ...`, with its contract. -/
def reset₂₇_fn : RecFun where
  name := ⟨27, "reset"⟩
  recursive := false
  x := ⟨18, "_"⟩
  body := (.letrec ⟨21, "%loop"⟩ ⟨22, "_"⟩ (.ite (.binop .ne (.deref (.var ⟨7, "total"⟩)) (.int 0)) (.letin ⟨26, "_"⟩ (.ite (.binop .gt (.deref (.var ⟨7, "total"⟩)) (.int 0)) (.letin ⟨24, "_"⟩ (.assign (.var ⟨7, "total"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.deref (.var ⟨7, "total"⟩)) (.int 1)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) .unit) (.letin ⟨25, "_"⟩ (.assign (.var ⟨7, "total"⟩) (.int 0)) .unit)) (.app (.var ⟨21, "%loop"⟩) .unit)) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨19, "_"⟩ .unit .unit))) (.app (.var ⟨21, "%loop"⟩) .unit))
  ρ := [(⟨16, "add"⟩, add₁₆_fn.clos), (⟨11, "tick"⟩, tick₁₁_fn.clos), (⟨7, "total"⟩, (.ref 1)), (⟨6, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₆ : Int) (total₇ : Int), μ[0]? = some [.int count₆] ∧ μ[1]? = some [.int total₇] ∧ arg0 = .unit ∧ (isSInt32 count₆) ∧ (isSInt32 total₇) ∧ (total₇ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₆ : Int) (total₇ : Int), μ'[0]? = some [.int count₆] ∧ μ'[1]? = some [.int total₇] ∧ μ'[0]? = μ[0]? ∧ arg0 = .unit ∧ (isSInt32 count₆) ∧ (isSInt32 total₇) ∧ (total₇ = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `reset`. If the proof fails, write one by hand. -/
theorem reset₂₇_body : reset₂₇_fn.BodyOk loopContracts [reset₂₇_fn, add₁₆_fn, tick₁₁_fn] := by
  intro va μ ⟨count₆, total₇, hg0, hg1, hva, hpre⟩
  subst hva
  simp [reset₂₇_fn, add₁₆_fn, tick₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_subst_omega

/-- `reset` meets its contract: every call of `reset` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem reset₂₇_correct : reset₂₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [reset₂₇_fn, add₁₆_fn, tick₁₁_fn]) (.cons (.cons (.cons .nil tick₁₁_body) add₁₆_body) reset₂₇_body) (by simp)

/-- `let twice _ = ...`, with its contract. -/
def twice₃₂_fn : RecFun where
  name := ⟨32, "twice"⟩
  recursive := false
  x := ⟨29, "_"⟩
  body := (.letin ⟨30, "_"⟩ (.app (.var ⟨11, "tick"⟩) .unit) (.letin ⟨31, "_"⟩ (.app (.var ⟨11, "tick"⟩) .unit) .unit))
  ρ := [(⟨27, "reset"⟩, reset₂₇_fn.clos), (⟨16, "add"⟩, add₁₆_fn.clos), (⟨11, "tick"⟩, tick₁₁_fn.clos), (⟨7, "total"⟩, (.ref 1)), (⟨6, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₆ : Int) (total₇ : Int), μ[0]? = some [.int count₆] ∧ μ[1]? = some [.int total₇] ∧ arg0 = .unit ∧ (isSInt32 count₆) ∧ (isSInt32 total₇) ∧ ((0 ≤ count₆) ∧ (count₆ < 50))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₆ : Int) (total₇ : Int), μ'[0]? = some [.int count₆] ∧ μ'[1]? = some [.int total₇] ∧ μ'[1]? = μ[1]? ∧ arg0 = .unit ∧ (isSInt32 count₆) ∧ (isSInt32 total₇)
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₃₂_body : twice₃₂_fn.BodyOk loopContracts [twice₃₂_fn, reset₂₇_fn, add₁₆_fn, tick₁₁_fn] := by
  intro va μ ⟨count₆, total₇, hg0, hg1, hva, hpre⟩
  subst hva
  simp [twice₃₂_fn, reset₂₇_fn, add₁₆_fn, tick₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₃₂_correct : twice₃₂_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₃₂_fn, reset₂₇_fn, add₁₆_fn, tick₁₁_fn]) (.cons (.cons (.cons (.cons .nil tick₁₁_body) add₁₆_body) reset₂₇_body) twice₃₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (tick ()) in (let _ = (reset ()) in (let %r = (!count + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp loopContracts [twice₃₂_fn, reset₂₇_fn, add₁₆_fn, tick₁₁_fn] (.letin ⟨34, "_"⟩ (.app (.var ⟨11, "tick"⟩) .unit) (.letin ⟨35, "_"⟩ (.app (.var ⟨27, "reset"⟩) .unit) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨6, "count"⟩)) (.deref (.var ⟨7, "total"⟩))) (.letin ⟨36, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨32, "twice"⟩, twice₃₂_fn.clos), (⟨27, "reset"⟩, reset₂₇_fn.clos), (⟨16, "add"⟩, add₁₆_fn.clos), (⟨11, "tick"⟩, tick₁₁_fn.clos), (⟨7, "total"⟩, (.ref 1)), (⟨6, "count"⟩, (.ref 0))] [[(.int 10)], [(.int 0)]] := by
  simp [twice₃₂_fn, reset₂₇_fn, add₁₆_fn, tick₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let _ = (tick ()) in (let _ = (reset ()) in (let %r = (!count + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨34, "_"⟩ (.app (.var ⟨11, "tick"⟩) .unit) (.letin ⟨35, "_"⟩ (.app (.var ⟨27, "reset"⟩) .unit) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨6, "count"⟩)) (.deref (.var ⟨7, "total"⟩))) (.letin ⟨36, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨32, "twice"⟩, twice₃₂_fn.clos), (⟨27, "reset"⟩, reset₂₇_fn.clos), (⟨16, "add"⟩, add₁₆_fn.clos), (⟨11, "tick"⟩, tick₁₁_fn.clos), (⟨7, "total"⟩, (.ref 1)), (⟨6, "count"⟩, (.ref 0))] [[(.int 10)], [(.int 0)]] :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₃₂_fn, reset₂₇_fn, add₁₆_fn, tick₁₁_fn]) (.cons (.cons (.cons (.cons .nil tick₁₁_body) add₁₆_body) reset₂₇_body) twice₃₂_body) top1_wp
