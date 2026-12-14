import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 22 => some <| fun _ => {
      pre := fun
        | [arg0], μ => ∃ (count₇ : Int) (total₈ : Int), μ[0]? = some [.int count₇] ∧ μ[1]? = some [.int total₈] ∧ arg0 = .unit ∧ (total₈ ≥ 0) ∧ (isSInt32 count₇) ∧ (isSInt32 total₈)
        | _, _ => False
      post := fun _ μ _ μ' => ∃ (count₇ : Int) (total₈ : Int), μ'[0]? = some [.int count₇] ∧ μ'[1]? = some [.int total₈] ∧ μ'[0]? = μ[0]? ∧ (isSInt32 count₇) ∧ (isSInt32 total₈) ∧ (total₈ = 0) }
  | _ => none

/-- `let tick _ = ...`, with its contract. -/
def tick₁₂_fn : RecFun where
  name := ⟨12, "tick"⟩
  recursive := false
  x := ⟨9, "_"⟩
  body := (.letin ⟨11, "_"⟩ (.assign (.var ⟨7, "count"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨7, "count"⟩)) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) .unit)
  ρ := [(⟨8, "total"⟩, (.ref 1)), (⟨7, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₇ : Int) (total₈ : Int), μ[0]? = some [.int count₇] ∧ μ[1]? = some [.int total₈] ∧ arg0 = .unit ∧ (isSInt32 count₇) ∧ (isSInt32 total₈) ∧ ((0 ≤ count₇) ∧ (count₇ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₇ : Int) (total₈ : Int), μ'[0]? = some [.int count₇] ∧ μ'[1]? = some [.int total₈] ∧ μ'[1]? = μ[1]? ∧ arg0 = .unit ∧ (isSInt32 count₇) ∧ (isSInt32 total₈) ∧ (count₇ ≥ 1)
      | _, _, _, _ => False }

/-- The proof obligation of `tick`. If the proof fails, write one by hand. -/
theorem tick₁₂_body : tick₁₂_fn.BodyOk loopContracts [tick₁₂_fn] := by
  intro va μ ⟨count₇, total₈, hg0, hg1, hva, hpre⟩
  subst hva
  simp [tick₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_omega

/-- `tick` meets its contract: every call of `tick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tick₁₂_correct : tick₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tick₁₂_fn]) (.cons .nil tick₁₂_body) (by simp)

/-- `let add v = ...`, with its contract. -/
def add₁₇_fn : RecFun where
  name := ⟨17, "add"⟩
  recursive := false
  x := ⟨14, "v"⟩
  body := (.letin ⟨16, "_"⟩ (.assign (.var ⟨8, "total"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨8, "total"⟩)) (.var ⟨14, "v"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.deref (.var ⟨8, "total"⟩)))
  ρ := [(⟨12, "tick"⟩, tick₁₂_fn.clos), (⟨8, "total"⟩, (.ref 1)), (⟨7, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (v₁₄ : Int) (count₇ : Int) (total₈ : Int), μ[0]? = some [.int count₇] ∧ μ[1]? = some [.int total₈] ∧ arg0 = .int v₁₄ ∧ (isSInt32 count₇) ∧ (isSInt32 total₈) ∧ (isSInt32 v₁₄) ∧ ((0 ≤ v₁₄) ∧ ((v₁₄ ≤ 100) ∧ ((0 ≤ total₈) ∧ (total₈ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (v₁₄ : Int) (result₁₈ : Int) (count₇ : Int) (total₈ : Int), μ'[0]? = some [.int count₇] ∧ μ'[1]? = some [.int total₈] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int v₁₄ ∧ res = .int result₁₈ ∧ (isSInt32 count₇) ∧ (isSInt32 total₈) ∧ (isSInt32 result₁₈) ∧ (result₁₈ = total₈)
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₁₇_body : add₁₇_fn.BodyOk loopContracts [add₁₇_fn, tick₁₂_fn] := by
  intro va μ ⟨v₁₄, count₇, total₈, hg0, hg1, hva, hpre⟩
  subst hva
  simp [add₁₇_fn, tick₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₁₇_correct : add₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [add₁₇_fn, tick₁₂_fn]) (.cons (.cons .nil tick₁₂_body) add₁₇_body) (by simp)

/-- `let reset _ = ...`, with its contract. -/
def reset₂₈_fn : RecFun where
  name := ⟨28, "reset"⟩
  recursive := false
  x := ⟨19, "_"⟩
  body := (.letrec ⟨22, "%loop"⟩ ⟨23, "_"⟩ (.ite (.binop .ne (.deref (.var ⟨8, "total"⟩)) (.int 0)) (.letin ⟨27, "_"⟩ (.ite (.binop .gt (.deref (.var ⟨8, "total"⟩)) (.int 0)) (.letin ⟨25, "_"⟩ (.assign (.var ⟨8, "total"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.deref (.var ⟨8, "total"⟩)) (.int 1)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) .unit) (.letin ⟨26, "_"⟩ (.assign (.var ⟨8, "total"⟩) (.int 0)) .unit)) (.app (.var ⟨22, "%loop"⟩) .unit)) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨20, "_"⟩ .unit .unit))) (.app (.var ⟨22, "%loop"⟩) .unit))
  ρ := [(⟨17, "add"⟩, add₁₇_fn.clos), (⟨12, "tick"⟩, tick₁₂_fn.clos), (⟨8, "total"⟩, (.ref 1)), (⟨7, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₇ : Int) (total₈ : Int), μ[0]? = some [.int count₇] ∧ μ[1]? = some [.int total₈] ∧ arg0 = .unit ∧ (isSInt32 count₇) ∧ (isSInt32 total₈) ∧ (total₈ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₇ : Int) (total₈ : Int), μ'[0]? = some [.int count₇] ∧ μ'[1]? = some [.int total₈] ∧ μ'[0]? = μ[0]? ∧ arg0 = .unit ∧ (isSInt32 count₇) ∧ (isSInt32 total₈) ∧ (total₈ = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `reset`. If the proof fails, write one by hand. -/
theorem reset₂₈_body : reset₂₈_fn.BodyOk loopContracts [reset₂₈_fn, add₁₇_fn, tick₁₂_fn] := by
  intro va μ ⟨count₇, total₈, hg0, hg1, hva, hpre⟩
  subst hva
  simp [reset₂₈_fn, add₁₇_fn, tick₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_subst_omega

/-- `reset` meets its contract: every call of `reset` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem reset₂₈_correct : reset₂₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [reset₂₈_fn, add₁₇_fn, tick₁₂_fn]) (.cons (.cons (.cons .nil tick₁₂_body) add₁₇_body) reset₂₈_body) (by simp)

/-- `let twice _ = ...`, with its contract. -/
def twice₃₃_fn : RecFun where
  name := ⟨33, "twice"⟩
  recursive := false
  x := ⟨30, "_"⟩
  body := (.letin ⟨31, "_"⟩ (.app (.var ⟨12, "tick"⟩) .unit) (.letin ⟨32, "_"⟩ (.app (.var ⟨12, "tick"⟩) .unit) .unit))
  ρ := [(⟨28, "reset"⟩, reset₂₈_fn.clos), (⟨17, "add"⟩, add₁₇_fn.clos), (⟨12, "tick"⟩, tick₁₂_fn.clos), (⟨8, "total"⟩, (.ref 1)), (⟨7, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₇ : Int) (total₈ : Int), μ[0]? = some [.int count₇] ∧ μ[1]? = some [.int total₈] ∧ arg0 = .unit ∧ (isSInt32 count₇) ∧ (isSInt32 total₈) ∧ ((0 ≤ count₇) ∧ (count₇ < 50))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₇ : Int) (total₈ : Int), μ'[0]? = some [.int count₇] ∧ μ'[1]? = some [.int total₈] ∧ μ'[1]? = μ[1]? ∧ arg0 = .unit ∧ (isSInt32 count₇) ∧ (isSInt32 total₈)
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₃₃_body : twice₃₃_fn.BodyOk loopContracts [twice₃₃_fn, reset₂₈_fn, add₁₇_fn, tick₁₂_fn] := by
  intro va μ ⟨count₇, total₈, hg0, hg1, hva, hpre⟩
  subst hva
  simp [twice₃₃_fn, reset₂₈_fn, add₁₇_fn, tick₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₃₃_correct : twice₃₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₃₃_fn, reset₂₈_fn, add₁₇_fn, tick₁₂_fn]) (.cons (.cons (.cons (.cons .nil tick₁₂_body) add₁₇_body) reset₂₈_body) twice₃₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (tick ()) in (let _ = (reset ()) in (let %r = (!count + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp loopContracts [twice₃₃_fn, reset₂₈_fn, add₁₇_fn, tick₁₂_fn] (.letin ⟨35, "_"⟩ (.app (.var ⟨12, "tick"⟩) .unit) (.letin ⟨36, "_"⟩ (.app (.var ⟨28, "reset"⟩) .unit) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨7, "count"⟩)) (.deref (.var ⟨8, "total"⟩))) (.letin ⟨37, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨33, "twice"⟩, twice₃₃_fn.clos), (⟨28, "reset"⟩, reset₂₈_fn.clos), (⟨17, "add"⟩, add₁₇_fn.clos), (⟨12, "tick"⟩, tick₁₂_fn.clos), (⟨8, "total"⟩, (.ref 1)), (⟨7, "count"⟩, (.ref 0))] [[(.int 10)], [(.int 0)]] := by
  simp [twice₃₃_fn, reset₂₈_fn, add₁₇_fn, tick₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let _ = (tick ()) in (let _ = (reset ()) in (let %r = (!count + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨35, "_"⟩ (.app (.var ⟨12, "tick"⟩) .unit) (.letin ⟨36, "_"⟩ (.app (.var ⟨28, "reset"⟩) .unit) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨7, "count"⟩)) (.deref (.var ⟨8, "total"⟩))) (.letin ⟨37, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨33, "twice"⟩, twice₃₃_fn.clos), (⟨28, "reset"⟩, reset₂₈_fn.clos), (⟨17, "add"⟩, add₁₇_fn.clos), (⟨12, "tick"⟩, tick₁₂_fn.clos), (⟨8, "total"⟩, (.ref 1)), (⟨7, "count"⟩, (.ref 0))] [[(.int 10)], [(.int 0)]] :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₃₃_fn, reset₂₈_fn, add₁₇_fn, tick₁₂_fn]) (.cons (.cons (.cons (.cons .nil tick₁₂_body) add₁₇_body) reset₂₈_body) twice₃₃_body) top1_wp
