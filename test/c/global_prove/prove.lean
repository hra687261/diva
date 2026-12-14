import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 23 => some <| fun _ => {
      pre := fun
        | [arg0], μ => ∃ (count₈ : Int) (total₉ : Int), μ[0]? = some [.int count₈] ∧ μ[1]? = some [.int total₉] ∧ arg0 = .unit ∧ (total₉ ≥ 0) ∧ (isSInt32 count₈) ∧ (isSInt32 total₉)
        | _, _ => False
      post := fun _ μ _ μ' => ∃ (count₈ : Int) (total₉ : Int), μ'[0]? = some [.int count₈] ∧ μ'[1]? = some [.int total₉] ∧ μ'[0]? = μ[0]? ∧ (isSInt32 count₈) ∧ (isSInt32 total₉) ∧ (total₉ = 0) }
  | _ => none

/-- `let tick _ = ...`, with its contract. -/
def tick₁₃_fn : RecFun where
  name := ⟨13, "tick"⟩
  recursive := false
  x := ⟨10, "_"⟩
  body := (.letin ⟨12, "_"⟩ (.assign (.var ⟨8, "count"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨8, "count"⟩)) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) .unit)
  ρ := [(⟨9, "total"⟩, (.ref 1)), (⟨8, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₈ : Int) (total₉ : Int), μ[0]? = some [.int count₈] ∧ μ[1]? = some [.int total₉] ∧ arg0 = .unit ∧ (isSInt32 count₈) ∧ (isSInt32 total₉) ∧ ((0 ≤ count₈) ∧ (count₈ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₈ : Int) (total₉ : Int), μ'[0]? = some [.int count₈] ∧ μ'[1]? = some [.int total₉] ∧ μ'[1]? = μ[1]? ∧ arg0 = .unit ∧ (isSInt32 count₈) ∧ (isSInt32 total₉) ∧ (count₈ ≥ 1)
      | _, _, _, _ => False }

/-- The proof obligation of `tick`. If the proof fails, write one by hand. -/
theorem tick₁₃_body : tick₁₃_fn.BodyOk loopContracts [tick₁₃_fn] := by
  intro va μ ⟨count₈, total₉, hg0, hg1, hva, hpre⟩
  subst hva
  simp [tick₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_omega

/-- `tick` meets its contract: every call of `tick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tick₁₃_correct : tick₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tick₁₃_fn]) (.cons .nil tick₁₃_body) (by simp)

/-- `let add v = ...`, with its contract. -/
def add₁₈_fn : RecFun where
  name := ⟨18, "add"⟩
  recursive := false
  x := ⟨15, "v"⟩
  body := (.letin ⟨17, "_"⟩ (.assign (.var ⟨9, "total"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨9, "total"⟩)) (.var ⟨15, "v"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.deref (.var ⟨9, "total"⟩)))
  ρ := [(⟨13, "tick"⟩, tick₁₃_fn.clos), (⟨9, "total"⟩, (.ref 1)), (⟨8, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (v₁₅ : Int) (count₈ : Int) (total₉ : Int), μ[0]? = some [.int count₈] ∧ μ[1]? = some [.int total₉] ∧ arg0 = .int v₁₅ ∧ (isSInt32 count₈) ∧ (isSInt32 total₉) ∧ (isSInt32 v₁₅) ∧ ((0 ≤ v₁₅) ∧ ((v₁₅ ≤ 100) ∧ ((0 ≤ total₉) ∧ (total₉ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (v₁₅ : Int) (result₁₉ : Int) (count₈ : Int) (total₉ : Int), μ'[0]? = some [.int count₈] ∧ μ'[1]? = some [.int total₉] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int v₁₅ ∧ res = .int result₁₉ ∧ (isSInt32 count₈) ∧ (isSInt32 total₉) ∧ (isSInt32 result₁₉) ∧ (result₁₉ = total₉)
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₁₈_body : add₁₈_fn.BodyOk loopContracts [add₁₈_fn, tick₁₃_fn] := by
  intro va μ ⟨v₁₅, count₈, total₉, hg0, hg1, hva, hpre⟩
  subst hva
  simp [add₁₈_fn, tick₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₁₈_correct : add₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [add₁₈_fn, tick₁₃_fn]) (.cons (.cons .nil tick₁₃_body) add₁₈_body) (by simp)

/-- `let reset _ = ...`, with its contract. -/
def reset₂₉_fn : RecFun where
  name := ⟨29, "reset"⟩
  recursive := false
  x := ⟨20, "_"⟩
  body := (.letrec ⟨23, "%loop"⟩ ⟨24, "_"⟩ (.ite (.binop .ne (.deref (.var ⟨9, "total"⟩)) (.int 0)) (.letin ⟨28, "_"⟩ (.ite (.binop .gt (.deref (.var ⟨9, "total"⟩)) (.int 0)) (.letin ⟨26, "_"⟩ (.assign (.var ⟨9, "total"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.deref (.var ⟨9, "total"⟩)) (.int 1)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) .unit) (.letin ⟨27, "_"⟩ (.assign (.var ⟨9, "total"⟩) (.int 0)) .unit)) (.app (.var ⟨23, "%loop"⟩) .unit)) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨21, "_"⟩ .unit .unit))) (.app (.var ⟨23, "%loop"⟩) .unit))
  ρ := [(⟨18, "add"⟩, add₁₈_fn.clos), (⟨13, "tick"⟩, tick₁₃_fn.clos), (⟨9, "total"⟩, (.ref 1)), (⟨8, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₈ : Int) (total₉ : Int), μ[0]? = some [.int count₈] ∧ μ[1]? = some [.int total₉] ∧ arg0 = .unit ∧ (isSInt32 count₈) ∧ (isSInt32 total₉) ∧ (total₉ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₈ : Int) (total₉ : Int), μ'[0]? = some [.int count₈] ∧ μ'[1]? = some [.int total₉] ∧ μ'[0]? = μ[0]? ∧ arg0 = .unit ∧ (isSInt32 count₈) ∧ (isSInt32 total₉) ∧ (total₉ = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `reset`. If the proof fails, write one by hand. -/
theorem reset₂₉_body : reset₂₉_fn.BodyOk loopContracts [reset₂₉_fn, add₁₈_fn, tick₁₃_fn] := by
  intro va μ ⟨count₈, total₉, hg0, hg1, hva, hpre⟩
  subst hva
  simp [reset₂₉_fn, add₁₈_fn, tick₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_subst_omega

/-- `reset` meets its contract: every call of `reset` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem reset₂₉_correct : reset₂₉_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [reset₂₉_fn, add₁₈_fn, tick₁₃_fn]) (.cons (.cons (.cons .nil tick₁₃_body) add₁₈_body) reset₂₉_body) (by simp)

/-- `let twice _ = ...`, with its contract. -/
def twice₃₄_fn : RecFun where
  name := ⟨34, "twice"⟩
  recursive := false
  x := ⟨31, "_"⟩
  body := (.letin ⟨32, "_"⟩ (.app (.var ⟨13, "tick"⟩) .unit) (.letin ⟨33, "_"⟩ (.app (.var ⟨13, "tick"⟩) .unit) .unit))
  ρ := [(⟨29, "reset"⟩, reset₂₉_fn.clos), (⟨18, "add"⟩, add₁₈_fn.clos), (⟨13, "tick"⟩, tick₁₃_fn.clos), (⟨9, "total"⟩, (.ref 1)), (⟨8, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₈ : Int) (total₉ : Int), μ[0]? = some [.int count₈] ∧ μ[1]? = some [.int total₉] ∧ arg0 = .unit ∧ (isSInt32 count₈) ∧ (isSInt32 total₉) ∧ ((0 ≤ count₈) ∧ (count₈ < 50))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₈ : Int) (total₉ : Int), μ'[0]? = some [.int count₈] ∧ μ'[1]? = some [.int total₉] ∧ μ'[1]? = μ[1]? ∧ arg0 = .unit ∧ (isSInt32 count₈) ∧ (isSInt32 total₉)
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₃₄_body : twice₃₄_fn.BodyOk loopContracts [twice₃₄_fn, reset₂₉_fn, add₁₈_fn, tick₁₃_fn] := by
  intro va μ ⟨count₈, total₉, hg0, hg1, hva, hpre⟩
  subst hva
  simp [twice₃₄_fn, reset₂₉_fn, add₁₈_fn, tick₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₃₄_correct : twice₃₄_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₃₄_fn, reset₂₉_fn, add₁₈_fn, tick₁₃_fn]) (.cons (.cons (.cons (.cons .nil tick₁₃_body) add₁₈_body) reset₂₉_body) twice₃₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (tick ()) in (let _ = (reset ()) in (let %r = (!count + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp loopContracts [twice₃₄_fn, reset₂₉_fn, add₁₈_fn, tick₁₃_fn] (.letin ⟨36, "_"⟩ (.app (.var ⟨13, "tick"⟩) .unit) (.letin ⟨37, "_"⟩ (.app (.var ⟨29, "reset"⟩) .unit) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨8, "count"⟩)) (.deref (.var ⟨9, "total"⟩))) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨34, "twice"⟩, twice₃₄_fn.clos), (⟨29, "reset"⟩, reset₂₉_fn.clos), (⟨18, "add"⟩, add₁₈_fn.clos), (⟨13, "tick"⟩, tick₁₃_fn.clos), (⟨9, "total"⟩, (.ref 1)), (⟨8, "count"⟩, (.ref 0))] [[(.int 10)], [(.int 0)]] := by
  simp [twice₃₄_fn, reset₂₉_fn, add₁₈_fn, tick₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let _ = (tick ()) in (let _ = (reset ()) in (let %r = (!count + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨36, "_"⟩ (.app (.var ⟨13, "tick"⟩) .unit) (.letin ⟨37, "_"⟩ (.app (.var ⟨29, "reset"⟩) .unit) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨8, "count"⟩)) (.deref (.var ⟨9, "total"⟩))) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨34, "twice"⟩, twice₃₄_fn.clos), (⟨29, "reset"⟩, reset₂₉_fn.clos), (⟨18, "add"⟩, add₁₈_fn.clos), (⟨13, "tick"⟩, tick₁₃_fn.clos), (⟨9, "total"⟩, (.ref 1)), (⟨8, "count"⟩, (.ref 0))] [[(.int 10)], [(.int 0)]] :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₃₄_fn, reset₂₉_fn, add₁₈_fn, tick₁₃_fn]) (.cons (.cons (.cons (.cons .nil tick₁₃_body) add₁₈_body) reset₂₉_body) twice₃₄_body) top1_wp
