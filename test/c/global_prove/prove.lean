import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 15 => some <| fun _ => {
      pre := fun
        | [arg0], μ => ∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .unit ∧ (total₁ ≥ 0) ∧ (isSInt32 count₀) ∧ (isSInt32 total₁)
        | _, _ => False
      post := fun _ μ _ μ' => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[0]? = μ[0]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (total₁ = 0) }
  | _ => none

/-- `let tick _ = ...`, with its contract. -/
def tick₅_fn : RecFun where
  name := ⟨5, "tick"⟩
  recursive := false
  x := ⟨2, "_"⟩
  body := (.letin ⟨4, "_"⟩ (.assign (.var ⟨0, "count"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "count"⟩)) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit)
  ρ := [(⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ ((0 ≤ count₀) ∧ (count₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[1]? = μ[1]? ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (count₀ ≥ 1)
      | _, _, _, _ => False }

/-- The proof obligation of `tick`. If the proof fails, write one by hand. -/
theorem tick₅_body : tick₅_fn.BodyOk loopContracts [tick₅_fn] := by
  intro va μ ⟨count₀, total₁, hg0, hg1, hva, hpre⟩
  subst hva
  simp [tick₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_omega

/-- `tick` meets its contract: every call of `tick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tick₅_correct : tick₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tick₅_fn]) (.cons .nil tick₅_body) (by simp)

/-- `let add v = ...`, with its contract. -/
def add₁₀_fn : RecFun where
  name := ⟨10, "add"⟩
  recursive := false
  x := ⟨7, "v"⟩
  body := (.letin ⟨9, "_"⟩ (.assign (.var ⟨1, "total"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨1, "total"⟩)) (.var ⟨7, "v"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.deref (.var ⟨1, "total"⟩)))
  ρ := [(⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (v₇ : Int) (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .int v₇ ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (isSInt32 v₇) ∧ ((0 ≤ v₇) ∧ ((v₇ ≤ 100) ∧ ((0 ≤ total₁) ∧ (total₁ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (v₇ : Int) (result₁₁ : Int) (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int v₇ ∧ res = .int result₁₁ ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (isSInt32 result₁₁) ∧ (result₁₁ = total₁)
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₁₀_body : add₁₀_fn.BodyOk loopContracts [add₁₀_fn, tick₅_fn] := by
  intro va μ ⟨v₇, count₀, total₁, hg0, hg1, hva, hpre⟩
  subst hva
  simp [add₁₀_fn, tick₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₁₀_correct : add₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [add₁₀_fn, tick₅_fn]) (.cons (.cons .nil tick₅_body) add₁₀_body) (by simp)

/-- `let reset _ = ...`, with its contract. -/
def reset₂₁_fn : RecFun where
  name := ⟨21, "reset"⟩
  recursive := false
  x := ⟨12, "_"⟩
  body := (.letrec ⟨15, "%loop"⟩ ⟨16, "_"⟩ (.ite (.binop .ne (.deref (.var ⟨1, "total"⟩)) (.int 0)) (.letin ⟨20, "_"⟩ (.ite (.binop .gt (.deref (.var ⟨1, "total"⟩)) (.int 0)) (.letin ⟨18, "_"⟩ (.assign (.var ⟨1, "total"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.deref (.var ⟨1, "total"⟩)) (.int 1)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit) (.letin ⟨19, "_"⟩ (.assign (.var ⟨1, "total"⟩) (.int 0)) .unit)) (.app (.var ⟨15, "%loop"⟩) .unit)) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨13, "_"⟩ .unit .unit))) (.app (.var ⟨15, "%loop"⟩) .unit))
  ρ := [(⟨10, "add"⟩, add₁₀_fn.clos), (⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (total₁ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[0]? = μ[0]? ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (total₁ = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `reset`. If the proof fails, write one by hand. -/
theorem reset₂₁_body : reset₂₁_fn.BodyOk loopContracts [reset₂₁_fn, add₁₀_fn, tick₅_fn] := by
  intro va μ ⟨count₀, total₁, hg0, hg1, hva, hpre⟩
  subst hva
  simp [reset₂₁_fn, add₁₀_fn, tick₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_subst_omega

/-- `reset` meets its contract: every call of `reset` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem reset₂₁_correct : reset₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [reset₂₁_fn, add₁₀_fn, tick₅_fn]) (.cons (.cons (.cons .nil tick₅_body) add₁₀_body) reset₂₁_body) (by simp)

/-- `let twice _ = ...`, with its contract. -/
def twice₂₆_fn : RecFun where
  name := ⟨26, "twice"⟩
  recursive := false
  x := ⟨23, "_"⟩
  body := (.letin ⟨24, "_"⟩ (.app (.var ⟨5, "tick"⟩) .unit) (.letin ⟨25, "_"⟩ (.app (.var ⟨5, "tick"⟩) .unit) .unit))
  ρ := [(⟨21, "reset"⟩, reset₂₁_fn.clos), (⟨10, "add"⟩, add₁₀_fn.clos), (⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ ((0 ≤ count₀) ∧ (count₀ < 50))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[1]? = μ[1]? ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁)
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₆_body : twice₂₆_fn.BodyOk loopContracts [twice₂₆_fn, reset₂₁_fn, add₁₀_fn, tick₅_fn] := by
  intro va μ ⟨count₀, total₁, hg0, hg1, hva, hpre⟩
  subst hva
  simp [twice₂₆_fn, reset₂₁_fn, add₁₀_fn, tick₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₆_correct : twice₂₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₆_fn, reset₂₁_fn, add₁₀_fn, tick₅_fn]) (.cons (.cons (.cons (.cons .nil tick₅_body) add₁₀_body) reset₂₁_body) twice₂₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (tick ()) in (let _ = (reset ()) in (let %r = (!count + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp loopContracts [twice₂₆_fn, reset₂₁_fn, add₁₀_fn, tick₅_fn] (.letin ⟨28, "_"⟩ (.app (.var ⟨5, "tick"⟩) .unit) (.letin ⟨29, "_"⟩ (.app (.var ⟨21, "reset"⟩) .unit) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "count"⟩)) (.deref (.var ⟨1, "total"⟩))) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨26, "twice"⟩, twice₂₆_fn.clos), (⟨21, "reset"⟩, reset₂₁_fn.clos), (⟨10, "add"⟩, add₁₀_fn.clos), (⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))] [[(.int 10)], [(.int 0)]] := by
  simp [twice₂₆_fn, reset₂₁_fn, add₁₀_fn, tick₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let _ = (tick ()) in (let _ = (reset ()) in (let %r = (!count + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨28, "_"⟩ (.app (.var ⟨5, "tick"⟩) .unit) (.letin ⟨29, "_"⟩ (.app (.var ⟨21, "reset"⟩) .unit) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "count"⟩)) (.deref (.var ⟨1, "total"⟩))) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨26, "twice"⟩, twice₂₆_fn.clos), (⟨21, "reset"⟩, reset₂₁_fn.clos), (⟨10, "add"⟩, add₁₀_fn.clos), (⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))] [[(.int 10)], [(.int 0)]] :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₂₆_fn, reset₂₁_fn, add₁₀_fn, tick₅_fn]) (.cons (.cons (.cons (.cons .nil tick₅_body) add₁₀_body) reset₂₁_body) twice₂₆_body) top1_wp
