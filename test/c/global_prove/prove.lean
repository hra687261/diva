import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the name of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun
  | "%loop" => some <| fun _ => {
      pre := fun
        | [arg₀], μ => ∃ (count : Int) (total : Int), μ[0]? = some [.int count] ∧ μ[1]? = some [.int total] ∧ arg₀ = .unit ∧ (total ≥ 0) ∧ (isSInt32 count) ∧ (isSInt32 total)
        | _, _ => False
      post := fun _ μ _ μ' => ∃ (count : Int) (total : Int), μ'[0]? = some [.int count] ∧ μ'[1]? = some [.int total] ∧ μ'[0]? = μ[0]? ∧ (isSInt32 count) ∧ (isSInt32 total) ∧ (total = 0) }
  | _ => none

/-- `let tick _ = ...`, with its contract. -/
def tick_fn : RecFun where
  name := "tick"
  f := none
  x := "_"
  body := (.letin "_" (.assign (.var "count") (.letin "%r" (.binop .add (.deref (.var "count")) (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))) .unit)
  ρ := [("total", (.ref 1)), ("count", (.ref 0))]
  spec := {
    pre := fun
      | [arg₀], μ => ∃ (count : Int) (total : Int), μ[0]? = some [.int count] ∧ μ[1]? = some [.int total] ∧ arg₀ = .unit ∧ (isSInt32 count) ∧ (isSInt32 total) ∧ ((0 ≤ count) ∧ (count < 100))
      | _, _ => False
    post := fun
      | [arg₀], μ, _, μ' => ∃ (count : Int) (total : Int), μ'[0]? = some [.int count] ∧ μ'[1]? = some [.int total] ∧ μ'[1]? = μ[1]? ∧ arg₀ = .unit ∧ (isSInt32 count) ∧ (isSInt32 total) ∧ (count ≥ 1)
      | _, _, _, _ => False }

/-- The proof obligation of `tick`. If the proof fails, write one by hand. -/
theorem tick_body : tick_fn.BodyOk loopContracts [] := by
  intro va μ ⟨count, total, hg₀, hg₁, hva, hpre⟩
  subst hva
  simp [tick_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, loopContracts, wpFun, Expr.isLam, splitLams, hg₀, hg₁] at hpre ⊢
  all_goals split_omega

/-- `tick` meets its contract: every call of `tick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tick_correct : tick_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := []) ⟨trivial, tick_body⟩

/-- `let add v = ...`, with its contract. -/
def add_fn : RecFun where
  name := "add"
  f := none
  x := "v"
  body := (.letin "_" (.assign (.var "total") (.letin "%r" (.binop .add (.deref (.var "total")) (.var "v")) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))) (.deref (.var "total")))
  ρ := [("tick", tick_fn.clos), ("total", (.ref 1)), ("count", (.ref 0))]
  spec := {
    pre := fun
      | [arg₀], μ => ∃ (v : Int) (count : Int) (total : Int), μ[0]? = some [.int count] ∧ μ[1]? = some [.int total] ∧ arg₀ = .int v ∧ (isSInt32 count) ∧ (isSInt32 total) ∧ (isSInt32 v) ∧ ((0 ≤ v) ∧ ((v ≤ 100) ∧ ((0 ≤ total) ∧ (total ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg₀], μ, res₀, μ' => ∃ (v : Int) (result : Int) (count : Int) (total : Int), μ'[0]? = some [.int count] ∧ μ'[1]? = some [.int total] ∧ μ'[0]? = μ[0]? ∧ arg₀ = .int v ∧ res₀ = .int result ∧ (isSInt32 count) ∧ (isSInt32 total) ∧ (isSInt32 result) ∧ (result = total)
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add_body : add_fn.BodyOk loopContracts [tick_fn] := by
  intro va μ ⟨v, count, total, hg₀, hg₁, hva, hpre⟩
  subst hva
  simp [add_fn, tick_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, loopContracts, wpFun, Expr.isLam, splitLams, hg₀, hg₁] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add_correct : add_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tick_fn]) ⟨⟨trivial, tick_body⟩, add_body⟩

/-- `let reset _ = ...`, with its contract. -/
def reset_fn : RecFun where
  name := "reset"
  f := none
  x := "_"
  body := (.letrec "%loop" "_" (.ite (.binop .ne (.deref (.var "total")) (.int 0)) (.letin "_%if" (.ite (.binop .gt (.deref (.var "total")) (.int 0)) (.letin "_" (.assign (.var "total") (.letin "%r" (.binop .sub (.deref (.var "total")) (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))) .unit) (.letin "_" (.assign (.var "total") (.int 0)) .unit)) (.app (.var "%loop") .unit)) (.letin "%call" .unit (.letin "_" .unit .unit))) (.app (.var "%loop") .unit))
  ρ := [("add", add_fn.clos), ("tick", tick_fn.clos), ("total", (.ref 1)), ("count", (.ref 0))]
  spec := {
    pre := fun
      | [arg₀], μ => ∃ (count : Int) (total : Int), μ[0]? = some [.int count] ∧ μ[1]? = some [.int total] ∧ arg₀ = .unit ∧ (isSInt32 count) ∧ (isSInt32 total) ∧ (total ≥ 0)
      | _, _ => False
    post := fun
      | [arg₀], μ, _, μ' => ∃ (count : Int) (total : Int), μ'[0]? = some [.int count] ∧ μ'[1]? = some [.int total] ∧ μ'[0]? = μ[0]? ∧ arg₀ = .unit ∧ (isSInt32 count) ∧ (isSInt32 total) ∧ (total = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `reset`. If the proof fails, write one by hand. -/
theorem reset_body : reset_fn.BodyOk loopContracts [add_fn, tick_fn] := by
  intro va μ ⟨count, total, hg₀, hg₁, hva, hpre⟩
  subst hva
  simp [reset_fn, add_fn, tick_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, loopContracts, wpFun, Expr.isLam, splitLams, hg₀, hg₁] at hpre ⊢
  all_goals split_subst_omega

/-- `reset` meets its contract: every call of `reset` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem reset_correct : reset_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [add_fn, tick_fn]) ⟨⟨⟨trivial, tick_body⟩, add_body⟩, reset_body⟩

/-- `let twice _ = ...`, with its contract. -/
def twice_fn : RecFun where
  name := "twice"
  f := none
  x := "_"
  body := (.letin "_" (.app (.var "tick") .unit) (.letin "_" (.app (.var "tick") .unit) .unit))
  ρ := [("reset", reset_fn.clos), ("add", add_fn.clos), ("tick", tick_fn.clos), ("total", (.ref 1)), ("count", (.ref 0))]
  spec := {
    pre := fun
      | [arg₀], μ => ∃ (count : Int) (total : Int), μ[0]? = some [.int count] ∧ μ[1]? = some [.int total] ∧ arg₀ = .unit ∧ (isSInt32 count) ∧ (isSInt32 total) ∧ ((0 ≤ count) ∧ (count < 50))
      | _, _ => False
    post := fun
      | [arg₀], μ, _, μ' => ∃ (count : Int) (total : Int), μ'[0]? = some [.int count] ∧ μ'[1]? = some [.int total] ∧ μ'[1]? = μ[1]? ∧ arg₀ = .unit ∧ (isSInt32 count) ∧ (isSInt32 total)
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice_body : twice_fn.BodyOk loopContracts [reset_fn, add_fn, tick_fn] := by
  intro va μ ⟨count, total, hg₀, hg₁, hva, hpre⟩
  subst hva
  simp [twice_fn, reset_fn, add_fn, tick_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, loopContracts, wpFun, Expr.isLam, splitLams, hg₀, hg₁] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_correct : twice_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [reset_fn, add_fn, tick_fn]) ⟨⟨⟨⟨trivial, tick_body⟩, add_body⟩, reset_body⟩, twice_body⟩

/-- The proof obligation of the top-level expression `(let _ = (tick ()) in (let _ = (reset ()) in (let %r = (!count + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp loopContracts [twice_fn, reset_fn, add_fn, tick_fn] (.letin "_" (.app (.var "tick") .unit) (.letin "_" (.app (.var "reset") .unit) (.letin "%r" (.binop .add (.deref (.var "count")) (.deref (.var "total"))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))))) (fun _ _ => True) [("twice", twice_fn.clos), ("reset", reset_fn.clos), ("add", add_fn.clos), ("tick", tick_fn.clos), ("total", (.ref 1)), ("count", (.ref 0))] [[(.int 10)], [(.int 0)]] := by
  simp [twice_fn, reset_fn, add_fn, tick_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let _ = (tick ()) in (let _ = (reset ()) in (let %r = (!count + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe : Holds (.letin "_" (.app (.var "tick") .unit) (.letin "_" (.app (.var "reset") .unit) (.letin "%r" (.binop .add (.deref (.var "count")) (.deref (.var "total"))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))))) (fun _ _ => True) [("twice", twice_fn.clos), ("reset", reset_fn.clos), ("add", add_fn.clos), ("tick", tick_fn.clos), ("total", (.ref 1)), ("count", (.ref 0))] [[(.int 10)], [(.int 0)]] :=
  Holds.of_wp (S := loopContracts) (Γ := [twice_fn, reset_fn, add_fn, tick_fn]) ⟨⟨⟨⟨trivial, tick_body⟩, add_body⟩, reset_body⟩, twice_body⟩ top1_wp
