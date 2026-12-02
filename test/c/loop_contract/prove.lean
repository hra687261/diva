import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the name of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun
  | "%loop" => some <| fun ρ => {
      pre := fun
        | [arg₀, arg₁] => ∃ (i : Int) (s : Int) (n : Int), arg₀ = .int i ∧ arg₁ = .int s ∧ ρ.lookup "n" = some (.int n) ∧ ((-2147483648) ≤ n) ∧ (n ≤ 2147483647) ∧ ((0 ≤ n) ∧ (n ≤ 100)) ∧ ((-2147483648) ≤ i) ∧ (i ≤ 2147483647) ∧ ((-2147483648) ≤ s) ∧ (s ≤ 2147483647)
        | _ => False
      post := fun _ res₀ => ∃ (result : Int), res₀ = .int result ∧ ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ (result ≥ 0) }
  | _ => none

/-- `let sum n = ...`, with its contract. -/
def sum_fn : RecFun where
  name := "sum"
  f := none
  x := "n"
  body := (.letin "s" (.int 0) (.letin "i" (.int 0) (.letrec "%loop" "i" (.lam "s" (.ite (.binop .lt (.var "i") (.var "n")) (.letin "s" (.letin "%r" (.binop .add (.var "s") (.var "i")) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.letin "i" (.letin "%r" (.binop .add (.var "i") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.app (.var "%loop") (.var "i")) (.var "s")))) (.letin "%call" .unit (.letin "i" (.var "i") (.letin "s" (.var "s") (.var "s")))))) (.app (.app (.var "%loop") (.var "i")) (.var "s")))))
  ρ := []
  spec := {
    pre := fun
      | [arg₀] => ∃ (n : Int), arg₀ = .int n ∧ ((-2147483648) ≤ n) ∧ (n ≤ 2147483647) ∧ ((0 ≤ n) ∧ (n ≤ 100))
      | _ => False
    post := fun
      | [arg₀], res₀ => ∃ (n : Int) (result : Int), arg₀ = .int n ∧ res₀ = .int result ∧
        ((-2147483648) ≤ result) ∧ (result ≤ 2147483647) ∧ (result ≥ 0)
      | _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum_body : sum_fn.BodyOk loopContracts [] := by
  intro va μ ⟨n, hva, hpre⟩
  subst hva
  simp [sum_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_correct : sum_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := []) ⟨trivial, sum_body⟩

/-- The proof obligation of the top-level expression `(sum 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [sum_fn] (.app (.var "sum") (.int 10)) (fun _ _ => True) [("sum", sum_fn.clos)] μ := by
  simp [sum_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(sum 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var "sum") (.int 10)) (fun _ _ => True) [("sum", sum_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [sum_fn]) ⟨trivial, sum_body⟩ (top1_wp μ)
