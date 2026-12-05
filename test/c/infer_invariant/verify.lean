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
        | [arg₀], _ => ∃ (i : Int) (n : Int), arg₀ = .int i ∧ ρ.lookup "n" = some (.int n) ∧ (isSInt32 n) ∧ ((0 ≤ n) ∧ (n ≤ 1000)) ∧ (isSInt32 i) ∧ (i ≥ 0) ∧ (i ≤ 1000)
        | _, _ => False
      post := fun _ _ res₀ _ => ∃ (result : Int), res₀ = .int result ∧ (isSInt32 result) ∧ ((0 ≤ result) ∧ (result ≤ 1000)) }
  | _ => none

/-- `let count n = ...`, with its contract. -/
def count_fn : RecFun where
  name := "count"
  f := none
  x := "n"
  body := (.letin "i" (.int 0) (.letrec "%loop" "i" (.ite (.binop .lt (.var "i") (.var "n")) (.letin "i" (.letin "%r" (.binop .add (.var "i") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "%loop") (.var "i"))) (.letin "%call" .unit (.letin "i" (.var "i") (.var "i")))) (.app (.var "%loop") (.var "i"))))
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (n : Int), arg₀ = .int n ∧ (isSInt32 n) ∧ ((0 ≤ n) ∧ (n ≤ 1000))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (n : Int) (result : Int), arg₀ = .int n ∧ res₀ = .int result ∧ (isSInt32 result) ∧ ((0 ≤ result) ∧ (result ≤ 1000))
      | _, _, _, _ => False }

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count_body : count_fn.BodyOk loopContracts [] := by
  intro va μ ⟨n, hva, hpre⟩
  subst hva
  simp [count_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count_correct : count_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := []) ⟨trivial, count_body⟩

/-- The proof obligation of the top-level expression `(count 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [count_fn] (.app (.var "count") (.int 3)) (fun _ _ => True) [("count", count_fn.clos)] μ := by
  simp [count_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(count 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var "count") (.int 3)) (fun _ _ => True) [("count", count_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [count_fn]) ⟨trivial, count_body⟩ (top1_wp μ)
