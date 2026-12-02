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
        | [arg₀] => ∃ (n : Int), arg₀ = .int n ∧ (n ≥ 0)
        | _ => False
      post := fun _ res₀ => ∃ (result : Int), res₀ = .int result ∧ (result = 0) }
  | _ => none

/-- `let down n = ...`, with its contract. -/
def down_fn : RecFun where
  name := "down"
  f := none
  x := "n"
  body := (.letrec "%loop" "n" (.ite (.binop .gt (.var "n") (.int 0)) (.letin "n" (.letin "%r" (.binop .sub (.var "n") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "%loop") (.var "n"))) (.letin "%call" .unit (.letin "n" (.var "n") (.var "n")))) (.app (.var "%loop") (.var "n")))
  ρ := []
  spec := {
    pre := fun
      | [arg₀] => ∃ (n : Int), arg₀ = .int n ∧ ((0 ≤ n) ∧ (n ≤ 1000))
      | _ => False
    post := fun
      | [arg₀], res₀ => ∃ (n : Int) (result : Int), arg₀ = .int n ∧ res₀ = .int result ∧
        (result = 0)
      | _, _ => False }

/-- The proof obligation of `down`. If the proof fails, write one by hand. -/
theorem down_body : down_fn.BodyOk loopContracts [] := by
  intro va μ ⟨n, hva, hpre⟩
  subst hva
  simp [down_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- `down` meets its contract: every call of `down` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem down_correct : down_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := []) ⟨trivial, down_body⟩

/-- The proof obligation of the top-level expression `(down 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [down_fn] (.app (.var "down") (.int 5)) (fun _ _ => True) [("down", down_fn.clos)] μ := by
  simp [down_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(down 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var "down") (.int 5)) (fun _ _ => True) [("down", down_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [down_fn]) ⟨trivial, down_body⟩ (top1_wp μ)
