import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec sum n = ...`, with its contract. -/
def sum_fn : RecFun where
  name := "sum"
  f := some "sum"
  x := "n"
  body := (.ite (.binop .eq (.var "n") (.int 0)) (.int 0) (.letin "%r" (.binop .add (.var "n") (.app (.var "sum") (.letin "%r" (.binop .sub (.var "n") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))))
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (n : Int), arg₀ = .int n ∧ (isSInt32 n) ∧ ((0 ≤ n) ∧ (n ≤ 100))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (n : Int) (result : Int), arg₀ = .int n ∧ res₀ = .int result ∧ (isSInt32 result) ∧ (result ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum_body : sum_fn.BodyOk .none [] := by
  intro va μ ⟨n, hva, hpre⟩
  subst hva
  simp [sum_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_correct : sum_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, sum_body⟩

/-- The proof obligation of the top-level expression `(sum 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum_fn] (.app (.var "sum") (.int 10)) (fun _ _ => True) [("sum", sum_fn.clos)] μ := by
  simp [sum_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(sum 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var "sum") (.int 10)) (fun _ _ => True) [("sum", sum_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum_fn]) ⟨trivial, sum_body⟩ (top1_wp μ)
