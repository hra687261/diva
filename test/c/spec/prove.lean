import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec count n = ...`, with its contract. -/
def count_fn : RecFun where
  name := "count"
  f := some "count"
  x := "n"
  body := (.ite (.binop .le (.var "n") (.int 0)) (.int 0) (.letin "%r" (.binop .add (.int 1) (.app (.var "count") (.letin "%r" (.binop .sub (.var "n") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))))
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (n : Int), arg₀ = .int n ∧ (isSInt32 n) ∧ ((0 ≤ n) ∧ (n ≤ 1000))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (n : Int) (result : Int), arg₀ = .int n ∧ res₀ = .int result ∧ (isSInt32 result) ∧ (result = n)
      | _, _, _, _ => False }

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count_body : count_fn.BodyOk .none [] := by
  intro va μ ⟨n, hva, hpre⟩
  subst hva
  simp [count_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count_correct : count_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, count_body⟩

/-- `let sum2 n = ...`, with its contract. -/
def sum2_fn : RecFun where
  name := "sum2"
  f := none
  x := "n"
  body := (.letin "%r" (.binop .add (.app (.var "count") (.var "n")) (.app (.var "count") (.var "n"))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))
  ρ := [("count", count_fn.clos)]
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (n : Int), arg₀ = .int n ∧ (isSInt32 n) ∧ ((0 ≤ n) ∧ (n ≤ 1000))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (n : Int) (result : Int), arg₀ = .int n ∧ res₀ = .int result ∧ (isSInt32 result) ∧ (result ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sum2`. If the proof fails, write one by hand. -/
theorem sum2_body : sum2_fn.BodyOk .none [count_fn] := by
  intro va μ ⟨n, hva, hpre⟩
  subst hva
  simp [sum2_fn, count_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `sum2` meets its contract: every call of `sum2` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum2_correct : sum2_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [count_fn]) ⟨⟨trivial, count_body⟩, sum2_body⟩

/-- The proof obligation of the top-level expression `(sum2 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum2_fn, count_fn] (.app (.var "sum2") (.int 3)) (fun _ _ => True) [("sum2", sum2_fn.clos), ("count", count_fn.clos)] μ := by
  simp [sum2_fn, count_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(sum2 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var "sum2") (.int 3)) (fun _ _ => True) [("sum2", sum2_fn.clos), ("count", count_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum2_fn, count_fn]) ⟨⟨trivial, count_body⟩, sum2_body⟩ (top1_wp μ)
