import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next result = ...`, with its contract. -/
def next_fn : RecFun where
  name := "next"
  f := none
  x := "result"
  body := (.letin "%r" (.binop .add (.var "result") (.int 1)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (result : Int), arg₀ = .int result ∧ (isSInt32 result) ∧ ((0 ≤ result) ∧ (result ≤ 100))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (result : Int) (result' : Int), arg₀ = .int result ∧ res₀ = .int result' ∧ (isSInt32 result') ∧ (result' = (result + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next_body : next_fn.BodyOk .none [] := by
  intro va μ ⟨result, hva, hpre⟩
  subst hva
  simp [next_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next_correct : next_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, next_body⟩

/-- The proof obligation of the top-level expression `(next 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next_fn] (.app (.var "next") (.int 3)) (fun _ _ => True) [("next", next_fn.clos)] μ := by
  simp [next_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(next 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var "next") (.int 3)) (fun _ _ => True) [("next", next_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next_fn]) ⟨trivial, next_body⟩ (top1_wp μ)
