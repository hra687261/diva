import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let add x = ...`, with its contract. -/
def add_fn : RecFun where
  name := "add"
  f := none
  x := "x"
  body := (.letin "r" (.ref 0 (.int 1)) (.letin "_" (.assign (.var "r") (.binop .add (.deref (.var "r")) (.var "x"))) (.deref (.var "r"))))
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (x : Int), arg₀ = .int x ∧ ((0 ≤ x) ∧ (x < 100))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (x : Int) (result : Int), arg₀ = .int x ∧ res₀ = .int result ∧ (result = (x + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add_body : add_fn.BodyOk .none [] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [add_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add_correct : add_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, add_body⟩
