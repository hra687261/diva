import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let check_range a = ...`, with its contract. -/
def check_range_fn : RecFun where
  name := "check_range"
  f := none
  x := "a"
  body := (.letin "b" (.letin "%r" (.binop .mul (.var "a") (.int 1000)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) .unit)
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (a : Int), arg₀ = .int a ∧ (isSInt32 a) ∧ ((0 ≤ a) ∧ (a ≤ 100))
      | _, _ => False
    post := fun
      | [arg₀], _, _, _ => ∃ (a : Int), arg₀ = .int a ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `check_range`. If the proof fails, write one by hand. -/
theorem check_range_body : check_range_fn.BodyOk .none [] := by
  intro va μ ⟨a, hva, hpre⟩
  subst hva
  simp [check_range_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `check_range` meets its contract: every call of `check_range` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem check_range_correct : check_range_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, check_range_body⟩

/-- The proof obligation of the top-level expression `(let _ = (check_range 3) in 0)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [check_range_fn] (.letin "_" (.app (.var "check_range") (.int 3)) (.int 0)) (fun _ _ => True) [("check_range", check_range_fn.clos)] μ := by
  simp [check_range_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(let _ = (check_range 3) in 0)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin "_" (.app (.var "check_range") (.int 3)) (.int 0)) (fun _ _ => True) [("check_range", check_range_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [check_range_fn]) ⟨trivial, check_range_body⟩ (top1_wp μ)
