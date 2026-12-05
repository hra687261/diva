import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let fold x = ...`, with its contract. -/
def fold_fn : RecFun where
  name := "fold"
  f := none
  x := "x"
  body := (.ite (.binop .gt (.var "x") (.int 50)) (.letin "%r" (.binop .sub (.var "x") (.int 50)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.var "x"))
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (x : Int), arg₀ = .int x ∧ (isSInt32 x) ∧ ((0 ≤ x) ∧ (x ≤ 100))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (x : Int) (result : Int), arg₀ = .int x ∧ res₀ = .int result ∧ (isSInt32 result) ∧ ((¬ (x > 50)) ∨ (result = (x - 50))) ∧ ((¬ (x ≤ 50)) ∨ (result = x))
      | _, _, _, _ => False }

/-- The proof obligation of `fold`. If the proof fails, write one by hand. -/
theorem fold_body : fold_fn.BodyOk .none [] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [fold_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `fold` meets its contract: every call of `fold` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem fold_correct : fold_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, fold_body⟩

/-- The proof obligation of the top-level expression `(fold 70)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [fold_fn] (.app (.var "fold") (.int 70)) (fun _ _ => True) [("fold", fold_fn.clos)] μ := by
  simp [fold_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(fold 70)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var "fold") (.int 70)) (fun _ _ => True) [("fold", fold_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [fold_fn]) ⟨trivial, fold_body⟩ (top1_wp μ)
