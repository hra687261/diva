import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let max a b = ...`, with its contract. -/
def max_fn : RecFun where
  name := "max"
  f := none
  x := "a"
  rest := ["b"]
  body := (.ite (.binop .gt (.var "a") (.var "b")) (.var "a") (.var "b"))
  ρ := []
  spec := {
    pre := fun
      | [arg₀, arg₁], _ => ∃ (a : Int) (b : Int), arg₀ = .int a ∧ arg₁ = .int b ∧ (isSInt32 a) ∧ (isSInt32 b)
      | _, _ => False
    post := fun
      | [arg₀, arg₁], _, res₀, _ => ∃ (a : Int) (b : Int) (result : Int), arg₀ = .int a ∧ arg₁ = .int b ∧ res₀ = .int result ∧ (isSInt32 result) ∧ ((result ≥ a) ∧ ((result ≥ b) ∧ ((result = a) ∨ (result = b))))
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max_body : max_fn.BodyOk .none [] := by
  intro va₀ va₁ μ ⟨a, b, hva₀, hva₁, hpre⟩
  subst hva₀ hva₁
  simp [max_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max_correct : max_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, max_body⟩

/-- The proof obligation of the top-level expression `((max 3) 4)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [max_fn] (.app (.app (.var "max") (.int 3)) (.int 4)) (fun _ _ => True) [("max", max_fn.clos)] μ := by
  simp [max_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `((max 3) 4)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var "max") (.int 3)) (.int 4)) (fun _ _ => True) [("max", max_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [max_fn]) ⟨trivial, max_body⟩ (top1_wp μ)
