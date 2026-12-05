import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let twice x = ...`, with its contract. -/
def twice_fn : RecFun where
  name := "twice"
  f := none
  x := "x"
  body := (.letin "%r" (.binop .mul (.var "x") (.int 2)) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r")))
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (x : Int), arg₀ = .int x ∧ (isSInt32 x) ∧ ((0 ≤ x) ∧ (x ≤ 1000))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (x : Int) (result : Int), arg₀ = .int x ∧ res₀ = .int result ∧ (isSInt32 result) ∧ (result = (2 * x))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice_body : twice_fn.BodyOk .none [] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [twice_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_correct : twice_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, twice_body⟩

/-- `let max a b = ...`, with its contract. -/
def max_fn : RecFun where
  name := "max"
  f := none
  x := "a"
  rest := ["b"]
  body := (.ite (.binop .gt (.var "a") (.var "b")) (.var "a") (.var "b"))
  ρ := [("twice", twice_fn.clos)]
  spec := {
    pre := fun
      | [arg₀, arg₁], _ => ∃ (a : Int) (b : Int), arg₀ = .int a ∧ arg₁ = .int b ∧ (isSInt32 a) ∧ (isSInt32 b) ∧ ((0 ≤ a) ∧ ((a ≤ 100) ∧ ((0 ≤ b) ∧ (b ≤ 100))))
      | _, _ => False
    post := fun
      | [arg₀, arg₁], _, res₀, _ => ∃ (a : Int) (b : Int) (result : Int), arg₀ = .int a ∧ arg₁ = .int b ∧ res₀ = .int result ∧ (isSInt32 result) ∧ ((result ≥ a) ∧ ((result ≥ b) ∧ (result ≤ 100)))
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max_body : max_fn.BodyOk .none [twice_fn] := by
  intro va₀ va₁ μ ⟨a, b, hva₀, hva₁, hpre⟩
  subst hva₀ hva₁
  simp [max_fn, twice_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max_correct : max_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_fn]) ⟨⟨trivial, twice_body⟩, max_body⟩

/-- The proof obligation of the top-level expression `(let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [max_fn, twice_fn] (.letin "%r" (.binop .add (.app (.var "twice") (.int 3)) (.app (.app (.var "max") (.int 1)) (.int 2))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (fun _ _ => True) [("max", max_fn.clos), ("twice", twice_fn.clos)] μ := by
  simp [max_fn, twice_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin "%r" (.binop .add (.app (.var "twice") (.int 3)) (.app (.app (.var "max") (.int 1)) (.int 2))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (fun _ _ => True) [("max", max_fn.clos), ("twice", twice_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [max_fn, twice_fn]) ⟨⟨trivial, twice_body⟩, max_body⟩ (top1_wp μ)
