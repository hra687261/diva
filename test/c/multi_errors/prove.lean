import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let twice x = ...`, with its contract. -/
def twice₃_fn : RecFun where
  name := ⟨3, "twice"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "x"⟩) (.var ⟨1, "x"⟩)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁ : Int) (total₀ : Int), μ[0]? = some [.int total₀] ∧ arg0 = .int x₁ ∧ (isSInt32 total₀) ∧ (isSInt32 x₁) ∧ ((0 ≤ x₁) ∧ (x₁ < 10))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁ : Int) (result₄ : Int) (total₀ : Int), μ'[0]? = some [.int total₀] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁ ∧ res = .int result₄ ∧ (isSInt32 total₀) ∧ (isSInt32 result₄) ∧ (result₄ ≥ 0) ∧ (result₄ < 18)
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₃_body : twice₃_fn.BodyOk .none [twice₃_fn] := by
  intro va μ ⟨x₁, total₀, hg0, hva, hpre⟩
  subst hva
  simp [twice₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₃_correct : twice₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₃_fn]) (.cons .nil twice₃_body) (by simp)

/-- `let ratio n d = ...`, with its contract. -/
def ratio₁₀_fn : RecFun where
  name := ⟨10, "ratio"⟩
  recursive := false
  x := ⟨5, "n"⟩
  rest := [⟨6, "d"⟩]
  body := (.letin ⟨8, "_"⟩ (.assign (.var ⟨0, "total"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "total"⟩)) (.var ⟨5, "n"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨-5, "%r"⟩ (.binop .div (.var ⟨5, "n"⟩) (.var ⟨6, "d"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨3, "twice"⟩, twice₃_fn.clos), (⟨0, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0, arg1], μ => ∃ (n₅ : Int) (d₆ : Int) (total₀ : Int), μ[0]? = some [.int total₀] ∧ arg0 = .int n₅ ∧ arg1 = .int d₆ ∧ (isSInt32 total₀) ∧ (isSInt32 n₅) ∧ (isSInt32 d₆) ∧ (d₆ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, μ' => ∃ (n₅ : Int) (d₆ : Int) (result₁₁ : Int) (total₀ : Int), μ'[0]? = some [.int total₀] ∧ arg0 = .int n₅ ∧ arg1 = .int d₆ ∧ res = .int result₁₁ ∧ (isSInt32 total₀) ∧ (isSInt32 result₁₁)
      | _, _, _, _ => False }

/-- The proof obligation of `ratio`. If the proof fails, write one by hand. -/
theorem ratio₁₀_body : ratio₁₀_fn.BodyOk .none [ratio₁₀_fn, twice₃_fn] := by
  intro va0 va1 μ ⟨n₅, d₆, total₀, hg0, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [ratio₁₀_fn, twice₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `ratio` meets its contract: every call of `ratio` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ratio₁₀_correct : ratio₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ratio₁₀_fn, twice₃_fn]) (.cons (.cons .nil twice₃_body) ratio₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (twice 12) in (let b = ((ratio a) (let %r = (a - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in (let %r = ((let %r = (a + b) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [ratio₁₀_fn, twice₃_fn] (.letin ⟨12, "a"⟩ (.app (.var ⟨3, "twice"⟩) (.int 12)) (.letin ⟨14, "b"⟩ (.app (.app (.var ⟨10, "ratio"⟩) (.var ⟨12, "a"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨12, "a"⟩) (.int 3)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨12, "a"⟩) (.var ⟨14, "b"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.deref (.var ⟨0, "total"⟩))) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨10, "ratio"⟩, ratio₁₀_fn.clos), (⟨3, "twice"⟩, twice₃_fn.clos), (⟨0, "total"⟩, (.ref 0))] [[(.int 0)]] := by
  simp [ratio₁₀_fn, twice₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let a = (twice 12) in (let b = ((ratio a) (let %r = (a - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in (let %r = ((let %r = (a + b) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨12, "a"⟩ (.app (.var ⟨3, "twice"⟩) (.int 12)) (.letin ⟨14, "b"⟩ (.app (.app (.var ⟨10, "ratio"⟩) (.var ⟨12, "a"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨12, "a"⟩) (.int 3)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨12, "a"⟩) (.var ⟨14, "b"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.deref (.var ⟨0, "total"⟩))) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨10, "ratio"⟩, ratio₁₀_fn.clos), (⟨3, "twice"⟩, twice₃_fn.clos), (⟨0, "total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [ratio₁₀_fn, twice₃_fn]) (.cons (.cons .nil twice₃_body) ratio₁₀_body) top1_wp
