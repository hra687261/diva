import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let twice x = ...`, with its contract. -/
def twice₁₀_fn : RecFun where
  name := ⟨10, "twice"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨7, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₈ : Int) (total₇ : Int), μ[0]? = some [.int total₇] ∧ arg0 = .int x₈ ∧ (isSInt32 total₇) ∧ (isSInt32 x₈) ∧ ((0 ≤ x₈) ∧ (x₈ < 10))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₈ : Int) (result₁₁ : Int) (total₇ : Int), μ'[0]? = some [.int total₇] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₈ ∧ res = .int result₁₁ ∧ (isSInt32 total₇) ∧ (isSInt32 result₁₁) ∧ (result₁₁ ≥ 0) ∧ (result₁₁ < 18)
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₀_body : twice₁₀_fn.BodyOk .none [twice₁₀_fn] := by
  intro va μ ⟨x₈, total₇, hg0, hva, hpre⟩
  subst hva
  simp [twice₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₀_correct : twice₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₁₀_fn]) (.cons .nil twice₁₀_body) (by simp)

/-- `let ratio n d = ...`, with its contract. -/
def ratio₁₇_fn : RecFun where
  name := ⟨17, "ratio"⟩
  recursive := false
  x := ⟨12, "n"⟩
  rest := [⟨13, "d"⟩]
  body := (.letin ⟨15, "_"⟩ (.assign (.var ⟨7, "total"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨7, "total"⟩)) (.var ⟨12, "n"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨12, "n"⟩) (.var ⟨13, "d"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨10, "twice"⟩, twice₁₀_fn.clos), (⟨7, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0, arg1], μ => ∃ (n₁₂ : Int) (d₁₃ : Int) (total₇ : Int), μ[0]? = some [.int total₇] ∧ arg0 = .int n₁₂ ∧ arg1 = .int d₁₃ ∧ (isSInt32 total₇) ∧ (isSInt32 n₁₂) ∧ (isSInt32 d₁₃) ∧ (d₁₃ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, μ' => ∃ (n₁₂ : Int) (d₁₃ : Int) (result₁₈ : Int) (total₇ : Int), μ'[0]? = some [.int total₇] ∧ arg0 = .int n₁₂ ∧ arg1 = .int d₁₃ ∧ res = .int result₁₈ ∧ (isSInt32 total₇) ∧ (isSInt32 result₁₈)
      | _, _, _, _ => False }

/-- The proof obligation of `ratio`. If the proof fails, write one by hand. -/
theorem ratio₁₇_body : ratio₁₇_fn.BodyOk .none [ratio₁₇_fn, twice₁₀_fn] := by
  intro va0 va1 μ ⟨n₁₂, d₁₃, total₇, hg0, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [ratio₁₇_fn, twice₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `ratio` meets its contract: every call of `ratio` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ratio₁₇_correct : ratio₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ratio₁₇_fn, twice₁₀_fn]) (.cons (.cons .nil twice₁₀_body) ratio₁₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (twice 12) in (let b = ((ratio a) (let %r = (a - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in (let %r = ((let %r = (a + b) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [ratio₁₇_fn, twice₁₀_fn] (.letin ⟨19, "a"⟩ (.app (.var ⟨10, "twice"⟩) (.int 12)) (.letin ⟨21, "b"⟩ (.app (.app (.var ⟨17, "ratio"⟩) (.var ⟨19, "a"⟩)) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨19, "a"⟩) (.int 3)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨19, "a"⟩) (.var ⟨21, "b"⟩)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.deref (.var ⟨7, "total"⟩))) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨17, "ratio"⟩, ratio₁₇_fn.clos), (⟨10, "twice"⟩, twice₁₀_fn.clos), (⟨7, "total"⟩, (.ref 0))] [[(.int 0)]] := by
  simp [ratio₁₇_fn, twice₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let a = (twice 12) in (let b = ((ratio a) (let %r = (a - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in (let %r = ((let %r = (a + b) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨19, "a"⟩ (.app (.var ⟨10, "twice"⟩) (.int 12)) (.letin ⟨21, "b"⟩ (.app (.app (.var ⟨17, "ratio"⟩) (.var ⟨19, "a"⟩)) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨19, "a"⟩) (.int 3)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨19, "a"⟩) (.var ⟨21, "b"⟩)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.deref (.var ⟨7, "total"⟩))) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨17, "ratio"⟩, ratio₁₇_fn.clos), (⟨10, "twice"⟩, twice₁₀_fn.clos), (⟨7, "total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [ratio₁₇_fn, twice₁₀_fn]) (.cons (.cons .nil twice₁₀_body) ratio₁₇_body) top1_wp
