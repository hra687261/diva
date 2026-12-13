import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let twice x = ...`, with its contract. -/
def twice₉_fn : RecFun where
  name := ⟨9, "twice"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "x"⟩) (.var ⟨7, "x"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨6, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₇ : Int) (total₆ : Int), μ[0]? = some [.int total₆] ∧ arg0 = .int x₇ ∧ (isSInt32 total₆) ∧ (isSInt32 x₇) ∧ ((0 ≤ x₇) ∧ (x₇ < 10))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₇ : Int) (result₁₀ : Int) (total₆ : Int), μ'[0]? = some [.int total₆] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₇ ∧ res = .int result₁₀ ∧ (isSInt32 total₆) ∧ (isSInt32 result₁₀) ∧ (result₁₀ ≥ 0) ∧ (result₁₀ < 18)
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₉_body : twice₉_fn.BodyOk .none [twice₉_fn] := by
  intro va μ ⟨x₇, total₆, hg0, hva, hpre⟩
  subst hva
  simp [twice₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₉_correct : twice₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₉_fn]) (.cons .nil twice₉_body) (by simp)

/-- `let ratio n d = ...`, with its contract. -/
def ratio₁₆_fn : RecFun where
  name := ⟨16, "ratio"⟩
  recursive := false
  x := ⟨11, "n"⟩
  rest := [⟨12, "d"⟩]
  body := (.letin ⟨14, "_"⟩ (.assign (.var ⟨6, "total"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨6, "total"⟩)) (.var ⟨11, "n"⟩)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨11, "n"⟩) (.var ⟨12, "d"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨9, "twice"⟩, twice₉_fn.clos), (⟨6, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0, arg1], μ => ∃ (n₁₁ : Int) (d₁₂ : Int) (total₆ : Int), μ[0]? = some [.int total₆] ∧ arg0 = .int n₁₁ ∧ arg1 = .int d₁₂ ∧ (isSInt32 total₆) ∧ (isSInt32 n₁₁) ∧ (isSInt32 d₁₂) ∧ (d₁₂ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, μ' => ∃ (n₁₁ : Int) (d₁₂ : Int) (result₁₇ : Int) (total₆ : Int), μ'[0]? = some [.int total₆] ∧ arg0 = .int n₁₁ ∧ arg1 = .int d₁₂ ∧ res = .int result₁₇ ∧ (isSInt32 total₆) ∧ (isSInt32 result₁₇)
      | _, _, _, _ => False }

/-- The proof obligation of `ratio`. If the proof fails, write one by hand. -/
theorem ratio₁₆_body : ratio₁₆_fn.BodyOk .none [ratio₁₆_fn, twice₉_fn] := by
  intro va0 va1 μ ⟨n₁₁, d₁₂, total₆, hg0, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [ratio₁₆_fn, twice₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `ratio` meets its contract: every call of `ratio` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ratio₁₆_correct : ratio₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ratio₁₆_fn, twice₉_fn]) (.cons (.cons .nil twice₉_body) ratio₁₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (twice 12) in (let b = ((ratio a) (let %r = (a - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in (let %r = ((let %r = (a + b) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [ratio₁₆_fn, twice₉_fn] (.letin ⟨18, "a"⟩ (.app (.var ⟨9, "twice"⟩) (.int 12)) (.letin ⟨20, "b"⟩ (.app (.app (.var ⟨16, "ratio"⟩) (.var ⟨18, "a"⟩)) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨18, "a"⟩) (.int 3)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨18, "a"⟩) (.var ⟨20, "b"⟩)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.deref (.var ⟨6, "total"⟩))) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨16, "ratio"⟩, ratio₁₆_fn.clos), (⟨9, "twice"⟩, twice₉_fn.clos), (⟨6, "total"⟩, (.ref 0))] [[(.int 0)]] := by
  simp [ratio₁₆_fn, twice₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let a = (twice 12) in (let b = ((ratio a) (let %r = (a - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in (let %r = ((let %r = (a + b) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨18, "a"⟩ (.app (.var ⟨9, "twice"⟩) (.int 12)) (.letin ⟨20, "b"⟩ (.app (.app (.var ⟨16, "ratio"⟩) (.var ⟨18, "a"⟩)) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨18, "a"⟩) (.int 3)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨18, "a"⟩) (.var ⟨20, "b"⟩)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.deref (.var ⟨6, "total"⟩))) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨16, "ratio"⟩, ratio₁₆_fn.clos), (⟨9, "twice"⟩, twice₉_fn.clos), (⟨6, "total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [ratio₁₆_fn, twice₉_fn]) (.cons (.cons .nil twice₉_body) ratio₁₆_body) top1_wp
