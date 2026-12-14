import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let twice x = ...`, with its contract. -/
def twice₁₁_fn : RecFun where
  name := ⟨11, "twice"⟩
  recursive := false
  x := ⟨9, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨9, "x"⟩) (.var ⟨9, "x"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨8, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₉ : Int) (total₈ : Int), μ[0]? = some [.int total₈] ∧ arg0 = .int x₉ ∧ (isSInt32 total₈) ∧ (isSInt32 x₉) ∧ ((0 ≤ x₉) ∧ (x₉ < 10))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₉ : Int) (result₁₂ : Int) (total₈ : Int), μ'[0]? = some [.int total₈] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₉ ∧ res = .int result₁₂ ∧ (isSInt32 total₈) ∧ (isSInt32 result₁₂) ∧ (result₁₂ ≥ 0) ∧ (result₁₂ < 18)
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₁_body : twice₁₁_fn.BodyOk .none [twice₁₁_fn] := by
  intro va μ ⟨x₉, total₈, hg0, hva, hpre⟩
  subst hva
  simp [twice₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₁_correct : twice₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₁₁_fn]) (.cons .nil twice₁₁_body) (by simp)

/-- `let ratio n d = ...`, with its contract. -/
def ratio₁₈_fn : RecFun where
  name := ⟨18, "ratio"⟩
  recursive := false
  x := ⟨13, "n"⟩
  rest := [⟨14, "d"⟩]
  body := (.letin ⟨16, "_"⟩ (.assign (.var ⟨8, "total"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨8, "total"⟩)) (.var ⟨13, "n"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨13, "n"⟩) (.var ⟨14, "d"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨11, "twice"⟩, twice₁₁_fn.clos), (⟨8, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0, arg1], μ => ∃ (n₁₃ : Int) (d₁₄ : Int) (total₈ : Int), μ[0]? = some [.int total₈] ∧ arg0 = .int n₁₃ ∧ arg1 = .int d₁₄ ∧ (isSInt32 total₈) ∧ (isSInt32 n₁₃) ∧ (isSInt32 d₁₄) ∧ (d₁₄ ≠ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, μ' => ∃ (n₁₃ : Int) (d₁₄ : Int) (result₁₉ : Int) (total₈ : Int), μ'[0]? = some [.int total₈] ∧ arg0 = .int n₁₃ ∧ arg1 = .int d₁₄ ∧ res = .int result₁₉ ∧ (isSInt32 total₈) ∧ (isSInt32 result₁₉)
      | _, _, _, _ => False }

/-- The proof obligation of `ratio`. If the proof fails, write one by hand. -/
theorem ratio₁₈_body : ratio₁₈_fn.BodyOk .none [ratio₁₈_fn, twice₁₁_fn] := by
  intro va0 va1 μ ⟨n₁₃, d₁₄, total₈, hg0, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [ratio₁₈_fn, twice₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `ratio` meets its contract: every call of `ratio` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ratio₁₈_correct : ratio₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ratio₁₈_fn, twice₁₁_fn]) (.cons (.cons .nil twice₁₁_body) ratio₁₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (twice 12) in (let b = ((ratio a) (let %r = (a - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in (let %r = ((let %r = (a + b) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [ratio₁₈_fn, twice₁₁_fn] (.letin ⟨20, "a"⟩ (.app (.var ⟨11, "twice"⟩) (.int 12)) (.letin ⟨22, "b"⟩ (.app (.app (.var ⟨18, "ratio"⟩) (.var ⟨20, "a"⟩)) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨20, "a"⟩) (.int 3)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨20, "a"⟩) (.var ⟨22, "b"⟩)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.deref (.var ⟨8, "total"⟩))) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨18, "ratio"⟩, ratio₁₈_fn.clos), (⟨11, "twice"⟩, twice₁₁_fn.clos), (⟨8, "total"⟩, (.ref 0))] [[(.int 0)]] := by
  simp [ratio₁₈_fn, twice₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let a = (twice 12) in (let b = ((ratio a) (let %r = (a - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in (let %r = ((let %r = (a + b) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨20, "a"⟩ (.app (.var ⟨11, "twice"⟩) (.int 12)) (.letin ⟨22, "b"⟩ (.app (.app (.var ⟨18, "ratio"⟩) (.var ⟨20, "a"⟩)) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨20, "a"⟩) (.int 3)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨20, "a"⟩) (.var ⟨22, "b"⟩)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.deref (.var ⟨8, "total"⟩))) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨18, "ratio"⟩, ratio₁₈_fn.clos), (⟨11, "twice"⟩, twice₁₁_fn.clos), (⟨8, "total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [ratio₁₈_fn, twice₁₁_fn]) (.cons (.cons .nil twice₁₁_body) ratio₁₈_body) top1_wp
