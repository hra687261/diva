import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec sum n = ...`, with its contract. -/
def sum₇_fn : RecFun where
  name := ⟨7, "sum"⟩
  recursive := true
  x := ⟨8, "n"⟩
  body := (.ite (.binop .le (.var ⟨8, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "n"⟩) (.app (.var ⟨7, "sum"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨8, "n"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ ((-4611686018427387904) ≤ n₈) ∧ (n₈ ≤ 4611686018427387903) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) (r₁₁ : Int), arg0 = .int n₈ ∧ res = .int r₁₁ ∧ ((-4611686018427387904) ≤ r₁₁) ∧ (r₁₁ ≤ 4611686018427387903) ∧ ((0 ≤ r₁₁) ∧ (r₁₁ ≤ (1000 * n₈)))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₇_body : sum₇_fn.BodyOk .none [sum₇_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  simp [sum₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₇_correct : sum₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₇_fn]) (.cons .nil sum₇_body) (by simp)

/-- `next32`, which has no contract. -/
def next32₁₄_val : Value := .clos [] ⟨12, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨12, "x"⟩) (.int 1)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) [(⟨7, "sum"⟩, sum₇_fn.clos)]

/-- The proof obligation of the top-level expression `(let %t2 = (next32 2147483647) in (let %t1 = (sum 10) in (let %r = (%t1 + %t2) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum₇_fn] (.letin ⟨15, "%t2"⟩ (.app (.var ⟨14, "next32"⟩) (.int 2147483647)) (.letin ⟨16, "%t1"⟩ (.app (.var ⟨7, "sum"⟩) (.int 10)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨16, "%t1"⟩) (.var ⟨15, "%t2"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨14, "next32"⟩, next32₁₄_val), (⟨7, "sum"⟩, sum₇_fn.clos)] μ := by
  simp [next32₁₄_val, sum₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %t2 = (next32 2147483647) in (let %t1 = (sum 10) in (let %r = (%t1 + %t2) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨15, "%t2"⟩ (.app (.var ⟨14, "next32"⟩) (.int 2147483647)) (.letin ⟨16, "%t1"⟩ (.app (.var ⟨7, "sum"⟩) (.int 10)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨16, "%t1"⟩) (.var ⟨15, "%t2"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨14, "next32"⟩, next32₁₄_val), (⟨7, "sum"⟩, sum₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₇_fn]) (.cons .nil sum₇_body) (top1_wp μ)
