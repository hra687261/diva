import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec sum n = ...`, with its contract. -/
def sum₆_fn : RecFun where
  name := ⟨6, "sum"⟩
  recursive := true
  x := ⟨7, "n"⟩
  body := (.ite (.binop .le (.var ⟨7, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "n"⟩) (.app (.var ⟨6, "sum"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨7, "n"⟩) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ ((-4611686018427387904) ≤ n₇) ∧ (n₇ ≤ 4611686018427387903) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) (r₁₀ : Int), arg0 = .int n₇ ∧ res = .int r₁₀ ∧ ((-4611686018427387904) ≤ r₁₀) ∧ (r₁₀ ≤ 4611686018427387903) ∧ ((0 ≤ r₁₀) ∧ (r₁₀ ≤ (1000 * n₇)))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₆_body : sum₆_fn.BodyOk .none [sum₆_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  simp [sum₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₆_correct : sum₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₆_fn]) (.cons .nil sum₆_body) (by simp)

/-- `next32`, which has no contract. -/
def next32₁₃_val : Value := .clos [] ⟨11, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨11, "x"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) [(⟨6, "sum"⟩, sum₆_fn.clos)]

/-- The proof obligation of the top-level expression `(let %t2 = (next32 2147483647) in (let %t1 = (sum 10) in (let %r = (%t1 + %t2) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum₆_fn] (.letin ⟨14, "%t2"⟩ (.app (.var ⟨13, "next32"⟩) (.int 2147483647)) (.letin ⟨15, "%t1"⟩ (.app (.var ⟨6, "sum"⟩) (.int 10)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨15, "%t1"⟩) (.var ⟨14, "%t2"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨13, "next32"⟩, next32₁₃_val), (⟨6, "sum"⟩, sum₆_fn.clos)] μ := by
  simp [next32₁₃_val, sum₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %t2 = (next32 2147483647) in (let %t1 = (sum 10) in (let %r = (%t1 + %t2) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨14, "%t2"⟩ (.app (.var ⟨13, "next32"⟩) (.int 2147483647)) (.letin ⟨15, "%t1"⟩ (.app (.var ⟨6, "sum"⟩) (.int 10)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨15, "%t1"⟩) (.var ⟨14, "%t2"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨13, "next32"⟩, next32₁₃_val), (⟨6, "sum"⟩, sum₆_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₆_fn]) (.cons .nil sum₆_body) (top1_wp μ)
