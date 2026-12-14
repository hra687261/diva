import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec sum n = ...`, with its contract. -/
def sum₈_fn : RecFun where
  name := ⟨8, "sum"⟩
  recursive := true
  x := ⟨9, "n"⟩
  body := (.ite (.binop .le (.var ⟨9, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨9, "n"⟩) (.app (.var ⟨8, "sum"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨9, "n"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₉ : Int), arg0 = .int n₉ ∧ ((-4611686018427387904) ≤ n₉) ∧ (n₉ ≤ 4611686018427387903) ∧ ((0 ≤ n₉) ∧ (n₉ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₉ : Int) (r₁₂ : Int), arg0 = .int n₉ ∧ res = .int r₁₂ ∧ ((-4611686018427387904) ≤ r₁₂) ∧ (r₁₂ ≤ 4611686018427387903) ∧ ((0 ≤ r₁₂) ∧ (r₁₂ ≤ (1000 * n₉)))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₈_body : sum₈_fn.BodyOk .none [sum₈_fn] := by
  intro va μ ⟨n₉, hva, hpre⟩
  subst hva
  simp [sum₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₈_correct : sum₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₈_fn]) (.cons .nil sum₈_body) (by simp)

/-- `next32`, which has no contract. -/
def next32₁₅_val : Value := .clos [] ⟨13, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨13, "x"⟩) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) [(⟨8, "sum"⟩, sum₈_fn.clos)]

/-- The proof obligation of the top-level expression `(let %t2 = (next32 2147483647) in (let %t1 = (sum 10) in (let %r = (%t1 + %t2) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum₈_fn] (.letin ⟨16, "%t2"⟩ (.app (.var ⟨15, "next32"⟩) (.int 2147483647)) (.letin ⟨17, "%t1"⟩ (.app (.var ⟨8, "sum"⟩) (.int 10)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨17, "%t1"⟩) (.var ⟨16, "%t2"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨15, "next32"⟩, next32₁₅_val), (⟨8, "sum"⟩, sum₈_fn.clos)] μ := by
  simp [next32₁₅_val, sum₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %t2 = (next32 2147483647) in (let %t1 = (sum 10) in (let %r = (%t1 + %t2) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨16, "%t2"⟩ (.app (.var ⟨15, "next32"⟩) (.int 2147483647)) (.letin ⟨17, "%t1"⟩ (.app (.var ⟨8, "sum"⟩) (.int 10)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨17, "%t1"⟩) (.var ⟨16, "%t2"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨15, "next32"⟩, next32₁₅_val), (⟨8, "sum"⟩, sum₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₈_fn]) (.cons .nil sum₈_body) (top1_wp μ)
