import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Lib.twice x = ...`, with its contract. -/
def Lib.twice₁₀_fn : RecFun where
  name := ⟨10, "Lib.twice"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ ((-4611686018427387904) ≤ x₈) ∧ (x₈ ≤ 4611686018427387903) ∧ ((0 ≤ x₈) ∧ (x₈ < 10))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (r₁₁ : Int), arg0 = .int x₈ ∧ res = .int r₁₁ ∧ ((-4611686018427387904) ≤ r₁₁) ∧ (r₁₁ ≤ 4611686018427387903) ∧ (r₁₁ ≥ 0) ∧ (r₁₁ < 18)
      | _, _, _, _ => False }

/-- The proof obligation of `Lib.twice`. If the proof fails, write one by hand. -/
theorem Lib.twice₁₀_body : Lib.twice₁₀_fn.BodyOk .none [Lib.twice₁₀_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [Lib.twice₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Lib.twice` meets its contract: every call of `Lib.twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.twice₁₀_correct : Lib.twice₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.twice₁₀_fn]) (.cons .nil Lib.twice₁₀_body) (by simp)

/-- `Lib.ratio`, which has no contract. -/
def Lib.ratio₁₅_val : Value := .clos [] ⟨12, "n"⟩ (.lam ⟨13, "d"⟩ (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨12, "n"⟩) (.var ⟨13, "d"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) [(⟨10, "Lib.twice"⟩, Lib.twice₁₀_fn.clos)]

/-- The proof obligation of the top-level expression `(let a = (Lib.twice 12) in (let _ = ((Lib.ratio a) (let %r = (a - 24) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in ()))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Lib.twice₁₀_fn] (.letin ⟨16, "a"⟩ (.app (.var ⟨10, "Lib.twice"⟩) (.int 12)) (.letin ⟨18, "_"⟩ (.app (.app (.var ⟨15, "Lib.ratio"⟩) (.var ⟨16, "a"⟩)) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨16, "a"⟩) (.int 24)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) .unit)) (fun _ _ => True) [(⟨15, "Lib.ratio"⟩, Lib.ratio₁₅_val), (⟨10, "Lib.twice"⟩, Lib.twice₁₀_fn.clos)] μ := by
  simp [Lib.ratio₁₅_val, Lib.twice₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let a = (Lib.twice 12) in (let _ = ((Lib.ratio a) (let %r = (a - 24) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in ()))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨16, "a"⟩ (.app (.var ⟨10, "Lib.twice"⟩) (.int 12)) (.letin ⟨18, "_"⟩ (.app (.app (.var ⟨15, "Lib.ratio"⟩) (.var ⟨16, "a"⟩)) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨16, "a"⟩) (.int 24)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) .unit)) (fun _ _ => True) [(⟨15, "Lib.ratio"⟩, Lib.ratio₁₅_val), (⟨10, "Lib.twice"⟩, Lib.twice₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [Lib.twice₁₀_fn]) (.cons .nil Lib.twice₁₀_body) (top1_wp μ)
