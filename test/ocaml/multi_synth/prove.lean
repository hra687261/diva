import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Lib.twice x = ...`, with its contract. -/
def Lib.twice₉_fn : RecFun where
  name := ⟨9, "Lib.twice"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "x"⟩) (.var ⟨7, "x"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ ((-4611686018427387904) ≤ x₇) ∧ (x₇ ≤ 4611686018427387903) ∧ ((0 ≤ x₇) ∧ (x₇ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (r₁₀ : Int), arg0 = .int x₇ ∧ res = .int r₁₀ ∧ ((-4611686018427387904) ≤ r₁₀) ∧ (r₁₀ ≤ 4611686018427387903) ∧ (r₁₀ = (2 * x₇))
      | _, _, _, _ => False }

/-- The proof obligation of `Lib.twice`. If the proof fails, write one by hand. -/
theorem Lib.twice₉_body : Lib.twice₉_fn.BodyOk .none [Lib.twice₉_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [Lib.twice₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Lib.twice` meets its contract: every call of `Lib.twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.twice₉_correct : Lib.twice₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.twice₉_fn]) (.cons .nil Lib.twice₉_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (Lib.twice 4) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Lib.twice₉_fn] (.letin ⟨11, "_"⟩ (.app (.var ⟨9, "Lib.twice"⟩) (.int 4)) .unit) (fun _ _ => True) [(⟨9, "Lib.twice"⟩, Lib.twice₉_fn.clos)] μ := by
  simp [Lib.twice₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (Lib.twice 4) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨11, "_"⟩ (.app (.var ⟨9, "Lib.twice"⟩) (.int 4)) .unit) (fun _ _ => True) [(⟨9, "Lib.twice"⟩, Lib.twice₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [Lib.twice₉_fn]) (.cons .nil Lib.twice₉_body) (top1_wp μ)
