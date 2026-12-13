import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Lib.twice x = ...`, with its contract. -/
def Lib.twice₈_fn : RecFun where
  name := ⟨8, "Lib.twice"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "x"⟩) (.var ⟨6, "x"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ ((-4611686018427387904) ≤ x₆) ∧ (x₆ ≤ 4611686018427387903) ∧ ((0 ≤ x₆) ∧ (x₆ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (r₉ : Int), arg0 = .int x₆ ∧ res = .int r₉ ∧ ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ = (2 * x₆))
      | _, _, _, _ => False }

/-- The proof obligation of `Lib.twice`. If the proof fails, write one by hand. -/
theorem Lib.twice₈_body : Lib.twice₈_fn.BodyOk .none [Lib.twice₈_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [Lib.twice₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Lib.twice` meets its contract: every call of `Lib.twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.twice₈_correct : Lib.twice₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.twice₈_fn]) (.cons .nil Lib.twice₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (Lib.twice 4) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Lib.twice₈_fn] (.letin ⟨10, "_"⟩ (.app (.var ⟨8, "Lib.twice"⟩) (.int 4)) .unit) (fun _ _ => True) [(⟨8, "Lib.twice"⟩, Lib.twice₈_fn.clos)] μ := by
  simp [Lib.twice₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (Lib.twice 4) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨10, "_"⟩ (.app (.var ⟨8, "Lib.twice"⟩) (.int 4)) .unit) (fun _ _ => True) [(⟨8, "Lib.twice"⟩, Lib.twice₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [Lib.twice₈_fn]) (.cons .nil Lib.twice₈_body) (top1_wp μ)
