import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Util.next x = ...`, with its contract. -/
def Util.next₈_fn : RecFun where
  name := ⟨8, "Util.next"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "x"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ ((-4611686018427387904) ≤ x₆) ∧ (x₆ ≤ 4611686018427387903) ∧ ((0 ≤ x₆) ∧ (x₆ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (r₉ : Int), arg0 = .int x₆ ∧ res = .int r₉ ∧ ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ = (x₆ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `Util.next`. If the proof fails, write one by hand. -/
theorem Util.next₈_body : Util.next₈_fn.BodyOk .none [Util.next₈_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [Util.next₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Util.next` meets its contract: every call of `Util.next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Util.next₈_correct : Util.next₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Util.next₈_fn]) (.cons .nil Util.next₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (Util.next 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Util.next₈_fn] (.letin ⟨10, "_"⟩ (.app (.var ⟨8, "Util.next"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨8, "Util.next"⟩, Util.next₈_fn.clos)] μ := by
  simp [Util.next₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (Util.next 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨10, "_"⟩ (.app (.var ⟨8, "Util.next"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨8, "Util.next"⟩, Util.next₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [Util.next₈_fn]) (.cons .nil Util.next₈_body) (top1_wp μ)
