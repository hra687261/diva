import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Util.next x = ...`, with its contract. -/
def Util.next₉_fn : RecFun where
  name := ⟨9, "Util.next"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "x"⟩) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ ((-4611686018427387904) ≤ x₇) ∧ (x₇ ≤ 4611686018427387903) ∧ ((0 ≤ x₇) ∧ (x₇ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (r₁₀ : Int), arg0 = .int x₇ ∧ res = .int r₁₀ ∧ ((-4611686018427387904) ≤ r₁₀) ∧ (r₁₀ ≤ 4611686018427387903) ∧ (r₁₀ = (x₇ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `Util.next`. If the proof fails, write one by hand. -/
theorem Util.next₉_body : Util.next₉_fn.BodyOk .none [Util.next₉_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [Util.next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Util.next` meets its contract: every call of `Util.next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Util.next₉_correct : Util.next₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Util.next₉_fn]) (.cons .nil Util.next₉_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (Util.next 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Util.next₉_fn] (.letin ⟨11, "_"⟩ (.app (.var ⟨9, "Util.next"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨9, "Util.next"⟩, Util.next₉_fn.clos)] μ := by
  simp [Util.next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (Util.next 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨11, "_"⟩ (.app (.var ⟨9, "Util.next"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨9, "Util.next"⟩, Util.next₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [Util.next₉_fn]) (.cons .nil Util.next₉_body) (top1_wp μ)
