import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let max a b = ...`, with its contract. -/
def max₈_fn : RecFun where
  name := ⟨8, "max"⟩
  recursive := false
  x := ⟨6, "a"⟩
  rest := [⟨7, "b"⟩]
  body := (.ite (.binop .gt (.var ⟨6, "a"⟩) (.var ⟨7, "b"⟩)) (.var ⟨6, "a"⟩) (.var ⟨7, "b"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₆ : Int) (b₇ : Int), arg0 = .int a₆ ∧ arg1 = .int b₇ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₆ : Int) (b₇ : Int) (r₉ : Int), arg0 = .int a₆ ∧ arg1 = .int b₇ ∧ res = .int r₉ ∧ ((r₉ ≥ a₆) ∧ ((r₉ ≥ b₇) ∧ ((r₉ = a₆) ∨ (r₉ = b₇))))
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₈_body : max₈_fn.BodyOk .none [max₈_fn] := by
  intro va0 va1 μ ⟨a₆, b₇, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [max₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₈_correct : max₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₈_fn]) (.cons .nil max₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = ((max 3) 4) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [max₈_fn] (.letin ⟨10, "_"⟩ (.app (.app (.var ⟨8, "max"⟩) (.int 3)) (.int 4)) .unit) (fun _ _ => True) [(⟨8, "max"⟩, max₈_fn.clos)] μ := by
  simp [max₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = ((max 3) 4) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨10, "_"⟩ (.app (.app (.var ⟨8, "max"⟩) (.int 3)) (.int 4)) .unit) (fun _ _ => True) [(⟨8, "max"⟩, max₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [max₈_fn]) (.cons .nil max₈_body) (top1_wp μ)
