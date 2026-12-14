import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let inc x = ...`, with its contract. -/
def inc₉_fn : RecFun where
  name := ⟨9, "inc"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "x"⟩) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ (isSInt32 x₇) ∧ ((0 ≤ x₇) ∧ (x₇ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (result₁₀ : Int), arg0 = .int x₇ ∧ res = .int result₁₀ ∧ (isSInt32 result₁₀) ∧ (result₁₀ = (x₇ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `inc`. If the proof fails, write one by hand. -/
theorem inc₉_body : inc₉_fn.BodyOk .none [inc₉_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [inc₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `inc` meets its contract: every call of `inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inc₉_correct : inc₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inc₉_fn]) (.cons .nil inc₉_body) (by simp)

/-- The proof obligation of the top-level expression `(inc 41)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [inc₉_fn] (.app (.var ⟨9, "inc"⟩) (.int 41)) (fun _ _ => True) [(⟨9, "inc"⟩, inc₉_fn.clos)] μ := by
  simp [inc₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(inc 41)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨9, "inc"⟩) (.int 41)) (fun _ _ => True) [(⟨9, "inc"⟩, inc₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [inc₉_fn]) (.cons .nil inc₉_body) (top1_wp μ)
