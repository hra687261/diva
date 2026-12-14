import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Lib.inc x = ...`, with its contract. -/
def Lib.inc₁₀_fn : RecFun where
  name := ⟨10, "Lib.inc"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ ((-4611686018427387904) ≤ x₈) ∧ (x₈ ≤ 4611686018427387903) ∧ ((0 ≤ x₈) ∧ (x₈ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (r₁₁ : Int), arg0 = .int x₈ ∧ res = .int r₁₁ ∧ ((-4611686018427387904) ≤ r₁₁) ∧ (r₁₁ ≤ 4611686018427387903) ∧ (r₁₁ = (x₈ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `Lib.inc`. If the proof fails, write one by hand. -/
theorem Lib.inc₁₀_body : Lib.inc₁₀_fn.BodyOk .none [Lib.inc₁₀_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [Lib.inc₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Lib.inc` meets its contract: every call of `Lib.inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.inc₁₀_correct : Lib.inc₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.inc₁₀_fn]) (.cons .nil Lib.inc₁₀_body) (by simp)

/-- `let next x = ...`, with its contract. -/
def next₁₃_fn : RecFun where
  name := ⟨13, "next"⟩
  recursive := false
  x := ⟨12, "x"⟩
  body := (.app (.var ⟨10, "Lib.inc"⟩) (.var ⟨12, "x"⟩))
  ρ := [(⟨10, "Lib.inc"⟩, Lib.inc₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₂ : Int), arg0 = .int x₁₂ ∧ ((-4611686018427387904) ≤ x₁₂) ∧ (x₁₂ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₂) ∧ (x₁₂ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₂ : Int) (r₁₄ : Int), arg0 = .int x₁₂ ∧ res = .int r₁₄ ∧ ((-4611686018427387904) ≤ r₁₄) ∧ (r₁₄ ≤ 4611686018427387903) ∧ (r₁₄ = (x₁₂ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₁₃_body : next₁₃_fn.BodyOk .none [next₁₃_fn, Lib.inc₁₀_fn] := by
  intro va μ ⟨x₁₂, hva, hpre⟩
  subst hva
  simp [next₁₃_fn, Lib.inc₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₁₃_correct : next₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₁₃_fn, Lib.inc₁₀_fn]) (.cons (.cons .nil Lib.inc₁₀_body) next₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (next 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₁₃_fn, Lib.inc₁₀_fn] (.letin ⟨15, "_"⟩ (.app (.var ⟨13, "next"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨13, "next"⟩, next₁₃_fn.clos), (⟨10, "Lib.inc"⟩, Lib.inc₁₀_fn.clos)] μ := by
  simp [next₁₃_fn, Lib.inc₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (next 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨15, "_"⟩ (.app (.var ⟨13, "next"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨13, "next"⟩, next₁₃_fn.clos), (⟨10, "Lib.inc"⟩, Lib.inc₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₁₃_fn, Lib.inc₁₀_fn]) (.cons (.cons .nil Lib.inc₁₀_body) next₁₃_body) (top1_wp μ)
