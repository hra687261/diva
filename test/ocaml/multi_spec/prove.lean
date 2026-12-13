import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Lib.inc x = ...`, with its contract. -/
def Lib.inc₈_fn : RecFun where
  name := ⟨8, "Lib.inc"⟩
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

/-- The proof obligation of `Lib.inc`. If the proof fails, write one by hand. -/
theorem Lib.inc₈_body : Lib.inc₈_fn.BodyOk .none [Lib.inc₈_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [Lib.inc₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Lib.inc` meets its contract: every call of `Lib.inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.inc₈_correct : Lib.inc₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.inc₈_fn]) (.cons .nil Lib.inc₈_body) (by simp)

/-- `let next x = ...`, with its contract. -/
def next₁₁_fn : RecFun where
  name := ⟨11, "next"⟩
  recursive := false
  x := ⟨10, "x"⟩
  body := (.app (.var ⟨8, "Lib.inc"⟩) (.var ⟨10, "x"⟩))
  ρ := [(⟨8, "Lib.inc"⟩, Lib.inc₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₀ : Int), arg0 = .int x₁₀ ∧ ((-4611686018427387904) ≤ x₁₀) ∧ (x₁₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₀) ∧ (x₁₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₀ : Int) (r₁₂ : Int), arg0 = .int x₁₀ ∧ res = .int r₁₂ ∧ ((-4611686018427387904) ≤ r₁₂) ∧ (r₁₂ ≤ 4611686018427387903) ∧ (r₁₂ = (x₁₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₁₁_body : next₁₁_fn.BodyOk .none [next₁₁_fn, Lib.inc₈_fn] := by
  intro va μ ⟨x₁₀, hva, hpre⟩
  subst hva
  simp [next₁₁_fn, Lib.inc₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₁₁_correct : next₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₁₁_fn, Lib.inc₈_fn]) (.cons (.cons .nil Lib.inc₈_body) next₁₁_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (next 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₁₁_fn, Lib.inc₈_fn] (.letin ⟨13, "_"⟩ (.app (.var ⟨11, "next"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨11, "next"⟩, next₁₁_fn.clos), (⟨8, "Lib.inc"⟩, Lib.inc₈_fn.clos)] μ := by
  simp [next₁₁_fn, Lib.inc₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (next 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨13, "_"⟩ (.app (.var ⟨11, "next"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨11, "next"⟩, next₁₁_fn.clos), (⟨8, "Lib.inc"⟩, Lib.inc₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₁₁_fn, Lib.inc₈_fn]) (.cons (.cons .nil Lib.inc₈_body) next₁₁_body) (top1_wp μ)
