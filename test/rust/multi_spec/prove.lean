import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let lib::inc x = ...`, with its contract. -/
def lib.inc₈_fn : RecFun where
  name := ⟨8, "lib::inc"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "x"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ (isSInt32 x₆) ∧ ((0 ≤ x₆) ∧ (x₆ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) («%result₉» : Int), arg0 = .int x₆ ∧ res = .int «%result₉» ∧ (isSInt32 «%result₉») ∧ («%result₉» = (x₆ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `lib::inc`. If the proof fails, write one by hand. -/
theorem lib.inc₈_body : lib.inc₈_fn.BodyOk .none [lib.inc₈_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [lib.inc₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `lib::inc` meets its contract: every call of `lib::inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem lib.inc₈_correct : lib.inc₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [lib.inc₈_fn]) (.cons .nil lib.inc₈_body) (by simp)

/-- `let next x = ...`, with its contract. -/
def next₁₁_fn : RecFun where
  name := ⟨11, "next"⟩
  recursive := false
  x := ⟨10, "x"⟩
  body := (.app (.var ⟨8, "lib::inc"⟩) (.var ⟨10, "x"⟩))
  ρ := [(⟨8, "lib::inc"⟩, lib.inc₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₀ : Int), arg0 = .int x₁₀ ∧ (isSInt32 x₁₀) ∧ ((0 ≤ x₁₀) ∧ (x₁₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₀ : Int) («%result₁₂» : Int), arg0 = .int x₁₀ ∧ res = .int «%result₁₂» ∧ (isSInt32 «%result₁₂») ∧ («%result₁₂» = (x₁₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₁₁_body : next₁₁_fn.BodyOk .none [next₁₁_fn, lib.inc₈_fn] := by
  intro va μ ⟨x₁₀, hva, hpre⟩
  subst hva
  simp [next₁₁_fn, lib.inc₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₁₁_correct : next₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₁₁_fn, lib.inc₈_fn]) (.cons (.cons .nil lib.inc₈_body) next₁₁_body) (by simp)

/-- The proof obligation of the top-level expression `(next 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₁₁_fn, lib.inc₈_fn] (.app (.var ⟨11, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨11, "next"⟩, next₁₁_fn.clos), (⟨8, "lib::inc"⟩, lib.inc₈_fn.clos)] μ := by
  simp [next₁₁_fn, lib.inc₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(next 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨11, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨11, "next"⟩, next₁₁_fn.clos), (⟨8, "lib::inc"⟩, lib.inc₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₁₁_fn, lib.inc₈_fn]) (.cons (.cons .nil lib.inc₈_body) next₁₁_body) (top1_wp μ)
