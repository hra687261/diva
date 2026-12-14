import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let lib::inc x = ...`, with its contract. -/
def lib.inc₉_fn : RecFun where
  name := ⟨9, "lib::inc"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "x"⟩) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ (isSInt32 x₇) ∧ ((0 ≤ x₇) ∧ (x₇ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) («%result₁₀» : Int), arg0 = .int x₇ ∧ res = .int «%result₁₀» ∧ (isSInt32 «%result₁₀») ∧ («%result₁₀» = (x₇ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `lib::inc`. If the proof fails, write one by hand. -/
theorem lib.inc₉_body : lib.inc₉_fn.BodyOk .none [lib.inc₉_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [lib.inc₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `lib::inc` meets its contract: every call of `lib::inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem lib.inc₉_correct : lib.inc₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [lib.inc₉_fn]) (.cons .nil lib.inc₉_body) (by simp)

/-- `let next x = ...`, with its contract. -/
def next₁₂_fn : RecFun where
  name := ⟨12, "next"⟩
  recursive := false
  x := ⟨11, "x"⟩
  body := (.app (.var ⟨9, "lib::inc"⟩) (.var ⟨11, "x"⟩))
  ρ := [(⟨9, "lib::inc"⟩, lib.inc₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₁ : Int), arg0 = .int x₁₁ ∧ (isSInt32 x₁₁) ∧ ((0 ≤ x₁₁) ∧ (x₁₁ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₁ : Int) («%result₁₃» : Int), arg0 = .int x₁₁ ∧ res = .int «%result₁₃» ∧ (isSInt32 «%result₁₃») ∧ («%result₁₃» = (x₁₁ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₁₂_body : next₁₂_fn.BodyOk .none [next₁₂_fn, lib.inc₉_fn] := by
  intro va μ ⟨x₁₁, hva, hpre⟩
  subst hva
  simp [next₁₂_fn, lib.inc₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₁₂_correct : next₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₁₂_fn, lib.inc₉_fn]) (.cons (.cons .nil lib.inc₉_body) next₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(next 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₁₂_fn, lib.inc₉_fn] (.app (.var ⟨12, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨12, "next"⟩, next₁₂_fn.clos), (⟨9, "lib::inc"⟩, lib.inc₉_fn.clos)] μ := by
  simp [next₁₂_fn, lib.inc₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(next 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨12, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨12, "next"⟩, next₁₂_fn.clos), (⟨9, "lib::inc"⟩, lib.inc₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₁₂_fn, lib.inc₉_fn]) (.cons (.cons .nil lib.inc₉_body) next₁₂_body) (top1_wp μ)
