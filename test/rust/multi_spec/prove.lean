import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let lib::inc x = ...`, with its contract. -/
def lib.inc₁₀_fn : RecFun where
  name := ⟨10, "lib::inc"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (isSInt32 x₈) ∧ ((0 ≤ x₈) ∧ (x₈ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) («%result₁₁» : Int), arg0 = .int x₈ ∧ res = .int «%result₁₁» ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = (x₈ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `lib::inc`. If the proof fails, write one by hand. -/
theorem lib.inc₁₀_body : lib.inc₁₀_fn.BodyOk .none [lib.inc₁₀_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [lib.inc₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `lib::inc` meets its contract: every call of `lib::inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem lib.inc₁₀_correct : lib.inc₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [lib.inc₁₀_fn]) (.cons .nil lib.inc₁₀_body) (by simp)

/-- `let next x = ...`, with its contract. -/
def next₁₃_fn : RecFun where
  name := ⟨13, "next"⟩
  recursive := false
  x := ⟨12, "x"⟩
  body := (.app (.var ⟨10, "lib::inc"⟩) (.var ⟨12, "x"⟩))
  ρ := [(⟨10, "lib::inc"⟩, lib.inc₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₂ : Int), arg0 = .int x₁₂ ∧ (isSInt32 x₁₂) ∧ ((0 ≤ x₁₂) ∧ (x₁₂ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₂ : Int) («%result₁₄» : Int), arg0 = .int x₁₂ ∧ res = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») ∧ («%result₁₄» = (x₁₂ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₁₃_body : next₁₃_fn.BodyOk .none [next₁₃_fn, lib.inc₁₀_fn] := by
  intro va μ ⟨x₁₂, hva, hpre⟩
  subst hva
  simp [next₁₃_fn, lib.inc₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₁₃_correct : next₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₁₃_fn, lib.inc₁₀_fn]) (.cons (.cons .nil lib.inc₁₀_body) next₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(next 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₁₃_fn, lib.inc₁₀_fn] (.app (.var ⟨13, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨13, "next"⟩, next₁₃_fn.clos), (⟨10, "lib::inc"⟩, lib.inc₁₀_fn.clos)] μ := by
  simp [next₁₃_fn, lib.inc₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(next 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨13, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨13, "next"⟩, next₁₃_fn.clos), (⟨10, "lib::inc"⟩, lib.inc₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₁₃_fn, lib.inc₁₀_fn]) (.cons (.cons .nil lib.inc₁₀_body) next₁₃_body) (top1_wp μ)
