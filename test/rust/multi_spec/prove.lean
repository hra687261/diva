import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let lib::inc x = ...`, with its contract. -/
def lib.inc₂_fn : RecFun where
  name := ⟨2, "lib::inc"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) («%result₃» : Int), arg0 = .int x₀ ∧ res = .int «%result₃» ∧ (isSInt32 «%result₃») ∧ («%result₃» = (x₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `lib::inc`. If the proof fails, write one by hand. -/
theorem lib.inc₂_body : lib.inc₂_fn.BodyOk .none [lib.inc₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  simp [lib.inc₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `lib::inc` meets its contract: every call of `lib::inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem lib.inc₂_correct : lib.inc₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [lib.inc₂_fn]) (.cons .nil lib.inc₂_body) (by simp)

/-- `let next x = ...`, with its contract. -/
def next₅_fn : RecFun where
  name := ⟨5, "next"⟩
  recursive := false
  x := ⟨4, "x"⟩
  body := (.app (.var ⟨2, "lib::inc"⟩) (.var ⟨4, "x"⟩))
  ρ := [(⟨2, "lib::inc"⟩, lib.inc₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₄ : Int), arg0 = .int x₄ ∧ (isSInt32 x₄) ∧ ((0 ≤ x₄) ∧ (x₄ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₄ : Int) («%result₆» : Int), arg0 = .int x₄ ∧ res = .int «%result₆» ∧ (isSInt32 «%result₆») ∧ («%result₆» = (x₄ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₅_body : next₅_fn.BodyOk .none [next₅_fn, lib.inc₂_fn] := by
  intro va μ ⟨x₄, hva, hpre⟩
  subst hva
  simp [next₅_fn, lib.inc₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₅_correct : next₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₅_fn, lib.inc₂_fn]) (.cons (.cons .nil lib.inc₂_body) next₅_body) (by simp)

/-- The proof obligation of the top-level expression `(next 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₅_fn, lib.inc₂_fn] (.app (.var ⟨5, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨5, "next"⟩, next₅_fn.clos), (⟨2, "lib::inc"⟩, lib.inc₂_fn.clos)] μ := by
  simp [next₅_fn, lib.inc₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(next 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨5, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨5, "next"⟩, next₅_fn.clos), (⟨2, "lib::inc"⟩, lib.inc₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₅_fn, lib.inc₂_fn]) (.cons (.cons .nil lib.inc₂_body) next₅_body) (top1_wp μ)
