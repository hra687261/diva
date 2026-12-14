import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let dec n = ...`, with its contract. -/
def dec₁₀_fn : RecFun where
  name := ⟨10, "dec"⟩
  recursive := false
  x := ⟨8, "n"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨8, "n"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ (isSInt32 n₈) ∧ (n₈ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) (result₁₁ : Int), arg0 = .int n₈ ∧ res = .int result₁₁ ∧ (isSInt32 result₁₁) ∧ (result₁₁ = (n₈ - 1))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₁₀_body : dec₁₀_fn.BodyOk .none [dec₁₀_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  simp [dec₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₁₀_correct : dec₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₁₀_fn]) (.cons .nil dec₁₀_body) (by simp)

/-- The functions of `let rec even and odd`: the name, the parameter and the
    body of each one. -/
def even₁₂_group : Group := [
  (⟨12, "even"⟩, ⟨14, "n"⟩, (.ite (.binop .eq (.var ⟨14, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨13, "odd"⟩) (.app (.var ⟨10, "dec"⟩) (.var ⟨14, "n"⟩))))),
  (⟨13, "odd"⟩, ⟨16, "n"⟩, (.ite (.binop .eq (.var ⟨16, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨12, "even"⟩) (.app (.var ⟨10, "dec"⟩) (.var ⟨16, "n"⟩)))))]

/-- `let rec even n = ...`, with its contract. -/
def even₁₂_fn : RecFun where
  name := ⟨12, "even"⟩
  recursive := true
  x := ⟨14, "n"⟩
  body := (.ite (.binop .eq (.var ⟨14, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨13, "odd"⟩) (.app (.var ⟨10, "dec"⟩) (.var ⟨14, "n"⟩))))
  ρ := [(⟨10, "dec"⟩, dec₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₄ : Int), arg0 = .int n₁₄ ∧ (isSInt32 n₁₄) ∧ (n₁₄ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₄ : Int) (result₁₅ : Int), arg0 = .int n₁₄ ∧ res = .int result₁₅ ∧ (isSInt32 result₁₅)
      | _, _, _, _ => False }
  group := even₁₂_group

/-- `let rec odd n = ...`, with its contract. -/
def odd₁₃_fn : RecFun where
  name := ⟨13, "odd"⟩
  recursive := true
  x := ⟨16, "n"⟩
  body := (.ite (.binop .eq (.var ⟨16, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨12, "even"⟩) (.app (.var ⟨10, "dec"⟩) (.var ⟨16, "n"⟩))))
  ρ := [(⟨10, "dec"⟩, dec₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₆ : Int), arg0 = .int n₁₆ ∧ (isSInt32 n₁₆) ∧ (n₁₆ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₆ : Int) (result₁₇ : Int), arg0 = .int n₁₆ ∧ res = .int result₁₇ ∧ (isSInt32 result₁₇)
      | _, _, _, _ => False }
  group := even₁₂_group

/-- The proof obligation of `even`. If the proof fails, write one by hand. -/
theorem even₁₂_body : even₁₂_fn.BodyOk .none [even₁₂_fn, odd₁₃_fn, dec₁₀_fn] := by
  intro va μ ⟨n₁₄, hva, hpre⟩
  subst hva
  simp [odd₁₃_fn, even₁₂_fn, even₁₂_group, dec₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `odd`. If the proof fails, write one by hand. -/
theorem odd₁₃_body : odd₁₃_fn.BodyOk .none [even₁₂_fn, odd₁₃_fn, dec₁₀_fn] := by
  intro va μ ⟨n₁₆, hva, hpre⟩
  subst hva
  simp [odd₁₃_fn, even₁₂_fn, even₁₂_group, dec₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `even` meets its contract: every call of `even` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem even₁₂_correct : even₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₁₂_fn, odd₁₃_fn, dec₁₀_fn]) (.group [even₁₂_fn, odd₁₃_fn] [dec₁₀_fn] (.cons .nil dec₁₀_body) ⟨even₁₂_body, odd₁₃_body, trivial⟩) (by simp)

/-- `odd` meets its contract: every call of `odd` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem odd₁₃_correct : odd₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₁₂_fn, odd₁₃_fn, dec₁₀_fn]) (.group [even₁₂_fn, odd₁₃_fn] [dec₁₀_fn] (.cons .nil dec₁₀_body) ⟨even₁₂_body, odd₁₃_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(even 4)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [even₁₂_fn, odd₁₃_fn, dec₁₀_fn] (.app (.var ⟨12, "even"⟩) (.int 4)) (fun _ _ => True) [(⟨12, "even"⟩, even₁₂_fn.clos), (⟨13, "odd"⟩, odd₁₃_fn.clos), (⟨10, "dec"⟩, dec₁₀_fn.clos)] μ := by
  simp [odd₁₃_fn, even₁₂_fn, even₁₂_group, dec₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(even 4)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨12, "even"⟩) (.int 4)) (fun _ _ => True) [(⟨12, "even"⟩, even₁₂_fn.clos), (⟨13, "odd"⟩, odd₁₃_fn.clos), (⟨10, "dec"⟩, dec₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [even₁₂_fn, odd₁₃_fn, dec₁₀_fn]) (.group [even₁₂_fn, odd₁₃_fn] [dec₁₀_fn] (.cons .nil dec₁₀_body) ⟨even₁₂_body, odd₁₃_body, trivial⟩) (top1_wp μ)
