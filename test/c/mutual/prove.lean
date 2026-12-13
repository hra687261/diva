import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let dec n = ...`, with its contract. -/
def dec₈_fn : RecFun where
  name := ⟨8, "dec"⟩
  recursive := false
  x := ⟨6, "n"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨6, "n"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₆ : Int), arg0 = .int n₆ ∧ (isSInt32 n₆) ∧ (n₆ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₆ : Int) (result₉ : Int), arg0 = .int n₆ ∧ res = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ = (n₆ - 1))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₈_body : dec₈_fn.BodyOk .none [dec₈_fn] := by
  intro va μ ⟨n₆, hva, hpre⟩
  subst hva
  simp [dec₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₈_correct : dec₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₈_fn]) (.cons .nil dec₈_body) (by simp)

/-- The functions of `let rec even and odd`: the name, the parameter and the
    body of each one. -/
def even₁₀_group : Group := [
  (⟨10, "even"⟩, ⟨12, "n"⟩, (.ite (.binop .eq (.var ⟨12, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨11, "odd"⟩) (.app (.var ⟨8, "dec"⟩) (.var ⟨12, "n"⟩))))),
  (⟨11, "odd"⟩, ⟨14, "n"⟩, (.ite (.binop .eq (.var ⟨14, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨10, "even"⟩) (.app (.var ⟨8, "dec"⟩) (.var ⟨14, "n"⟩)))))]

/-- `let rec even n = ...`, with its contract. -/
def even₁₀_fn : RecFun where
  name := ⟨10, "even"⟩
  recursive := true
  x := ⟨12, "n"⟩
  body := (.ite (.binop .eq (.var ⟨12, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨11, "odd"⟩) (.app (.var ⟨8, "dec"⟩) (.var ⟨12, "n"⟩))))
  ρ := [(⟨8, "dec"⟩, dec₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₂ : Int), arg0 = .int n₁₂ ∧ (isSInt32 n₁₂) ∧ (n₁₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₂ : Int) (result₁₃ : Int), arg0 = .int n₁₂ ∧ res = .int result₁₃ ∧ (isSInt32 result₁₃)
      | _, _, _, _ => False }
  group := even₁₀_group

/-- `let rec odd n = ...`, with its contract. -/
def odd₁₁_fn : RecFun where
  name := ⟨11, "odd"⟩
  recursive := true
  x := ⟨14, "n"⟩
  body := (.ite (.binop .eq (.var ⟨14, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨10, "even"⟩) (.app (.var ⟨8, "dec"⟩) (.var ⟨14, "n"⟩))))
  ρ := [(⟨8, "dec"⟩, dec₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₄ : Int), arg0 = .int n₁₄ ∧ (isSInt32 n₁₄) ∧ (n₁₄ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₄ : Int) (result₁₅ : Int), arg0 = .int n₁₄ ∧ res = .int result₁₅ ∧ (isSInt32 result₁₅)
      | _, _, _, _ => False }
  group := even₁₀_group

/-- The proof obligation of `even`. If the proof fails, write one by hand. -/
theorem even₁₀_body : even₁₀_fn.BodyOk .none [even₁₀_fn, odd₁₁_fn, dec₈_fn] := by
  intro va μ ⟨n₁₂, hva, hpre⟩
  subst hva
  simp [odd₁₁_fn, even₁₀_fn, even₁₀_group, dec₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `odd`. If the proof fails, write one by hand. -/
theorem odd₁₁_body : odd₁₁_fn.BodyOk .none [even₁₀_fn, odd₁₁_fn, dec₈_fn] := by
  intro va μ ⟨n₁₄, hva, hpre⟩
  subst hva
  simp [odd₁₁_fn, even₁₀_fn, even₁₀_group, dec₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `even` meets its contract: every call of `even` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem even₁₀_correct : even₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₁₀_fn, odd₁₁_fn, dec₈_fn]) (.group [even₁₀_fn, odd₁₁_fn] [dec₈_fn] (.cons .nil dec₈_body) ⟨even₁₀_body, odd₁₁_body, trivial⟩) (by simp)

/-- `odd` meets its contract: every call of `odd` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem odd₁₁_correct : odd₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₁₀_fn, odd₁₁_fn, dec₈_fn]) (.group [even₁₀_fn, odd₁₁_fn] [dec₈_fn] (.cons .nil dec₈_body) ⟨even₁₀_body, odd₁₁_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(even 4)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [even₁₀_fn, odd₁₁_fn, dec₈_fn] (.app (.var ⟨10, "even"⟩) (.int 4)) (fun _ _ => True) [(⟨10, "even"⟩, even₁₀_fn.clos), (⟨11, "odd"⟩, odd₁₁_fn.clos), (⟨8, "dec"⟩, dec₈_fn.clos)] μ := by
  simp [odd₁₁_fn, even₁₀_fn, even₁₀_group, dec₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(even 4)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨10, "even"⟩) (.int 4)) (fun _ _ => True) [(⟨10, "even"⟩, even₁₀_fn.clos), (⟨11, "odd"⟩, odd₁₁_fn.clos), (⟨8, "dec"⟩, dec₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [even₁₀_fn, odd₁₁_fn, dec₈_fn]) (.group [even₁₀_fn, odd₁₁_fn] [dec₈_fn] (.cons .nil dec₈_body) ⟨even₁₀_body, odd₁₁_body, trivial⟩) (top1_wp μ)
