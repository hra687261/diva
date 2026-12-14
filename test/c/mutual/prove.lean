import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let dec n = ...`, with its contract. -/
def dec₉_fn : RecFun where
  name := ⟨9, "dec"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨7, "n"⟩) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ (n₇ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) (result₁₀ : Int), arg0 = .int n₇ ∧ res = .int result₁₀ ∧ (isSInt32 result₁₀) ∧ (result₁₀ = (n₇ - 1))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₉_body : dec₉_fn.BodyOk .none [dec₉_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  simp [dec₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₉_correct : dec₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₉_fn]) (.cons .nil dec₉_body) (by simp)

/-- The functions of `let rec even and odd`: the name, the parameter and the
    body of each one. -/
def even₁₁_group : Group := [
  (⟨11, "even"⟩, ⟨13, "n"⟩, (.ite (.binop .eq (.var ⟨13, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨12, "odd"⟩) (.app (.var ⟨9, "dec"⟩) (.var ⟨13, "n"⟩))))),
  (⟨12, "odd"⟩, ⟨15, "n"⟩, (.ite (.binop .eq (.var ⟨15, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨11, "even"⟩) (.app (.var ⟨9, "dec"⟩) (.var ⟨15, "n"⟩)))))]

/-- `let rec even n = ...`, with its contract. -/
def even₁₁_fn : RecFun where
  name := ⟨11, "even"⟩
  recursive := true
  x := ⟨13, "n"⟩
  body := (.ite (.binop .eq (.var ⟨13, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨12, "odd"⟩) (.app (.var ⟨9, "dec"⟩) (.var ⟨13, "n"⟩))))
  ρ := [(⟨9, "dec"⟩, dec₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₃ : Int), arg0 = .int n₁₃ ∧ (isSInt32 n₁₃) ∧ (n₁₃ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₃ : Int) (result₁₄ : Int), arg0 = .int n₁₃ ∧ res = .int result₁₄ ∧ (isSInt32 result₁₄)
      | _, _, _, _ => False }
  group := even₁₁_group

/-- `let rec odd n = ...`, with its contract. -/
def odd₁₂_fn : RecFun where
  name := ⟨12, "odd"⟩
  recursive := true
  x := ⟨15, "n"⟩
  body := (.ite (.binop .eq (.var ⟨15, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨11, "even"⟩) (.app (.var ⟨9, "dec"⟩) (.var ⟨15, "n"⟩))))
  ρ := [(⟨9, "dec"⟩, dec₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₅ : Int), arg0 = .int n₁₅ ∧ (isSInt32 n₁₅) ∧ (n₁₅ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₅ : Int) (result₁₆ : Int), arg0 = .int n₁₅ ∧ res = .int result₁₆ ∧ (isSInt32 result₁₆)
      | _, _, _, _ => False }
  group := even₁₁_group

/-- The proof obligation of `even`. If the proof fails, write one by hand. -/
theorem even₁₁_body : even₁₁_fn.BodyOk .none [even₁₁_fn, odd₁₂_fn, dec₉_fn] := by
  intro va μ ⟨n₁₃, hva, hpre⟩
  subst hva
  simp [odd₁₂_fn, even₁₁_fn, even₁₁_group, dec₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `odd`. If the proof fails, write one by hand. -/
theorem odd₁₂_body : odd₁₂_fn.BodyOk .none [even₁₁_fn, odd₁₂_fn, dec₉_fn] := by
  intro va μ ⟨n₁₅, hva, hpre⟩
  subst hva
  simp [odd₁₂_fn, even₁₁_fn, even₁₁_group, dec₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `even` meets its contract: every call of `even` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem even₁₁_correct : even₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₁₁_fn, odd₁₂_fn, dec₉_fn]) (.group [even₁₁_fn, odd₁₂_fn] [dec₉_fn] (.cons .nil dec₉_body) ⟨even₁₁_body, odd₁₂_body, trivial⟩) (by simp)

/-- `odd` meets its contract: every call of `odd` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem odd₁₂_correct : odd₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₁₁_fn, odd₁₂_fn, dec₉_fn]) (.group [even₁₁_fn, odd₁₂_fn] [dec₉_fn] (.cons .nil dec₉_body) ⟨even₁₁_body, odd₁₂_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(even 4)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [even₁₁_fn, odd₁₂_fn, dec₉_fn] (.app (.var ⟨11, "even"⟩) (.int 4)) (fun _ _ => True) [(⟨11, "even"⟩, even₁₁_fn.clos), (⟨12, "odd"⟩, odd₁₂_fn.clos), (⟨9, "dec"⟩, dec₉_fn.clos)] μ := by
  simp [odd₁₂_fn, even₁₁_fn, even₁₁_group, dec₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(even 4)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨11, "even"⟩) (.int 4)) (fun _ _ => True) [(⟨11, "even"⟩, even₁₁_fn.clos), (⟨12, "odd"⟩, odd₁₂_fn.clos), (⟨9, "dec"⟩, dec₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [even₁₁_fn, odd₁₂_fn, dec₉_fn]) (.group [even₁₁_fn, odd₁₂_fn] [dec₉_fn] (.cons .nil dec₉_body) ⟨even₁₁_body, odd₁₂_body, trivial⟩) (top1_wp μ)
