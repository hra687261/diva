import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec count n = ...`, with its contract. -/
def count₀_fn : RecFun where
  name := ⟨0, "count"⟩
  recursive := true
  x := ⟨1, "n"⟩
  body := (.ite (.binop .le (.var ⟨1, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨2, "_"⟩ .unit (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨0, "count"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨1, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁ : Int), arg0 = .int n₁ ∧ (isSInt32 n₁) ∧ ((0 ≤ n₁) ∧ (n₁ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁ : Int) («%result₆» : Int), arg0 = .int n₁ ∧ res = .int «%result₆» ∧ (isSInt32 «%result₆») ∧ («%result₆» = n₁)
      | _, _, _, _ => False }

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₀_body : count₀_fn.BodyOk .none [count₀_fn] := by
  intro va μ ⟨n₁, hva, hpre⟩
  subst hva
  simp [count₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₀_correct : count₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [count₀_fn]) (.cons .nil count₀_body) (by simp)

/-- `let sum2 n = ...`, with its contract. -/
def sum2₉_fn : RecFun where
  name := ⟨9, "sum2"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨0, "count"⟩) (.var ⟨7, "n"⟩)) (.app (.var ⟨0, "count"⟩) (.var ⟨7, "n"⟩))) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "count"⟩, count₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) («%result₁₀» : Int), arg0 = .int n₇ ∧ res = .int «%result₁₀» ∧ (isSInt32 «%result₁₀») ∧ («%result₁₀» ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sum2`. If the proof fails, write one by hand. -/
theorem sum2₉_body : sum2₉_fn.BodyOk .none [sum2₉_fn, count₀_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  simp [sum2₉_fn, count₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum2` meets its contract: every call of `sum2` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum2₉_correct : sum2₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum2₉_fn, count₀_fn]) (.cons (.cons .nil count₀_body) sum2₉_body) (by simp)

/-- The proof obligation of the top-level expression `(sum2 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum2₉_fn, count₀_fn] (.app (.var ⟨9, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨9, "sum2"⟩, sum2₉_fn.clos), (⟨0, "count"⟩, count₀_fn.clos)] μ := by
  simp [sum2₉_fn, count₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(sum2 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨9, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨9, "sum2"⟩, sum2₉_fn.clos), (⟨0, "count"⟩, count₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum2₉_fn, count₀_fn]) (.cons (.cons .nil count₀_body) sum2₉_body) (top1_wp μ)
