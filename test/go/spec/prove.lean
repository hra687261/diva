import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec count n = ...`, with its contract. -/
def count₇_fn : RecFun where
  name := ⟨7, "count"⟩
  recursive := true
  x := ⟨8, "n"⟩
  body := (.ite (.binop .le (.var ⟨8, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨7, "count"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨8, "n"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) («%result₁₁» : Int), arg0 = .int n₈ ∧ res = .int «%result₁₁» ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = n₈)
      | _, _, _, _ => False }

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₇_body : count₇_fn.BodyOk .none [count₇_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  simp [count₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₇_correct : count₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [count₇_fn]) (.cons .nil count₇_body) (by simp)

/-- `let sum2 n = ...`, with its contract. -/
def sum2₁₄_fn : RecFun where
  name := ⟨14, "sum2"⟩
  recursive := false
  x := ⟨12, "n"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨7, "count"⟩) (.var ⟨12, "n"⟩)) (.app (.var ⟨7, "count"⟩) (.var ⟨12, "n"⟩))) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨7, "count"⟩, count₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₂ : Int), arg0 = .int n₁₂ ∧ (isSInt32 n₁₂) ∧ ((0 ≤ n₁₂) ∧ (n₁₂ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₂ : Int) («%result₁₅» : Int), arg0 = .int n₁₂ ∧ res = .int «%result₁₅» ∧ (isSInt32 «%result₁₅») ∧ («%result₁₅» ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sum2`. If the proof fails, write one by hand. -/
theorem sum2₁₄_body : sum2₁₄_fn.BodyOk .none [sum2₁₄_fn, count₇_fn] := by
  intro va μ ⟨n₁₂, hva, hpre⟩
  subst hva
  simp [sum2₁₄_fn, count₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum2` meets its contract: every call of `sum2` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum2₁₄_correct : sum2₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum2₁₄_fn, count₇_fn]) (.cons (.cons .nil count₇_body) sum2₁₄_body) (by simp)

/-- The proof obligation of the top-level expression `(sum2 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum2₁₄_fn, count₇_fn] (.app (.var ⟨14, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨14, "sum2"⟩, sum2₁₄_fn.clos), (⟨7, "count"⟩, count₇_fn.clos)] μ := by
  simp [sum2₁₄_fn, count₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(sum2 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨14, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨14, "sum2"⟩, sum2₁₄_fn.clos), (⟨7, "count"⟩, count₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum2₁₄_fn, count₇_fn]) (.cons (.cons .nil count₇_body) sum2₁₄_body) (top1_wp μ)
