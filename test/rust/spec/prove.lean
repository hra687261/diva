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
  body := (.ite (.binop .le (.var ⟨8, "n"⟩) (.int 0)) (.int 0) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨9, "_"⟩ .unit (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨7, "count"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨8, "n"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) («%result₁₃» : Int), arg0 = .int n₈ ∧ res = .int «%result₁₃» ∧ (isSInt32 «%result₁₃») ∧ («%result₁₃» = n₈)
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
def sum2₁₆_fn : RecFun where
  name := ⟨16, "sum2"⟩
  recursive := false
  x := ⟨14, "n"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨7, "count"⟩) (.var ⟨14, "n"⟩)) (.app (.var ⟨7, "count"⟩) (.var ⟨14, "n"⟩))) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨7, "count"⟩, count₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₄ : Int), arg0 = .int n₁₄ ∧ (isSInt32 n₁₄) ∧ ((0 ≤ n₁₄) ∧ (n₁₄ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₄ : Int) («%result₁₇» : Int), arg0 = .int n₁₄ ∧ res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ («%result₁₇» ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sum2`. If the proof fails, write one by hand. -/
theorem sum2₁₆_body : sum2₁₆_fn.BodyOk .none [sum2₁₆_fn, count₇_fn] := by
  intro va μ ⟨n₁₄, hva, hpre⟩
  subst hva
  simp [sum2₁₆_fn, count₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum2` meets its contract: every call of `sum2` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum2₁₆_correct : sum2₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum2₁₆_fn, count₇_fn]) (.cons (.cons .nil count₇_body) sum2₁₆_body) (by simp)

/-- The proof obligation of the top-level expression `(sum2 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum2₁₆_fn, count₇_fn] (.app (.var ⟨16, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨16, "sum2"⟩, sum2₁₆_fn.clos), (⟨7, "count"⟩, count₇_fn.clos)] μ := by
  simp [sum2₁₆_fn, count₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(sum2 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨16, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨16, "sum2"⟩, sum2₁₆_fn.clos), (⟨7, "count"⟩, count₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum2₁₆_fn, count₇_fn]) (.cons (.cons .nil count₇_body) sum2₁₆_body) (top1_wp μ)
