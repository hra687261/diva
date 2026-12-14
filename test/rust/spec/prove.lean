import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec count n = ...`, with its contract. -/
def count₈_fn : RecFun where
  name := ⟨8, "count"⟩
  recursive := true
  x := ⟨9, "n"⟩
  body := (.ite (.binop .le (.var ⟨9, "n"⟩) (.int 0)) (.int 0) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨10, "_"⟩ .unit (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨8, "count"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨9, "n"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₉ : Int), arg0 = .int n₉ ∧ (isSInt32 n₉) ∧ ((0 ≤ n₉) ∧ (n₉ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₉ : Int) («%result₁₄» : Int), arg0 = .int n₉ ∧ res = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») ∧ («%result₁₄» = n₉)
      | _, _, _, _ => False }

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₈_body : count₈_fn.BodyOk .none [count₈_fn] := by
  intro va μ ⟨n₉, hva, hpre⟩
  subst hva
  simp [count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₈_correct : count₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [count₈_fn]) (.cons .nil count₈_body) (by simp)

/-- `let sum2 n = ...`, with its contract. -/
def sum2₁₇_fn : RecFun where
  name := ⟨17, "sum2"⟩
  recursive := false
  x := ⟨15, "n"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.var ⟨15, "n"⟩)) (.app (.var ⟨8, "count"⟩) (.var ⟨15, "n"⟩))) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₅ : Int), arg0 = .int n₁₅ ∧ (isSInt32 n₁₅) ∧ ((0 ≤ n₁₅) ∧ (n₁₅ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₅ : Int) («%result₁₈» : Int), arg0 = .int n₁₅ ∧ res = .int «%result₁₈» ∧ (isSInt32 «%result₁₈») ∧ («%result₁₈» ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sum2`. If the proof fails, write one by hand. -/
theorem sum2₁₇_body : sum2₁₇_fn.BodyOk .none [sum2₁₇_fn, count₈_fn] := by
  intro va μ ⟨n₁₅, hva, hpre⟩
  subst hva
  simp [sum2₁₇_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum2` meets its contract: every call of `sum2` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum2₁₇_correct : sum2₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum2₁₇_fn, count₈_fn]) (.cons (.cons .nil count₈_body) sum2₁₇_body) (by simp)

/-- The proof obligation of the top-level expression `(sum2 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum2₁₇_fn, count₈_fn] (.app (.var ⟨17, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨17, "sum2"⟩, sum2₁₇_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ := by
  simp [sum2₁₇_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(sum2 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨17, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨17, "sum2"⟩, sum2₁₇_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum2₁₇_fn, count₈_fn]) (.cons (.cons .nil count₈_body) sum2₁₇_body) (top1_wp μ)
