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
  body := (.ite (.binop .le (.var ⟨9, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨8, "count"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨9, "n"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₉ : Int), arg0 = .int n₉ ∧ (isSInt32 n₉) ∧ ((0 ≤ n₉) ∧ (n₉ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₉ : Int) («%result₁₂» : Int), arg0 = .int n₉ ∧ res = .int «%result₁₂» ∧ (isSInt32 «%result₁₂») ∧ («%result₁₂» = n₉)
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
def sum2₁₅_fn : RecFun where
  name := ⟨15, "sum2"⟩
  recursive := false
  x := ⟨13, "n"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.var ⟨13, "n"⟩)) (.app (.var ⟨8, "count"⟩) (.var ⟨13, "n"⟩))) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₃ : Int), arg0 = .int n₁₃ ∧ (isSInt32 n₁₃) ∧ ((0 ≤ n₁₃) ∧ (n₁₃ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₃ : Int) («%result₁₆» : Int), arg0 = .int n₁₃ ∧ res = .int «%result₁₆» ∧ (isSInt32 «%result₁₆») ∧ («%result₁₆» ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sum2`. If the proof fails, write one by hand. -/
theorem sum2₁₅_body : sum2₁₅_fn.BodyOk .none [sum2₁₅_fn, count₈_fn] := by
  intro va μ ⟨n₁₃, hva, hpre⟩
  subst hva
  simp [sum2₁₅_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum2` meets its contract: every call of `sum2` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum2₁₅_correct : sum2₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum2₁₅_fn, count₈_fn]) (.cons (.cons .nil count₈_body) sum2₁₅_body) (by simp)

/-- The proof obligation of the top-level expression `(sum2 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum2₁₅_fn, count₈_fn] (.app (.var ⟨15, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨15, "sum2"⟩, sum2₁₅_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ := by
  simp [sum2₁₅_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(sum2 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨15, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨15, "sum2"⟩, sum2₁₅_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum2₁₅_fn, count₈_fn]) (.cons (.cons .nil count₈_body) sum2₁₅_body) (top1_wp μ)
