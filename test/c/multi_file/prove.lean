import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next x = ...`, with its contract. -/
def next₁₀_fn : RecFun where
  name := ⟨10, "next"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨7, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₈ : Int) (count₇ : Int), μ[0]? = some [.int count₇] ∧ arg0 = .int x₈ ∧ (isSInt32 count₇) ∧ (isSInt32 x₈) ∧ ((0 ≤ x₈) ∧ (x₈ < 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₈ : Int) (result₁₁ : Int) (count₇ : Int), μ'[0]? = some [.int count₇] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₈ ∧ res = .int result₁₁ ∧ (isSInt32 count₇) ∧ (isSInt32 result₁₁) ∧ (result₁₁ = (x₈ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₁₀_body : next₁₀_fn.BodyOk .none [next₁₀_fn] := by
  intro va μ ⟨x₈, count₇, hg0, hva, hpre⟩
  subst hva
  simp [next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₁₀_correct : next₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₁₀_fn]) (.cons .nil next₁₀_body) (by simp)

/-- `let tick _ = ...`, with its contract. -/
def tick₁₅_fn : RecFun where
  name := ⟨15, "tick"⟩
  recursive := false
  x := ⟨12, "_"⟩
  body := (.letin ⟨14, "_"⟩ (.assign (.var ⟨7, "count"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨7, "count"⟩)) (.int 1)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) .unit)
  ρ := [(⟨10, "next"⟩, next₁₀_fn.clos), (⟨7, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₇ : Int), μ[0]? = some [.int count₇] ∧ arg0 = .unit ∧ (isSInt32 count₇) ∧ ((0 ≤ count₇) ∧ (count₇ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, _, μ' => ∃ (count₇ : Int), μ'[0]? = some [.int count₇] ∧ arg0 = .unit ∧ (isSInt32 count₇) ∧ ((1 ≤ count₇) ∧ (count₇ ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `tick`. If the proof fails, write one by hand. -/
theorem tick₁₅_body : tick₁₅_fn.BodyOk .none [tick₁₅_fn, next₁₀_fn] := by
  intro va μ ⟨count₇, hg0, hva, hpre⟩
  subst hva
  simp [tick₁₅_fn, next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `tick` meets its contract: every call of `tick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tick₁₅_correct : tick₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [tick₁₅_fn, next₁₀_fn]) (.cons (.cons .nil next₁₀_body) tick₁₅_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (tick ()) in (next !count))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [tick₁₅_fn, next₁₀_fn] (.letin ⟨17, "_"⟩ (.app (.var ⟨15, "tick"⟩) .unit) (.app (.var ⟨10, "next"⟩) (.deref (.var ⟨7, "count"⟩)))) (fun _ _ => True) [(⟨15, "tick"⟩, tick₁₅_fn.clos), (⟨10, "next"⟩, next₁₀_fn.clos), (⟨7, "count"⟩, (.ref 0))] [[(.int 10)]] := by
  simp [tick₁₅_fn, next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (tick ()) in (next !count))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨17, "_"⟩ (.app (.var ⟨15, "tick"⟩) .unit) (.app (.var ⟨10, "next"⟩) (.deref (.var ⟨7, "count"⟩)))) (fun _ _ => True) [(⟨15, "tick"⟩, tick₁₅_fn.clos), (⟨10, "next"⟩, next₁₀_fn.clos), (⟨7, "count"⟩, (.ref 0))] [[(.int 10)]] :=
  Holds.of_wp (S := .none) (Γ := [tick₁₅_fn, next₁₀_fn]) (.cons (.cons .nil next₁₀_body) tick₁₅_body) top1_wp
