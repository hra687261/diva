import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next x = ...`, with its contract. -/
def next₉_fn : RecFun where
  name := ⟨9, "next"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "x"⟩) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨6, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₇ : Int) (count₆ : Int), μ[0]? = some [.int count₆] ∧ arg0 = .int x₇ ∧ (isSInt32 count₆) ∧ (isSInt32 x₇) ∧ ((0 ≤ x₇) ∧ (x₇ < 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₇ : Int) (result₁₀ : Int) (count₆ : Int), μ'[0]? = some [.int count₆] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₇ ∧ res = .int result₁₀ ∧ (isSInt32 count₆) ∧ (isSInt32 result₁₀) ∧ (result₁₀ = (x₇ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₉_body : next₉_fn.BodyOk .none [next₉_fn] := by
  intro va μ ⟨x₇, count₆, hg0, hva, hpre⟩
  subst hva
  simp [next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₉_correct : next₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₉_fn]) (.cons .nil next₉_body) (by simp)

/-- `let tick _ = ...`, with its contract. -/
def tick₁₄_fn : RecFun where
  name := ⟨14, "tick"⟩
  recursive := false
  x := ⟨11, "_"⟩
  body := (.letin ⟨13, "_"⟩ (.assign (.var ⟨6, "count"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨6, "count"⟩)) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) .unit)
  ρ := [(⟨9, "next"⟩, next₉_fn.clos), (⟨6, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₆ : Int), μ[0]? = some [.int count₆] ∧ arg0 = .unit ∧ (isSInt32 count₆) ∧ ((0 ≤ count₆) ∧ (count₆ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, _, μ' => ∃ (count₆ : Int), μ'[0]? = some [.int count₆] ∧ arg0 = .unit ∧ (isSInt32 count₆) ∧ ((1 ≤ count₆) ∧ (count₆ ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `tick`. If the proof fails, write one by hand. -/
theorem tick₁₄_body : tick₁₄_fn.BodyOk .none [tick₁₄_fn, next₉_fn] := by
  intro va μ ⟨count₆, hg0, hva, hpre⟩
  subst hva
  simp [tick₁₄_fn, next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `tick` meets its contract: every call of `tick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tick₁₄_correct : tick₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [tick₁₄_fn, next₉_fn]) (.cons (.cons .nil next₉_body) tick₁₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (tick ()) in (next !count))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [tick₁₄_fn, next₉_fn] (.letin ⟨16, "_"⟩ (.app (.var ⟨14, "tick"⟩) .unit) (.app (.var ⟨9, "next"⟩) (.deref (.var ⟨6, "count"⟩)))) (fun _ _ => True) [(⟨14, "tick"⟩, tick₁₄_fn.clos), (⟨9, "next"⟩, next₉_fn.clos), (⟨6, "count"⟩, (.ref 0))] [[(.int 10)]] := by
  simp [tick₁₄_fn, next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (tick ()) in (next !count))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨16, "_"⟩ (.app (.var ⟨14, "tick"⟩) .unit) (.app (.var ⟨9, "next"⟩) (.deref (.var ⟨6, "count"⟩)))) (fun _ _ => True) [(⟨14, "tick"⟩, tick₁₄_fn.clos), (⟨9, "next"⟩, next₉_fn.clos), (⟨6, "count"⟩, (.ref 0))] [[(.int 10)]] :=
  Holds.of_wp (S := .none) (Γ := [tick₁₄_fn, next₉_fn]) (.cons (.cons .nil next₉_body) tick₁₄_body) top1_wp
