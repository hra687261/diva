import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next x = ...`, with its contract. -/
def next₁₁_fn : RecFun where
  name := ⟨11, "next"⟩
  recursive := false
  x := ⟨9, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨9, "x"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨8, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₉ : Int) (count₈ : Int), μ[0]? = some [.int count₈] ∧ arg0 = .int x₉ ∧ (isSInt32 count₈) ∧ (isSInt32 x₉) ∧ ((0 ≤ x₉) ∧ (x₉ < 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₉ : Int) (result₁₂ : Int) (count₈ : Int), μ'[0]? = some [.int count₈] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₉ ∧ res = .int result₁₂ ∧ (isSInt32 count₈) ∧ (isSInt32 result₁₂) ∧ (result₁₂ = (x₉ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₁₁_body : next₁₁_fn.BodyOk .none [next₁₁_fn] := by
  intro va μ ⟨x₉, count₈, hg0, hva, hpre⟩
  subst hva
  simp [next₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₁₁_correct : next₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₁₁_fn]) (.cons .nil next₁₁_body) (by simp)

/-- `let tick _ = ...`, with its contract. -/
def tick₁₆_fn : RecFun where
  name := ⟨16, "tick"⟩
  recursive := false
  x := ⟨13, "_"⟩
  body := (.letin ⟨15, "_"⟩ (.assign (.var ⟨8, "count"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨8, "count"⟩)) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) .unit)
  ρ := [(⟨11, "next"⟩, next₁₁_fn.clos), (⟨8, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₈ : Int), μ[0]? = some [.int count₈] ∧ arg0 = .unit ∧ (isSInt32 count₈) ∧ ((0 ≤ count₈) ∧ (count₈ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, _, μ' => ∃ (count₈ : Int), μ'[0]? = some [.int count₈] ∧ arg0 = .unit ∧ (isSInt32 count₈) ∧ ((1 ≤ count₈) ∧ (count₈ ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `tick`. If the proof fails, write one by hand. -/
theorem tick₁₆_body : tick₁₆_fn.BodyOk .none [tick₁₆_fn, next₁₁_fn] := by
  intro va μ ⟨count₈, hg0, hva, hpre⟩
  subst hva
  simp [tick₁₆_fn, next₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `tick` meets its contract: every call of `tick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tick₁₆_correct : tick₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [tick₁₆_fn, next₁₁_fn]) (.cons (.cons .nil next₁₁_body) tick₁₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (tick ()) in (next !count))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [tick₁₆_fn, next₁₁_fn] (.letin ⟨18, "_"⟩ (.app (.var ⟨16, "tick"⟩) .unit) (.app (.var ⟨11, "next"⟩) (.deref (.var ⟨8, "count"⟩)))) (fun _ _ => True) [(⟨16, "tick"⟩, tick₁₆_fn.clos), (⟨11, "next"⟩, next₁₁_fn.clos), (⟨8, "count"⟩, (.ref 0))] [[(.int 10)]] := by
  simp [tick₁₆_fn, next₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (tick ()) in (next !count))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨18, "_"⟩ (.app (.var ⟨16, "tick"⟩) .unit) (.app (.var ⟨11, "next"⟩) (.deref (.var ⟨8, "count"⟩)))) (fun _ _ => True) [(⟨16, "tick"⟩, tick₁₆_fn.clos), (⟨11, "next"⟩, next₁₁_fn.clos), (⟨8, "count"⟩, (.ref 0))] [[(.int 10)]] :=
  Holds.of_wp (S := .none) (Γ := [tick₁₆_fn, next₁₁_fn]) (.cons (.cons .nil next₁₁_body) tick₁₆_body) top1_wp
