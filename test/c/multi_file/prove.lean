import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next x = ...`, with its contract. -/
def next₃_fn : RecFun where
  name := ⟨3, "next"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "x"⟩) (.int 1)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁ : Int) (count₀ : Int), μ[0]? = some [.int count₀] ∧ arg0 = .int x₁ ∧ (isSInt32 count₀) ∧ (isSInt32 x₁) ∧ ((0 ≤ x₁) ∧ (x₁ < 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁ : Int) (result₄ : Int) (count₀ : Int), μ'[0]? = some [.int count₀] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁ ∧ res = .int result₄ ∧ (isSInt32 count₀) ∧ (isSInt32 result₄) ∧ (result₄ = (x₁ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₃_body : next₃_fn.BodyOk .none [next₃_fn] := by
  intro va μ ⟨x₁, count₀, hg0, hva, hpre⟩
  subst hva
  simp [next₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₃_correct : next₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₃_fn]) (.cons .nil next₃_body) (by simp)

/-- `let tick _ = ...`, with its contract. -/
def tick₈_fn : RecFun where
  name := ⟨8, "tick"⟩
  recursive := false
  x := ⟨5, "_"⟩
  body := (.letin ⟨7, "_"⟩ (.assign (.var ⟨0, "count"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "count"⟩)) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit)
  ρ := [(⟨3, "next"⟩, next₃_fn.clos), (⟨0, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int), μ[0]? = some [.int count₀] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ ((0 ≤ count₀) ∧ (count₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, _, μ' => ∃ (count₀ : Int), μ'[0]? = some [.int count₀] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ ((1 ≤ count₀) ∧ (count₀ ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `tick`. If the proof fails, write one by hand. -/
theorem tick₈_body : tick₈_fn.BodyOk .none [tick₈_fn, next₃_fn] := by
  intro va μ ⟨count₀, hg0, hva, hpre⟩
  subst hva
  simp [tick₈_fn, next₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `tick` meets its contract: every call of `tick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tick₈_correct : tick₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [tick₈_fn, next₃_fn]) (.cons (.cons .nil next₃_body) tick₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (tick ()) in (next !count))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [tick₈_fn, next₃_fn] (.letin ⟨10, "_"⟩ (.app (.var ⟨8, "tick"⟩) .unit) (.app (.var ⟨3, "next"⟩) (.deref (.var ⟨0, "count"⟩)))) (fun _ _ => True) [(⟨8, "tick"⟩, tick₈_fn.clos), (⟨3, "next"⟩, next₃_fn.clos), (⟨0, "count"⟩, (.ref 0))] [[(.int 10)]] := by
  simp [tick₈_fn, next₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (tick ()) in (next !count))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨10, "_"⟩ (.app (.var ⟨8, "tick"⟩) .unit) (.app (.var ⟨3, "next"⟩) (.deref (.var ⟨0, "count"⟩)))) (fun _ _ => True) [(⟨8, "tick"⟩, tick₈_fn.clos), (⟨3, "next"⟩, next₃_fn.clos), (⟨0, "count"⟩, (.ref 0))] [[(.int 10)]] :=
  Holds.of_wp (S := .none) (Γ := [tick₈_fn, next₃_fn]) (.cons (.cons .nil next₃_body) tick₈_body) top1_wp
