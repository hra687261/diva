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
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (isSInt32 x₈) ∧ ((x₈ - 1) ≤ 1000)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (result₁₁ : Int), arg0 = .int x₈ ∧ res = .int result₁₁ ∧ (isSInt32 result₁₁)
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₁₀_body : next₁₀_fn.BodyOk .none [next₁₀_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₁₀_correct : next₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₁₀_fn]) (.cons .nil next₁₀_body) (by simp)

/-- `let ratio d = ...`, with its contract. -/
def ratio₁₄_fn : RecFun where
  name := ⟨14, "ratio"⟩
  recursive := false
  x := ⟨12, "d"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 100) (.var ⟨12, "d"⟩)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨10, "next"⟩, next₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (d₁₂ : Int), arg0 = .int d₁₂ ∧ (isSInt32 d₁₂) ∧ (((0 - 8) ≤ d₁₂) ∧ (d₁₂ ≤ (0 - 2)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (d₁₂ : Int) (result₁₅ : Int), arg0 = .int d₁₂ ∧ res = .int result₁₅ ∧ (isSInt32 result₁₅)
      | _, _, _, _ => False }

/-- The proof obligation of `ratio`. If the proof fails, write one by hand. -/
theorem ratio₁₄_body : ratio₁₄_fn.BodyOk .none [ratio₁₄_fn, next₁₀_fn] := by
  intro va μ ⟨d₁₂, hva, hpre⟩
  subst hva
  simp [ratio₁₄_fn, next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `ratio` meets its contract: every call of `ratio` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ratio₁₄_correct : ratio₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ratio₁₄_fn, next₁₀_fn]) (.cons (.cons .nil next₁₀_body) ratio₁₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (next 3) in (let _ = (ratio (let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in 0))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ratio₁₄_fn, next₁₀_fn] (.letin ⟨16, "_"⟩ (.app (.var ⟨10, "next"⟩) (.int 3)) (.letin ⟨18, "_"⟩ (.app (.var ⟨14, "ratio"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.int 0))) (fun _ _ => True) [(⟨14, "ratio"⟩, ratio₁₄_fn.clos), (⟨10, "next"⟩, next₁₀_fn.clos)] μ := by
  simp [ratio₁₄_fn, next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (next 3) in (let _ = (ratio (let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in 0))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨16, "_"⟩ (.app (.var ⟨10, "next"⟩) (.int 3)) (.letin ⟨18, "_"⟩ (.app (.var ⟨14, "ratio"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.int 0))) (fun _ _ => True) [(⟨14, "ratio"⟩, ratio₁₄_fn.clos), (⟨10, "next"⟩, next₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ratio₁₄_fn, next₁₀_fn]) (.cons (.cons .nil next₁₀_body) ratio₁₄_body) (top1_wp μ)
