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
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ (isSInt32 x₇) ∧ ((x₇ - 1) ≤ 1000)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (result₁₀ : Int), arg0 = .int x₇ ∧ res = .int result₁₀ ∧ (isSInt32 result₁₀)
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₉_body : next₉_fn.BodyOk .none [next₉_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₉_correct : next₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₉_fn]) (.cons .nil next₉_body) (by simp)

/-- `let ratio d = ...`, with its contract. -/
def ratio₁₃_fn : RecFun where
  name := ⟨13, "ratio"⟩
  recursive := false
  x := ⟨11, "d"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 100) (.var ⟨11, "d"⟩)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨9, "next"⟩, next₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (d₁₁ : Int), arg0 = .int d₁₁ ∧ (isSInt32 d₁₁) ∧ (((0 - 8) ≤ d₁₁) ∧ (d₁₁ ≤ (0 - 2)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (d₁₁ : Int) (result₁₄ : Int), arg0 = .int d₁₁ ∧ res = .int result₁₄ ∧ (isSInt32 result₁₄)
      | _, _, _, _ => False }

/-- The proof obligation of `ratio`. If the proof fails, write one by hand. -/
theorem ratio₁₃_body : ratio₁₃_fn.BodyOk .none [ratio₁₃_fn, next₉_fn] := by
  intro va μ ⟨d₁₁, hva, hpre⟩
  subst hva
  simp [ratio₁₃_fn, next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `ratio` meets its contract: every call of `ratio` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ratio₁₃_correct : ratio₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ratio₁₃_fn, next₉_fn]) (.cons (.cons .nil next₉_body) ratio₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (next 3) in (let _ = (ratio (let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in 0))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ratio₁₃_fn, next₉_fn] (.letin ⟨15, "_"⟩ (.app (.var ⟨9, "next"⟩) (.int 3)) (.letin ⟨17, "_"⟩ (.app (.var ⟨13, "ratio"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.int 0))) (fun _ _ => True) [(⟨13, "ratio"⟩, ratio₁₃_fn.clos), (⟨9, "next"⟩, next₉_fn.clos)] μ := by
  simp [ratio₁₃_fn, next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (next 3) in (let _ = (ratio (let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in 0))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨15, "_"⟩ (.app (.var ⟨9, "next"⟩) (.int 3)) (.letin ⟨17, "_"⟩ (.app (.var ⟨13, "ratio"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.int 0))) (fun _ _ => True) [(⟨13, "ratio"⟩, ratio₁₃_fn.clos), (⟨9, "next"⟩, next₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ratio₁₃_fn, next₉_fn]) (.cons (.cons .nil next₉_body) ratio₁₃_body) (top1_wp μ)
