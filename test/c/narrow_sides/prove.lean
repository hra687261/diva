import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next x = ...`, with its contract. -/
def next₈_fn : RecFun where
  name := ⟨8, "next"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "x"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ (isSInt32 x₆) ∧ ((x₆ - 1) ≤ 1000)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (result₉ : Int), arg0 = .int x₆ ∧ res = .int result₉ ∧ (isSInt32 result₉)
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₈_body : next₈_fn.BodyOk .none [next₈_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [next₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₈_correct : next₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₈_fn]) (.cons .nil next₈_body) (by simp)

/-- `let ratio d = ...`, with its contract. -/
def ratio₁₂_fn : RecFun where
  name := ⟨12, "ratio"⟩
  recursive := false
  x := ⟨10, "d"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .div (.int 100) (.var ⟨10, "d"⟩)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨8, "next"⟩, next₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (d₁₀ : Int), arg0 = .int d₁₀ ∧ (isSInt32 d₁₀) ∧ (((0 - 8) ≤ d₁₀) ∧ (d₁₀ ≤ (0 - 2)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (d₁₀ : Int) (result₁₃ : Int), arg0 = .int d₁₀ ∧ res = .int result₁₃ ∧ (isSInt32 result₁₃)
      | _, _, _, _ => False }

/-- The proof obligation of `ratio`. If the proof fails, write one by hand. -/
theorem ratio₁₂_body : ratio₁₂_fn.BodyOk .none [ratio₁₂_fn, next₈_fn] := by
  intro va μ ⟨d₁₀, hva, hpre⟩
  subst hva
  simp [ratio₁₂_fn, next₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `ratio` meets its contract: every call of `ratio` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ratio₁₂_correct : ratio₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ratio₁₂_fn, next₈_fn]) (.cons (.cons .nil next₈_body) ratio₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (next 3) in (let _ = (ratio (let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in 0))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ratio₁₂_fn, next₈_fn] (.letin ⟨14, "_"⟩ (.app (.var ⟨8, "next"⟩) (.int 3)) (.letin ⟨16, "_"⟩ (.app (.var ⟨12, "ratio"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.int 0))) (fun _ _ => True) [(⟨12, "ratio"⟩, ratio₁₂_fn.clos), (⟨8, "next"⟩, next₈_fn.clos)] μ := by
  simp [ratio₁₂_fn, next₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (next 3) in (let _ = (ratio (let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in 0))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨14, "_"⟩ (.app (.var ⟨8, "next"⟩) (.int 3)) (.letin ⟨16, "_"⟩ (.app (.var ⟨12, "ratio"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.int 0))) (fun _ _ => True) [(⟨12, "ratio"⟩, ratio₁₂_fn.clos), (⟨8, "next"⟩, next₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ratio₁₂_fn, next₈_fn]) (.cons (.cons .nil next₈_body) ratio₁₂_body) (top1_wp μ)
