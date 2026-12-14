import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next x = ...`, with its contract. -/
def next₂_fn : RecFun where
  name := ⟨2, "next"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀) ∧ ((x₀ - 1) ≤ 1000)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₃ : Int), arg0 = .int x₀ ∧ res = .int result₃ ∧ (isSInt32 result₃)
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₂_body : next₂_fn.BodyOk .none [next₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  simp [next₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₂_correct : next₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₂_fn]) (.cons .nil next₂_body) (by simp)

/-- `let ratio d = ...`, with its contract. -/
def ratio₆_fn : RecFun where
  name := ⟨6, "ratio"⟩
  recursive := false
  x := ⟨4, "d"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.int 100) (.var ⟨4, "d"⟩)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨2, "next"⟩, next₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (d₄ : Int), arg0 = .int d₄ ∧ (isSInt32 d₄) ∧ (((0 - 8) ≤ d₄) ∧ (d₄ ≤ (0 - 2)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (d₄ : Int) (result₇ : Int), arg0 = .int d₄ ∧ res = .int result₇ ∧ (isSInt32 result₇)
      | _, _, _, _ => False }

/-- The proof obligation of `ratio`. If the proof fails, write one by hand. -/
theorem ratio₆_body : ratio₆_fn.BodyOk .none [ratio₆_fn, next₂_fn] := by
  intro va μ ⟨d₄, hva, hpre⟩
  subst hva
  simp [ratio₆_fn, next₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `ratio` meets its contract: every call of `ratio` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ratio₆_correct : ratio₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ratio₆_fn, next₂_fn]) (.cons (.cons .nil next₂_body) ratio₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (next 3) in (let _ = (ratio (let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in 0))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ratio₆_fn, next₂_fn] (.letin ⟨8, "_"⟩ (.app (.var ⟨2, "next"⟩) (.int 3)) (.letin ⟨10, "_"⟩ (.app (.var ⟨6, "ratio"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.int 0))) (fun _ _ => True) [(⟨6, "ratio"⟩, ratio₆_fn.clos), (⟨2, "next"⟩, next₂_fn.clos)] μ := by
  simp [ratio₆_fn, next₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (next 3) in (let _ = (ratio (let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in 0))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨8, "_"⟩ (.app (.var ⟨2, "next"⟩) (.int 3)) (.letin ⟨10, "_"⟩ (.app (.var ⟨6, "ratio"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.int 0))) (fun _ _ => True) [(⟨6, "ratio"⟩, ratio₆_fn.clos), (⟨2, "next"⟩, next₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ratio₆_fn, next₂_fn]) (.cons (.cons .nil next₂_body) ratio₆_body) (top1_wp μ)
