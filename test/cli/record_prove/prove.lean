import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let sum a = ...`, with its contract. -/
def sum₂_fn : RecFun where
  name := ⟨2, "sum"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.letin ⟨1, "p"⟩ (.record [(.var ⟨0, "a"⟩), (.int 2)]) (.binop .add (.field (.var ⟨1, "p"⟩) 0) (.field (.var ⟨1, "p"⟩) 1)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₀ : Int) (result₃ : Int), arg0 = .int a₀ ∧ res = .int result₃ ∧ (result₃ = (a₀ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₂_body : sum₂_fn.BodyOk .none [sum₂_fn] := by
  intro va μ ⟨a₀, hva, hpre⟩
  subst hva
  simp [sum₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₂_correct : sum₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₂_fn]) (.cons .nil sum₂_body) (by simp)

/-- `let bump a = ...`, with its contract. -/
def bump₇_fn : RecFun where
  name := ⟨7, "bump"⟩
  recursive := false
  x := ⟨4, "a"⟩
  body := (.letin ⟨5, "q"⟩ (.record [(.var ⟨4, "a"⟩), (.int 1)]) (.letin ⟨6, "q"⟩ (.setField (.var ⟨5, "q"⟩) 0 (.binop .add (.field (.var ⟨5, "q"⟩) 0) (.field (.var ⟨5, "q"⟩) 1))) (.field (.var ⟨6, "q"⟩) 0)))
  ρ := [(⟨2, "sum"⟩, sum₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₄ : Int), arg0 = .int a₄ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₄ : Int) (result₈ : Int), arg0 = .int a₄ ∧ res = .int result₈ ∧ (result₈ = (a₄ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₇_body : bump₇_fn.BodyOk .none [bump₇_fn, sum₂_fn] := by
  intro va μ ⟨a₄, hva, hpre⟩
  subst hva
  simp [bump₇_fn, sum₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₇_correct : bump₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump₇_fn, sum₂_fn]) (.cons (.cons .nil sum₂_body) bump₇_body) (by simp)

/-- `let wrong a = ...`, with its contract. -/
def wrong₁₁_fn : RecFun where
  name := ⟨11, "wrong"⟩
  recursive := false
  x := ⟨9, "a"⟩
  body := (.letin ⟨10, "p"⟩ (.record [(.var ⟨9, "a"⟩), (.var ⟨9, "a"⟩)]) (.field (.var ⟨10, "p"⟩) 2))
  ρ := [(⟨7, "bump"⟩, bump₇_fn.clos), (⟨2, "sum"⟩, sum₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₉ : Int), arg0 = .int a₉ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₉ : Int) (result₁₂ : Int), arg0 = .int a₉ ∧ res = .int result₁₂ ∧ (result₁₂ = a₉)
      | _, _, _, _ => False }

/-- The proof obligation of `wrong`. If the proof fails, write one by hand. -/
theorem wrong₁₁_body : wrong₁₁_fn.BodyOk .none [wrong₁₁_fn, bump₇_fn, sum₂_fn] := by
  intro va μ ⟨a₉, hva, hpre⟩
  subst hva
  simp [wrong₁₁_fn, bump₇_fn, sum₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `wrong` meets its contract: every call of `wrong` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem wrong₁₁_correct : wrong₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [wrong₁₁_fn, bump₇_fn, sum₂_fn]) (.cons (.cons (.cons .nil sum₂_body) bump₇_body) wrong₁₁_body) (by simp)

/-- The proof obligation of the top-level expression `((sum 1) + (bump 2))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [wrong₁₁_fn, bump₇_fn, sum₂_fn] (.binop .add (.app (.var ⟨2, "sum"⟩) (.int 1)) (.app (.var ⟨7, "bump"⟩) (.int 2))) (fun _ _ => True) [(⟨11, "wrong"⟩, wrong₁₁_fn.clos), (⟨7, "bump"⟩, bump₇_fn.clos), (⟨2, "sum"⟩, sum₂_fn.clos)] μ := by
  simp [wrong₁₁_fn, bump₇_fn, sum₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `((sum 1) + (bump 2))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.binop .add (.app (.var ⟨2, "sum"⟩) (.int 1)) (.app (.var ⟨7, "bump"⟩) (.int 2))) (fun _ _ => True) [(⟨11, "wrong"⟩, wrong₁₁_fn.clos), (⟨7, "bump"⟩, bump₇_fn.clos), (⟨2, "sum"⟩, sum₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [wrong₁₁_fn, bump₇_fn, sum₂_fn]) (.cons (.cons (.cons .nil sum₂_body) bump₇_body) wrong₁₁_body) (top1_wp μ)
