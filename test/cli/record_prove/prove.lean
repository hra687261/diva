import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let sum a = ...`, with its contract. -/
def sum₁₀_fn : RecFun where
  name := ⟨10, "sum"⟩
  recursive := false
  x := ⟨8, "a"⟩
  body := (.letin ⟨9, "p"⟩ (.record [(.var ⟨8, "a"⟩), (.int 2)]) (.binop .add (.field (.var ⟨9, "p"⟩) 0) (.field (.var ⟨9, "p"⟩) 1)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₈ : Int), arg0 = .int a₈ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₈ : Int) (result₁₁ : Int), arg0 = .int a₈ ∧ res = .int result₁₁ ∧ (result₁₁ = (a₈ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₁₀_body : sum₁₀_fn.BodyOk .none [sum₁₀_fn] := by
  intro va μ ⟨a₈, hva, hpre⟩
  subst hva
  simp [sum₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₁₀_correct : sum₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₁₀_fn]) (.cons .nil sum₁₀_body) (by simp)

/-- `let bump a = ...`, with its contract. -/
def bump₁₅_fn : RecFun where
  name := ⟨15, "bump"⟩
  recursive := false
  x := ⟨12, "a"⟩
  body := (.letin ⟨13, "q"⟩ (.record [(.var ⟨12, "a"⟩), (.int 1)]) (.letin ⟨14, "q"⟩ (.setField (.var ⟨13, "q"⟩) 0 (.binop .add (.field (.var ⟨13, "q"⟩) 0) (.field (.var ⟨13, "q"⟩) 1))) (.field (.var ⟨14, "q"⟩) 0)))
  ρ := [(⟨10, "sum"⟩, sum₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₂ : Int), arg0 = .int a₁₂ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₂ : Int) (result₁₆ : Int), arg0 = .int a₁₂ ∧ res = .int result₁₆ ∧ (result₁₆ = (a₁₂ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₁₅_body : bump₁₅_fn.BodyOk .none [bump₁₅_fn, sum₁₀_fn] := by
  intro va μ ⟨a₁₂, hva, hpre⟩
  subst hva
  simp [bump₁₅_fn, sum₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₁₅_correct : bump₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump₁₅_fn, sum₁₀_fn]) (.cons (.cons .nil sum₁₀_body) bump₁₅_body) (by simp)

/-- `let wrong a = ...`, with its contract. -/
def wrong₁₉_fn : RecFun where
  name := ⟨19, "wrong"⟩
  recursive := false
  x := ⟨17, "a"⟩
  body := (.letin ⟨18, "p"⟩ (.record [(.var ⟨17, "a"⟩), (.var ⟨17, "a"⟩)]) (.field (.var ⟨18, "p"⟩) 2))
  ρ := [(⟨15, "bump"⟩, bump₁₅_fn.clos), (⟨10, "sum"⟩, sum₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₇ : Int), arg0 = .int a₁₇ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₇ : Int) (result₂₀ : Int), arg0 = .int a₁₇ ∧ res = .int result₂₀ ∧ (result₂₀ = a₁₇)
      | _, _, _, _ => False }

/-- The proof obligation of `wrong`. If the proof fails, write one by hand. -/
theorem wrong₁₉_body : wrong₁₉_fn.BodyOk .none [wrong₁₉_fn, bump₁₅_fn, sum₁₀_fn] := by
  intro va μ ⟨a₁₇, hva, hpre⟩
  subst hva
  simp [wrong₁₉_fn, bump₁₅_fn, sum₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `wrong` meets its contract: every call of `wrong` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem wrong₁₉_correct : wrong₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [wrong₁₉_fn, bump₁₅_fn, sum₁₀_fn]) (.cons (.cons (.cons .nil sum₁₀_body) bump₁₅_body) wrong₁₉_body) (by simp)

/-- The proof obligation of the top-level expression `((sum 1) + (bump 2))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [wrong₁₉_fn, bump₁₅_fn, sum₁₀_fn] (.binop .add (.app (.var ⟨10, "sum"⟩) (.int 1)) (.app (.var ⟨15, "bump"⟩) (.int 2))) (fun _ _ => True) [(⟨19, "wrong"⟩, wrong₁₉_fn.clos), (⟨15, "bump"⟩, bump₁₅_fn.clos), (⟨10, "sum"⟩, sum₁₀_fn.clos)] μ := by
  simp [wrong₁₉_fn, bump₁₅_fn, sum₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `((sum 1) + (bump 2))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.binop .add (.app (.var ⟨10, "sum"⟩) (.int 1)) (.app (.var ⟨15, "bump"⟩) (.int 2))) (fun _ _ => True) [(⟨19, "wrong"⟩, wrong₁₉_fn.clos), (⟨15, "bump"⟩, bump₁₅_fn.clos), (⟨10, "sum"⟩, sum₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [wrong₁₉_fn, bump₁₅_fn, sum₁₀_fn]) (.cons (.cons (.cons .nil sum₁₀_body) bump₁₅_body) wrong₁₉_body) (top1_wp μ)
