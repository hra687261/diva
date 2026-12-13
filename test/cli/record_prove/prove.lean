import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let sum a = ...`, with its contract. -/
def sum₈_fn : RecFun where
  name := ⟨8, "sum"⟩
  recursive := false
  x := ⟨6, "a"⟩
  body := (.letin ⟨7, "p"⟩ (.record (.cons (.var ⟨6, "a"⟩) (.cons (.int 2) .nil))) (.binop .add (.field (.var ⟨7, "p"⟩) 0) (.field (.var ⟨7, "p"⟩) 1)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₆ : Int), arg0 = .int a₆ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₆ : Int) (result₉ : Int), arg0 = .int a₆ ∧ res = .int result₉ ∧ (result₉ = (a₆ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₈_body : sum₈_fn.BodyOk .none [sum₈_fn] := by
  intro va μ ⟨a₆, hva, hpre⟩
  subst hva
  simp [sum₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₈_correct : sum₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₈_fn]) (.cons .nil sum₈_body) (by simp)

/-- `let bump a = ...`, with its contract. -/
def bump₁₃_fn : RecFun where
  name := ⟨13, "bump"⟩
  recursive := false
  x := ⟨10, "a"⟩
  body := (.letin ⟨11, "q"⟩ (.record (.cons (.var ⟨10, "a"⟩) (.cons (.int 1) .nil))) (.letin ⟨12, "q"⟩ (.setField (.var ⟨11, "q"⟩) 0 (.binop .add (.field (.var ⟨11, "q"⟩) 0) (.field (.var ⟨11, "q"⟩) 1))) (.field (.var ⟨12, "q"⟩) 0)))
  ρ := [(⟨8, "sum"⟩, sum₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₀ : Int), arg0 = .int a₁₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₀ : Int) (result₁₄ : Int), arg0 = .int a₁₀ ∧ res = .int result₁₄ ∧ (result₁₄ = (a₁₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₁₃_body : bump₁₃_fn.BodyOk .none [bump₁₃_fn, sum₈_fn] := by
  intro va μ ⟨a₁₀, hva, hpre⟩
  subst hva
  simp [bump₁₃_fn, sum₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₁₃_correct : bump₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump₁₃_fn, sum₈_fn]) (.cons (.cons .nil sum₈_body) bump₁₃_body) (by simp)

/-- `let wrong a = ...`, with its contract. -/
def wrong₁₇_fn : RecFun where
  name := ⟨17, "wrong"⟩
  recursive := false
  x := ⟨15, "a"⟩
  body := (.letin ⟨16, "p"⟩ (.record (.cons (.var ⟨15, "a"⟩) (.cons (.var ⟨15, "a"⟩) .nil))) (.field (.var ⟨16, "p"⟩) 2))
  ρ := [(⟨13, "bump"⟩, bump₁₃_fn.clos), (⟨8, "sum"⟩, sum₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₅ : Int), arg0 = .int a₁₅ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₅ : Int) (result₁₈ : Int), arg0 = .int a₁₅ ∧ res = .int result₁₈ ∧ (result₁₈ = a₁₅)
      | _, _, _, _ => False }

/-- The proof obligation of `wrong`. If the proof fails, write one by hand. -/
theorem wrong₁₇_body : wrong₁₇_fn.BodyOk .none [wrong₁₇_fn, bump₁₃_fn, sum₈_fn] := by
  intro va μ ⟨a₁₅, hva, hpre⟩
  subst hva
  simp [wrong₁₇_fn, bump₁₃_fn, sum₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `wrong` meets its contract: every call of `wrong` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem wrong₁₇_correct : wrong₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [wrong₁₇_fn, bump₁₃_fn, sum₈_fn]) (.cons (.cons (.cons .nil sum₈_body) bump₁₃_body) wrong₁₇_body) (by simp)

/-- The proof obligation of the top-level expression `((sum 1) + (bump 2))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [wrong₁₇_fn, bump₁₃_fn, sum₈_fn] (.binop .add (.app (.var ⟨8, "sum"⟩) (.int 1)) (.app (.var ⟨13, "bump"⟩) (.int 2))) (fun _ _ => True) [(⟨17, "wrong"⟩, wrong₁₇_fn.clos), (⟨13, "bump"⟩, bump₁₃_fn.clos), (⟨8, "sum"⟩, sum₈_fn.clos)] μ := by
  simp [wrong₁₇_fn, bump₁₃_fn, sum₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `((sum 1) + (bump 2))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.binop .add (.app (.var ⟨8, "sum"⟩) (.int 1)) (.app (.var ⟨13, "bump"⟩) (.int 2))) (fun _ _ => True) [(⟨17, "wrong"⟩, wrong₁₇_fn.clos), (⟨13, "bump"⟩, bump₁₃_fn.clos), (⟨8, "sum"⟩, sum₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [wrong₁₇_fn, bump₁₃_fn, sum₈_fn]) (.cons (.cons (.cons .nil sum₈_body) bump₁₃_body) wrong₁₇_body) (top1_wp μ)
