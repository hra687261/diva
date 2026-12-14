import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let sum a = ...`, with its contract. -/
def sum₉_fn : RecFun where
  name := ⟨9, "sum"⟩
  recursive := false
  x := ⟨7, "a"⟩
  body := (.letin ⟨8, "p"⟩ (.record [(.var ⟨7, "a"⟩), (.int 2)]) (.binop .add (.field (.var ⟨8, "p"⟩) 0) (.field (.var ⟨8, "p"⟩) 1)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₇ : Int), arg0 = .int a₇ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₇ : Int) (result₁₀ : Int), arg0 = .int a₇ ∧ res = .int result₁₀ ∧ (result₁₀ = (a₇ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₉_body : sum₉_fn.BodyOk .none [sum₉_fn] := by
  intro va μ ⟨a₇, hva, hpre⟩
  subst hva
  simp [sum₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₉_correct : sum₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₉_fn]) (.cons .nil sum₉_body) (by simp)

/-- `let bump a = ...`, with its contract. -/
def bump₁₄_fn : RecFun where
  name := ⟨14, "bump"⟩
  recursive := false
  x := ⟨11, "a"⟩
  body := (.letin ⟨12, "q"⟩ (.record [(.var ⟨11, "a"⟩), (.int 1)]) (.letin ⟨13, "q"⟩ (.setField (.var ⟨12, "q"⟩) 0 (.binop .add (.field (.var ⟨12, "q"⟩) 0) (.field (.var ⟨12, "q"⟩) 1))) (.field (.var ⟨13, "q"⟩) 0)))
  ρ := [(⟨9, "sum"⟩, sum₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₁ : Int), arg0 = .int a₁₁ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₁ : Int) (result₁₅ : Int), arg0 = .int a₁₁ ∧ res = .int result₁₅ ∧ (result₁₅ = (a₁₁ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₁₄_body : bump₁₄_fn.BodyOk .none [bump₁₄_fn, sum₉_fn] := by
  intro va μ ⟨a₁₁, hva, hpre⟩
  subst hva
  simp [bump₁₄_fn, sum₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₁₄_correct : bump₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump₁₄_fn, sum₉_fn]) (.cons (.cons .nil sum₉_body) bump₁₄_body) (by simp)

/-- `let wrong a = ...`, with its contract. -/
def wrong₁₈_fn : RecFun where
  name := ⟨18, "wrong"⟩
  recursive := false
  x := ⟨16, "a"⟩
  body := (.letin ⟨17, "p"⟩ (.record [(.var ⟨16, "a"⟩), (.var ⟨16, "a"⟩)]) (.field (.var ⟨17, "p"⟩) 2))
  ρ := [(⟨14, "bump"⟩, bump₁₄_fn.clos), (⟨9, "sum"⟩, sum₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₆ : Int), arg0 = .int a₁₆ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₆ : Int) (result₁₉ : Int), arg0 = .int a₁₆ ∧ res = .int result₁₉ ∧ (result₁₉ = a₁₆)
      | _, _, _, _ => False }

/-- The proof obligation of `wrong`. If the proof fails, write one by hand. -/
theorem wrong₁₈_body : wrong₁₈_fn.BodyOk .none [wrong₁₈_fn, bump₁₄_fn, sum₉_fn] := by
  intro va μ ⟨a₁₆, hva, hpre⟩
  subst hva
  simp [wrong₁₈_fn, bump₁₄_fn, sum₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `wrong` meets its contract: every call of `wrong` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem wrong₁₈_correct : wrong₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [wrong₁₈_fn, bump₁₄_fn, sum₉_fn]) (.cons (.cons (.cons .nil sum₉_body) bump₁₄_body) wrong₁₈_body) (by simp)

/-- The proof obligation of the top-level expression `((sum 1) + (bump 2))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [wrong₁₈_fn, bump₁₄_fn, sum₉_fn] (.binop .add (.app (.var ⟨9, "sum"⟩) (.int 1)) (.app (.var ⟨14, "bump"⟩) (.int 2))) (fun _ _ => True) [(⟨18, "wrong"⟩, wrong₁₈_fn.clos), (⟨14, "bump"⟩, bump₁₄_fn.clos), (⟨9, "sum"⟩, sum₉_fn.clos)] μ := by
  simp [wrong₁₈_fn, bump₁₄_fn, sum₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `((sum 1) + (bump 2))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.binop .add (.app (.var ⟨9, "sum"⟩) (.int 1)) (.app (.var ⟨14, "bump"⟩) (.int 2))) (fun _ _ => True) [(⟨18, "wrong"⟩, wrong₁₈_fn.clos), (⟨14, "bump"⟩, bump₁₄_fn.clos), (⟨9, "sum"⟩, sum₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [wrong₁₈_fn, bump₁₄_fn, sum₉_fn]) (.cons (.cons (.cons .nil sum₉_body) bump₁₄_body) wrong₁₈_body) (top1_wp μ)
