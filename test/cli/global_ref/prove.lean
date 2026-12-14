import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let add x = ...`, with its contract. -/
def add₁₀_fn : RecFun where
  name := ⟨10, "add"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨9, "_"⟩ (.assign (.var ⟨7, "total"⟩) (.binop .add (.deref (.var ⟨7, "total"⟩)) (.var ⟨8, "x"⟩))) (.deref (.var ⟨7, "total"⟩)))
  ρ := [(⟨7, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₈ : Int) (total₇ : Int), μ[0]? = some [.int total₇] ∧ arg0 = .int x₈ ∧ ((0 ≤ x₈) ∧ (0 ≤ total₇))
      | _, _ => False
    post := fun
      | [arg0], _, res, μ' => ∃ (x₈ : Int) (result₁₁ : Int) (total₇ : Int), μ'[0]? = some [.int total₇] ∧ arg0 = .int x₈ ∧ res = .int result₁₁ ∧ ((result₁₁ = total₇) ∧ (total₇ ≥ x₈))
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₁₀_body : add₁₀_fn.BodyOk .none [add₁₀_fn] := by
  intro va μ ⟨x₈, total₇, hg0, hva, hpre⟩
  subst hva
  simp [add₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₁₀_correct : add₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add₁₀_fn]) (.cons .nil add₁₀_body) (by simp)

/-- `let double x = ...`, with its contract. -/
def double₁₃_fn : RecFun where
  name := ⟨13, "double"⟩
  recursive := false
  x := ⟨12, "x"⟩
  body := (.binop .mul (.int 2) (.var ⟨12, "x"⟩))
  ρ := [(⟨10, "add"⟩, add₁₀_fn.clos), (⟨7, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁₂ : Int) (total₇ : Int), μ[0]? = some [.int total₇] ∧ arg0 = .int x₁₂ ∧ True
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁₂ : Int) (result₁₄ : Int) (total₇ : Int), μ'[0]? = some [.int total₇] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁₂ ∧ res = .int result₁₄ ∧ (result₁₄ = (2 * x₁₂))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₁₃_body : double₁₃_fn.BodyOk .none [double₁₃_fn, add₁₀_fn] := by
  intro va μ ⟨x₁₂, total₇, hg0, hva, hpre⟩
  subst hva
  simp [double₁₃_fn, add₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₁₃_correct : double₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₁₃_fn, add₁₀_fn]) (.cons (.cons .nil add₁₀_body) double₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (add 5) in (let _ = (double 3) in (add 1)))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [double₁₃_fn, add₁₀_fn] (.letin ⟨15, "_"⟩ (.app (.var ⟨10, "add"⟩) (.int 5)) (.letin ⟨16, "_"⟩ (.app (.var ⟨13, "double"⟩) (.int 3)) (.app (.var ⟨10, "add"⟩) (.int 1)))) (fun _ _ => True) [(⟨13, "double"⟩, double₁₃_fn.clos), (⟨10, "add"⟩, add₁₀_fn.clos), (⟨7, "total"⟩, (.ref 0))] [[(.int 0)]] := by
  simp [double₁₃_fn, add₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (add 5) in (let _ = (double 3) in (add 1)))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨15, "_"⟩ (.app (.var ⟨10, "add"⟩) (.int 5)) (.letin ⟨16, "_"⟩ (.app (.var ⟨13, "double"⟩) (.int 3)) (.app (.var ⟨10, "add"⟩) (.int 1)))) (fun _ _ => True) [(⟨13, "double"⟩, double₁₃_fn.clos), (⟨10, "add"⟩, add₁₀_fn.clos), (⟨7, "total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [double₁₃_fn, add₁₀_fn]) (.cons (.cons .nil add₁₀_body) double₁₃_body) top1_wp
