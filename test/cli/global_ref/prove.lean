import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let add x = ...`, with its contract. -/
def add₉_fn : RecFun where
  name := ⟨9, "add"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letin ⟨8, "_"⟩ (.assign (.var ⟨6, "total"⟩) (.binop .add (.deref (.var ⟨6, "total"⟩)) (.var ⟨7, "x"⟩))) (.deref (.var ⟨6, "total"⟩)))
  ρ := [(⟨6, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₇ : Int) (total₆ : Int), μ[0]? = some [.int total₆] ∧ arg0 = .int x₇ ∧ ((0 ≤ x₇) ∧ (0 ≤ total₆))
      | _, _ => False
    post := fun
      | [arg0], _, res, μ' => ∃ (x₇ : Int) (result₁₀ : Int) (total₆ : Int), μ'[0]? = some [.int total₆] ∧ arg0 = .int x₇ ∧ res = .int result₁₀ ∧ ((result₁₀ = total₆) ∧ (total₆ ≥ x₇))
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₉_body : add₉_fn.BodyOk .none [add₉_fn] := by
  intro va μ ⟨x₇, total₆, hg0, hva, hpre⟩
  subst hva
  simp [add₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₉_correct : add₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add₉_fn]) (.cons .nil add₉_body) (by simp)

/-- `let double x = ...`, with its contract. -/
def double₁₂_fn : RecFun where
  name := ⟨12, "double"⟩
  recursive := false
  x := ⟨11, "x"⟩
  body := (.binop .mul (.int 2) (.var ⟨11, "x"⟩))
  ρ := [(⟨9, "add"⟩, add₉_fn.clos), (⟨6, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁₁ : Int) (total₆ : Int), μ[0]? = some [.int total₆] ∧ arg0 = .int x₁₁ ∧ True
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁₁ : Int) (result₁₃ : Int) (total₆ : Int), μ'[0]? = some [.int total₆] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁₁ ∧ res = .int result₁₃ ∧ (result₁₃ = (2 * x₁₁))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₁₂_body : double₁₂_fn.BodyOk .none [double₁₂_fn, add₉_fn] := by
  intro va μ ⟨x₁₁, total₆, hg0, hva, hpre⟩
  subst hva
  simp [double₁₂_fn, add₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₁₂_correct : double₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₁₂_fn, add₉_fn]) (.cons (.cons .nil add₉_body) double₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (add 5) in (let _ = (double 3) in (add 1)))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [double₁₂_fn, add₉_fn] (.letin ⟨14, "_"⟩ (.app (.var ⟨9, "add"⟩) (.int 5)) (.letin ⟨15, "_"⟩ (.app (.var ⟨12, "double"⟩) (.int 3)) (.app (.var ⟨9, "add"⟩) (.int 1)))) (fun _ _ => True) [(⟨12, "double"⟩, double₁₂_fn.clos), (⟨9, "add"⟩, add₉_fn.clos), (⟨6, "total"⟩, (.ref 0))] [[(.int 0)]] := by
  simp [double₁₂_fn, add₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (add 5) in (let _ = (double 3) in (add 1)))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨14, "_"⟩ (.app (.var ⟨9, "add"⟩) (.int 5)) (.letin ⟨15, "_"⟩ (.app (.var ⟨12, "double"⟩) (.int 3)) (.app (.var ⟨9, "add"⟩) (.int 1)))) (fun _ _ => True) [(⟨12, "double"⟩, double₁₂_fn.clos), (⟨9, "add"⟩, add₉_fn.clos), (⟨6, "total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [double₁₂_fn, add₉_fn]) (.cons (.cons .nil add₉_body) double₁₂_body) top1_wp
