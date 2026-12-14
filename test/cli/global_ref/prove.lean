import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let add x = ...`, with its contract. -/
def add₃_fn : RecFun where
  name := ⟨3, "add"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨2, "_"⟩ (.assign (.var ⟨0, "total"⟩) (.binop .add (.deref (.var ⟨0, "total"⟩)) (.var ⟨1, "x"⟩))) (.deref (.var ⟨0, "total"⟩)))
  ρ := [(⟨0, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁ : Int) (total₀ : Int), μ[0]? = some [.int total₀] ∧ arg0 = .int x₁ ∧ ((0 ≤ x₁) ∧ (0 ≤ total₀))
      | _, _ => False
    post := fun
      | [arg0], _, res, μ' => ∃ (x₁ : Int) (result₄ : Int) (total₀ : Int), μ'[0]? = some [.int total₀] ∧ arg0 = .int x₁ ∧ res = .int result₄ ∧ ((result₄ = total₀) ∧ (total₀ ≥ x₁))
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₃_body : add₃_fn.BodyOk .none [add₃_fn] := by
  intro va μ ⟨x₁, total₀, hg0, hva, hpre⟩
  subst hva
  simp [add₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₃_correct : add₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add₃_fn]) (.cons .nil add₃_body) (by simp)

/-- `let double x = ...`, with its contract. -/
def double₆_fn : RecFun where
  name := ⟨6, "double"⟩
  recursive := false
  x := ⟨5, "x"⟩
  body := (.binop .mul (.int 2) (.var ⟨5, "x"⟩))
  ρ := [(⟨3, "add"⟩, add₃_fn.clos), (⟨0, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₅ : Int) (total₀ : Int), μ[0]? = some [.int total₀] ∧ arg0 = .int x₅ ∧ True
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₅ : Int) (result₇ : Int) (total₀ : Int), μ'[0]? = some [.int total₀] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₅ ∧ res = .int result₇ ∧ (result₇ = (2 * x₅))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₆_body : double₆_fn.BodyOk .none [double₆_fn, add₃_fn] := by
  intro va μ ⟨x₅, total₀, hg0, hva, hpre⟩
  subst hva
  simp [double₆_fn, add₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₆_correct : double₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₆_fn, add₃_fn]) (.cons (.cons .nil add₃_body) double₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (add 5) in (let _ = (double 3) in (add 1)))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [double₆_fn, add₃_fn] (.letin ⟨8, "_"⟩ (.app (.var ⟨3, "add"⟩) (.int 5)) (.letin ⟨9, "_"⟩ (.app (.var ⟨6, "double"⟩) (.int 3)) (.app (.var ⟨3, "add"⟩) (.int 1)))) (fun _ _ => True) [(⟨6, "double"⟩, double₆_fn.clos), (⟨3, "add"⟩, add₃_fn.clos), (⟨0, "total"⟩, (.ref 0))] [[(.int 0)]] := by
  simp [double₆_fn, add₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (add 5) in (let _ = (double 3) in (add 1)))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨8, "_"⟩ (.app (.var ⟨3, "add"⟩) (.int 5)) (.letin ⟨9, "_"⟩ (.app (.var ⟨6, "double"⟩) (.int 3)) (.app (.var ⟨3, "add"⟩) (.int 1)))) (fun _ _ => True) [(⟨6, "double"⟩, double₆_fn.clos), (⟨3, "add"⟩, add₃_fn.clos), (⟨0, "total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [double₆_fn, add₃_fn]) (.cons (.cons .nil add₃_body) double₆_body) top1_wp
