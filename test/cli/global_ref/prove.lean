import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let add x = ...`, with its contract. -/
def add₁₁_fn : RecFun where
  name := ⟨11, "add"⟩
  recursive := false
  x := ⟨9, "x"⟩
  body := (.letin ⟨10, "_"⟩ (.assign (.var ⟨8, "total"⟩) (.binop .add (.deref (.var ⟨8, "total"⟩)) (.var ⟨9, "x"⟩))) (.deref (.var ⟨8, "total"⟩)))
  ρ := [(⟨8, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₉ : Int) (total₈ : Int), μ[0]? = some [.int total₈] ∧ arg0 = .int x₉ ∧ ((0 ≤ x₉) ∧ (0 ≤ total₈))
      | _, _ => False
    post := fun
      | [arg0], _, res, μ' => ∃ (x₉ : Int) (result₁₂ : Int) (total₈ : Int), μ'[0]? = some [.int total₈] ∧ arg0 = .int x₉ ∧ res = .int result₁₂ ∧ ((result₁₂ = total₈) ∧ (total₈ ≥ x₉))
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₁₁_body : add₁₁_fn.BodyOk .none [add₁₁_fn] := by
  intro va μ ⟨x₉, total₈, hg0, hva, hpre⟩
  subst hva
  simp [add₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₁₁_correct : add₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add₁₁_fn]) (.cons .nil add₁₁_body) (by simp)

/-- `let double x = ...`, with its contract. -/
def double₁₄_fn : RecFun where
  name := ⟨14, "double"⟩
  recursive := false
  x := ⟨13, "x"⟩
  body := (.binop .mul (.int 2) (.var ⟨13, "x"⟩))
  ρ := [(⟨11, "add"⟩, add₁₁_fn.clos), (⟨8, "total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁₃ : Int) (total₈ : Int), μ[0]? = some [.int total₈] ∧ arg0 = .int x₁₃ ∧ True
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁₃ : Int) (result₁₅ : Int) (total₈ : Int), μ'[0]? = some [.int total₈] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁₃ ∧ res = .int result₁₅ ∧ (result₁₅ = (2 * x₁₃))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₁₄_body : double₁₄_fn.BodyOk .none [double₁₄_fn, add₁₁_fn] := by
  intro va μ ⟨x₁₃, total₈, hg0, hva, hpre⟩
  subst hva
  simp [double₁₄_fn, add₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₁₄_correct : double₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₁₄_fn, add₁₁_fn]) (.cons (.cons .nil add₁₁_body) double₁₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (add 5) in (let _ = (double 3) in (add 1)))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [double₁₄_fn, add₁₁_fn] (.letin ⟨16, "_"⟩ (.app (.var ⟨11, "add"⟩) (.int 5)) (.letin ⟨17, "_"⟩ (.app (.var ⟨14, "double"⟩) (.int 3)) (.app (.var ⟨11, "add"⟩) (.int 1)))) (fun _ _ => True) [(⟨14, "double"⟩, double₁₄_fn.clos), (⟨11, "add"⟩, add₁₁_fn.clos), (⟨8, "total"⟩, (.ref 0))] [[(.int 0)]] := by
  simp [double₁₄_fn, add₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (add 5) in (let _ = (double 3) in (add 1)))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨16, "_"⟩ (.app (.var ⟨11, "add"⟩) (.int 5)) (.letin ⟨17, "_"⟩ (.app (.var ⟨14, "double"⟩) (.int 3)) (.app (.var ⟨11, "add"⟩) (.int 1)))) (fun _ _ => True) [(⟨14, "double"⟩, double₁₄_fn.clos), (⟨11, "add"⟩, add₁₁_fn.clos), (⟨8, "total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [double₁₄_fn, add₁₁_fn]) (.cons (.cons .nil add₁₁_body) double₁₄_body) top1_wp
