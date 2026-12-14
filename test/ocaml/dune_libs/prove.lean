import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Mylib.Util.next x = ...`, with its contract. -/
def Mylib.Util.next₁₀_fn : RecFun where
  name := ⟨10, "Mylib.Util.next"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.var ⟨7, "Base.Consts.one"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨7, "Base.Consts.one"⟩, (.int 1))]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ ((-4611686018427387904) ≤ x₈) ∧ (x₈ ≤ 4611686018427387903) ∧ ((0 ≤ x₈) ∧ (x₈ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (r₁₁ : Int), arg0 = .int x₈ ∧ res = .int r₁₁ ∧ ((-4611686018427387904) ≤ r₁₁) ∧ (r₁₁ ≤ 4611686018427387903) ∧ (r₁₁ = (x₈ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `Mylib.Util.next`. If the proof fails, write one by hand. -/
theorem Mylib.Util.next₁₀_body : Mylib.Util.next₁₀_fn.BodyOk .none [Mylib.Util.next₁₀_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [Mylib.Util.next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Mylib.Util.next` meets its contract: every call of `Mylib.Util.next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Mylib.Util.next₁₀_correct : Mylib.Util.next₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Mylib.Util.next₁₀_fn]) (.cons .nil Mylib.Util.next₁₀_body) (by simp)

/-- `let Mylib.Calc.twice x = ...`, with its contract. -/
def Mylib.Calc.twice₁₃_fn : RecFun where
  name := ⟨13, "Mylib.Calc.twice"⟩
  recursive := false
  x := ⟨12, "x"⟩
  body := (.app (.var ⟨10, "Mylib.Util.next"⟩) (.app (.var ⟨10, "Mylib.Util.next"⟩) (.var ⟨12, "x"⟩)))
  ρ := [(⟨10, "Mylib.Util.next"⟩, Mylib.Util.next₁₀_fn.clos), (⟨7, "Base.Consts.one"⟩, (.int 1))]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₂ : Int), arg0 = .int x₁₂ ∧ ((-4611686018427387904) ≤ x₁₂) ∧ (x₁₂ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₂) ∧ (x₁₂ < 50))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₂ : Int) (r₁₄ : Int), arg0 = .int x₁₂ ∧ res = .int r₁₄ ∧ ((-4611686018427387904) ≤ r₁₄) ∧ (r₁₄ ≤ 4611686018427387903) ∧ (r₁₄ = (x₁₂ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `Mylib.Calc.twice`. If the proof fails, write one by hand. -/
theorem Mylib.Calc.twice₁₃_body : Mylib.Calc.twice₁₃_fn.BodyOk .none [Mylib.Calc.twice₁₃_fn, Mylib.Util.next₁₀_fn] := by
  intro va μ ⟨x₁₂, hva, hpre⟩
  subst hva
  simp [Mylib.Calc.twice₁₃_fn, Mylib.Util.next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Mylib.Calc.twice` meets its contract: every call of `Mylib.Calc.twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Mylib.Calc.twice₁₃_correct : Mylib.Calc.twice₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Mylib.Calc.twice₁₃_fn, Mylib.Util.next₁₀_fn]) (.cons (.cons .nil Mylib.Util.next₁₀_body) Mylib.Calc.twice₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (Mylib.Calc.twice 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Mylib.Calc.twice₁₃_fn, Mylib.Util.next₁₀_fn] (.letin ⟨15, "_"⟩ (.app (.var ⟨13, "Mylib.Calc.twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨13, "Mylib.Calc.twice"⟩, Mylib.Calc.twice₁₃_fn.clos), (⟨10, "Mylib.Util.next"⟩, Mylib.Util.next₁₀_fn.clos), (⟨7, "Base.Consts.one"⟩, (.int 1))] μ := by
  simp [Mylib.Calc.twice₁₃_fn, Mylib.Util.next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (Mylib.Calc.twice 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨15, "_"⟩ (.app (.var ⟨13, "Mylib.Calc.twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨13, "Mylib.Calc.twice"⟩, Mylib.Calc.twice₁₃_fn.clos), (⟨10, "Mylib.Util.next"⟩, Mylib.Util.next₁₀_fn.clos), (⟨7, "Base.Consts.one"⟩, (.int 1))] μ :=
  Holds.of_wp (S := .none) (Γ := [Mylib.Calc.twice₁₃_fn, Mylib.Util.next₁₀_fn]) (.cons (.cons .nil Mylib.Util.next₁₀_body) Mylib.Calc.twice₁₃_body) (top1_wp μ)
