import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Mylib.Util.next x = ...`, with its contract. -/
def Mylib.Util.next₉_fn : RecFun where
  name := ⟨9, "Mylib.Util.next"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "x"⟩) (.var ⟨6, "Base.Consts.one"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨6, "Base.Consts.one"⟩, (.int 1))]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ ((-4611686018427387904) ≤ x₇) ∧ (x₇ ≤ 4611686018427387903) ∧ ((0 ≤ x₇) ∧ (x₇ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (r₁₀ : Int), arg0 = .int x₇ ∧ res = .int r₁₀ ∧ ((-4611686018427387904) ≤ r₁₀) ∧ (r₁₀ ≤ 4611686018427387903) ∧ (r₁₀ = (x₇ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `Mylib.Util.next`. If the proof fails, write one by hand. -/
theorem Mylib.Util.next₉_body : Mylib.Util.next₉_fn.BodyOk .none [Mylib.Util.next₉_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [Mylib.Util.next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Mylib.Util.next` meets its contract: every call of `Mylib.Util.next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Mylib.Util.next₉_correct : Mylib.Util.next₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Mylib.Util.next₉_fn]) (.cons .nil Mylib.Util.next₉_body) (by simp)

/-- `let Mylib.Calc.twice x = ...`, with its contract. -/
def Mylib.Calc.twice₁₂_fn : RecFun where
  name := ⟨12, "Mylib.Calc.twice"⟩
  recursive := false
  x := ⟨11, "x"⟩
  body := (.app (.var ⟨9, "Mylib.Util.next"⟩) (.app (.var ⟨9, "Mylib.Util.next"⟩) (.var ⟨11, "x"⟩)))
  ρ := [(⟨9, "Mylib.Util.next"⟩, Mylib.Util.next₉_fn.clos), (⟨6, "Base.Consts.one"⟩, (.int 1))]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₁ : Int), arg0 = .int x₁₁ ∧ ((-4611686018427387904) ≤ x₁₁) ∧ (x₁₁ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₁) ∧ (x₁₁ < 50))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₁ : Int) (r₁₃ : Int), arg0 = .int x₁₁ ∧ res = .int r₁₃ ∧ ((-4611686018427387904) ≤ r₁₃) ∧ (r₁₃ ≤ 4611686018427387903) ∧ (r₁₃ = (x₁₁ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `Mylib.Calc.twice`. If the proof fails, write one by hand. -/
theorem Mylib.Calc.twice₁₂_body : Mylib.Calc.twice₁₂_fn.BodyOk .none [Mylib.Calc.twice₁₂_fn, Mylib.Util.next₉_fn] := by
  intro va μ ⟨x₁₁, hva, hpre⟩
  subst hva
  simp [Mylib.Calc.twice₁₂_fn, Mylib.Util.next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Mylib.Calc.twice` meets its contract: every call of `Mylib.Calc.twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Mylib.Calc.twice₁₂_correct : Mylib.Calc.twice₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Mylib.Calc.twice₁₂_fn, Mylib.Util.next₉_fn]) (.cons (.cons .nil Mylib.Util.next₉_body) Mylib.Calc.twice₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (Mylib.Calc.twice 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Mylib.Calc.twice₁₂_fn, Mylib.Util.next₉_fn] (.letin ⟨14, "_"⟩ (.app (.var ⟨12, "Mylib.Calc.twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨12, "Mylib.Calc.twice"⟩, Mylib.Calc.twice₁₂_fn.clos), (⟨9, "Mylib.Util.next"⟩, Mylib.Util.next₉_fn.clos), (⟨6, "Base.Consts.one"⟩, (.int 1))] μ := by
  simp [Mylib.Calc.twice₁₂_fn, Mylib.Util.next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (Mylib.Calc.twice 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨14, "_"⟩ (.app (.var ⟨12, "Mylib.Calc.twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨12, "Mylib.Calc.twice"⟩, Mylib.Calc.twice₁₂_fn.clos), (⟨9, "Mylib.Util.next"⟩, Mylib.Util.next₉_fn.clos), (⟨6, "Base.Consts.one"⟩, (.int 1))] μ :=
  Holds.of_wp (S := .none) (Γ := [Mylib.Calc.twice₁₂_fn, Mylib.Util.next₉_fn]) (.cons (.cons .nil Mylib.Util.next₉_body) Mylib.Calc.twice₁₂_body) (top1_wp μ)
