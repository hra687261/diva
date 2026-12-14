import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Mylib.Util.next x = ...`, with its contract. -/
def Mylib.Util.next₃_fn : RecFun where
  name := ⟨3, "Mylib.Util.next"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "x"⟩) (.var ⟨0, "Base.Consts.one"⟩)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "Base.Consts.one"⟩, (.int 1))]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁ : Int), arg0 = .int x₁ ∧ ((-4611686018427387904) ≤ x₁) ∧ (x₁ ≤ 4611686018427387903) ∧ ((0 ≤ x₁) ∧ (x₁ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁ : Int) (r₄ : Int), arg0 = .int x₁ ∧ res = .int r₄ ∧ ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ (r₄ = (x₁ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `Mylib.Util.next`. If the proof fails, write one by hand. -/
theorem Mylib.Util.next₃_body : Mylib.Util.next₃_fn.BodyOk .none [Mylib.Util.next₃_fn] := by
  intro va μ ⟨x₁, hva, hpre⟩
  subst hva
  simp [Mylib.Util.next₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Mylib.Util.next` meets its contract: every call of `Mylib.Util.next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Mylib.Util.next₃_correct : Mylib.Util.next₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Mylib.Util.next₃_fn]) (.cons .nil Mylib.Util.next₃_body) (by simp)

/-- `let Mylib.Calc.twice x = ...`, with its contract. -/
def Mylib.Calc.twice₆_fn : RecFun where
  name := ⟨6, "Mylib.Calc.twice"⟩
  recursive := false
  x := ⟨5, "x"⟩
  body := (.app (.var ⟨3, "Mylib.Util.next"⟩) (.app (.var ⟨3, "Mylib.Util.next"⟩) (.var ⟨5, "x"⟩)))
  ρ := [(⟨3, "Mylib.Util.next"⟩, Mylib.Util.next₃_fn.clos), (⟨0, "Base.Consts.one"⟩, (.int 1))]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₅ : Int), arg0 = .int x₅ ∧ ((-4611686018427387904) ≤ x₅) ∧ (x₅ ≤ 4611686018427387903) ∧ ((0 ≤ x₅) ∧ (x₅ < 50))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₅ : Int) (r₇ : Int), arg0 = .int x₅ ∧ res = .int r₇ ∧ ((-4611686018427387904) ≤ r₇) ∧ (r₇ ≤ 4611686018427387903) ∧ (r₇ = (x₅ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `Mylib.Calc.twice`. If the proof fails, write one by hand. -/
theorem Mylib.Calc.twice₆_body : Mylib.Calc.twice₆_fn.BodyOk .none [Mylib.Calc.twice₆_fn, Mylib.Util.next₃_fn] := by
  intro va μ ⟨x₅, hva, hpre⟩
  subst hva
  simp [Mylib.Calc.twice₆_fn, Mylib.Util.next₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Mylib.Calc.twice` meets its contract: every call of `Mylib.Calc.twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Mylib.Calc.twice₆_correct : Mylib.Calc.twice₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Mylib.Calc.twice₆_fn, Mylib.Util.next₃_fn]) (.cons (.cons .nil Mylib.Util.next₃_body) Mylib.Calc.twice₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (Mylib.Calc.twice 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Mylib.Calc.twice₆_fn, Mylib.Util.next₃_fn] (.letin ⟨8, "_"⟩ (.app (.var ⟨6, "Mylib.Calc.twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨6, "Mylib.Calc.twice"⟩, Mylib.Calc.twice₆_fn.clos), (⟨3, "Mylib.Util.next"⟩, Mylib.Util.next₃_fn.clos), (⟨0, "Base.Consts.one"⟩, (.int 1))] μ := by
  simp [Mylib.Calc.twice₆_fn, Mylib.Util.next₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (Mylib.Calc.twice 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨8, "_"⟩ (.app (.var ⟨6, "Mylib.Calc.twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨6, "Mylib.Calc.twice"⟩, Mylib.Calc.twice₆_fn.clos), (⟨3, "Mylib.Util.next"⟩, Mylib.Util.next₃_fn.clos), (⟨0, "Base.Consts.one"⟩, (.int 1))] μ :=
  Holds.of_wp (S := .none) (Γ := [Mylib.Calc.twice₆_fn, Mylib.Util.next₃_fn]) (.cons (.cons .nil Mylib.Util.next₃_body) Mylib.Calc.twice₆_body) (top1_wp μ)
