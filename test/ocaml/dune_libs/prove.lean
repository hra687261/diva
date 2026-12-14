import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Mylib.Util.next x = ...`, with its contract. -/
def Mylib.Util.next₁₁_fn : RecFun where
  name := ⟨11, "Mylib.Util.next"⟩
  recursive := false
  x := ⟨9, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨9, "x"⟩) (.var ⟨8, "Base.Consts.one"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨8, "Base.Consts.one"⟩, (.int 1))]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₉ : Int), arg0 = .int x₉ ∧ ((-4611686018427387904) ≤ x₉) ∧ (x₉ ≤ 4611686018427387903) ∧ ((0 ≤ x₉) ∧ (x₉ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₉ : Int) (r₁₂ : Int), arg0 = .int x₉ ∧ res = .int r₁₂ ∧ ((-4611686018427387904) ≤ r₁₂) ∧ (r₁₂ ≤ 4611686018427387903) ∧ (r₁₂ = (x₉ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `Mylib.Util.next`. If the proof fails, write one by hand. -/
theorem Mylib.Util.next₁₁_body : Mylib.Util.next₁₁_fn.BodyOk .none [Mylib.Util.next₁₁_fn] := by
  intro va μ ⟨x₉, hva, hpre⟩
  subst hva
  simp [Mylib.Util.next₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Mylib.Util.next` meets its contract: every call of `Mylib.Util.next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Mylib.Util.next₁₁_correct : Mylib.Util.next₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Mylib.Util.next₁₁_fn]) (.cons .nil Mylib.Util.next₁₁_body) (by simp)

/-- `let Mylib.Calc.twice x = ...`, with its contract. -/
def Mylib.Calc.twice₁₄_fn : RecFun where
  name := ⟨14, "Mylib.Calc.twice"⟩
  recursive := false
  x := ⟨13, "x"⟩
  body := (.app (.var ⟨11, "Mylib.Util.next"⟩) (.app (.var ⟨11, "Mylib.Util.next"⟩) (.var ⟨13, "x"⟩)))
  ρ := [(⟨11, "Mylib.Util.next"⟩, Mylib.Util.next₁₁_fn.clos), (⟨8, "Base.Consts.one"⟩, (.int 1))]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₃ : Int), arg0 = .int x₁₃ ∧ ((-4611686018427387904) ≤ x₁₃) ∧ (x₁₃ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₃) ∧ (x₁₃ < 50))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₃ : Int) (r₁₅ : Int), arg0 = .int x₁₃ ∧ res = .int r₁₅ ∧ ((-4611686018427387904) ≤ r₁₅) ∧ (r₁₅ ≤ 4611686018427387903) ∧ (r₁₅ = (x₁₃ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `Mylib.Calc.twice`. If the proof fails, write one by hand. -/
theorem Mylib.Calc.twice₁₄_body : Mylib.Calc.twice₁₄_fn.BodyOk .none [Mylib.Calc.twice₁₄_fn, Mylib.Util.next₁₁_fn] := by
  intro va μ ⟨x₁₃, hva, hpre⟩
  subst hva
  simp [Mylib.Calc.twice₁₄_fn, Mylib.Util.next₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `Mylib.Calc.twice` meets its contract: every call of `Mylib.Calc.twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Mylib.Calc.twice₁₄_correct : Mylib.Calc.twice₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Mylib.Calc.twice₁₄_fn, Mylib.Util.next₁₁_fn]) (.cons (.cons .nil Mylib.Util.next₁₁_body) Mylib.Calc.twice₁₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (Mylib.Calc.twice 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Mylib.Calc.twice₁₄_fn, Mylib.Util.next₁₁_fn] (.letin ⟨16, "_"⟩ (.app (.var ⟨14, "Mylib.Calc.twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨14, "Mylib.Calc.twice"⟩, Mylib.Calc.twice₁₄_fn.clos), (⟨11, "Mylib.Util.next"⟩, Mylib.Util.next₁₁_fn.clos), (⟨8, "Base.Consts.one"⟩, (.int 1))] μ := by
  simp [Mylib.Calc.twice₁₄_fn, Mylib.Util.next₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (Mylib.Calc.twice 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨16, "_"⟩ (.app (.var ⟨14, "Mylib.Calc.twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨14, "Mylib.Calc.twice"⟩, Mylib.Calc.twice₁₄_fn.clos), (⟨11, "Mylib.Util.next"⟩, Mylib.Util.next₁₁_fn.clos), (⟨8, "Base.Consts.one"⟩, (.int 1))] μ :=
  Holds.of_wp (S := .none) (Γ := [Mylib.Calc.twice₁₄_fn, Mylib.Util.next₁₁_fn]) (.cons (.cons .nil Mylib.Util.next₁₁_body) Mylib.Calc.twice₁₄_body) (top1_wp μ)
