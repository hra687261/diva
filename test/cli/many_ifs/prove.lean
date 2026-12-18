import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let f x = ...`, with its contract. -/
def f₉_fn : RecFun where
  name := ⟨9, "f"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨1, "a0"⟩ (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.binop .sub (.int 0) (.var ⟨0, "x"⟩)) (.var ⟨0, "x"⟩)) (.letin ⟨2, "a1"⟩ (.ite (.binop .lt (.var ⟨1, "a0"⟩) (.int 10)) (.binop .add (.var ⟨1, "a0"⟩) (.int 1)) (.var ⟨1, "a0"⟩)) (.letin ⟨3, "a2"⟩ (.ite (.binop .lt (.var ⟨2, "a1"⟩) (.int 20)) (.binop .add (.var ⟨2, "a1"⟩) (.int 1)) (.var ⟨2, "a1"⟩)) (.letin ⟨4, "a3"⟩ (.ite (.binop .lt (.var ⟨3, "a2"⟩) (.int 30)) (.binop .add (.var ⟨3, "a2"⟩) (.int 1)) (.var ⟨3, "a2"⟩)) (.letin ⟨5, "a4"⟩ (.ite (.binop .lt (.var ⟨4, "a3"⟩) (.int 40)) (.binop .add (.var ⟨4, "a3"⟩) (.int 1)) (.var ⟨4, "a3"⟩)) (.letin ⟨6, "a5"⟩ (.ite (.binop .lt (.var ⟨5, "a4"⟩) (.int 50)) (.binop .add (.var ⟨5, "a4"⟩) (.int 1)) (.var ⟨5, "a4"⟩)) (.letin ⟨7, "a6"⟩ (.ite (.binop .lt (.var ⟨6, "a5"⟩) (.int 60)) (.binop .add (.var ⟨6, "a5"⟩) (.int 1)) (.var ⟨6, "a5"⟩)) (.letin ⟨8, "a7"⟩ (.ite (.binop .lt (.var ⟨7, "a6"⟩) (.int 70)) (.binop .add (.var ⟨7, "a6"⟩) (.int 1)) (.var ⟨7, "a6"⟩)) (.var ⟨8, "a7"⟩)))))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₁₀ : Int), arg0 = .int x₀ ∧ res = .int r₁₀ ∧ (r₁₀ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₉_body : f₉_fn.BodyOk .none [f₉_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] (fun r₁₀ : Int => (r₁₀ ≥ 0))
    (.allTmp (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.eq (.tmp 0) (.sub (.lit 0) (.var ⟨0, "x"⟩)))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.eq (.tmp 0) (.var ⟨0, "x"⟩)))) (.allTmp (.eq (.tmp 1) (.tmp 0)) (.allTmp (.and (.imp (.lt (.tmp 1) (.lit 10)) (.eq (.tmp 2) (.add (.tmp 1) (.lit 1)))) (.imp (.not (.lt (.tmp 1) (.lit 10))) (.eq (.tmp 2) (.tmp 1)))) (.allTmp (.eq (.tmp 3) (.tmp 2)) (.allTmp (.and (.imp (.lt (.tmp 3) (.lit 20)) (.eq (.tmp 4) (.add (.tmp 3) (.lit 1)))) (.imp (.not (.lt (.tmp 3) (.lit 20))) (.eq (.tmp 4) (.tmp 3)))) (.allTmp (.eq (.tmp 5) (.tmp 4)) (.allTmp (.and (.imp (.lt (.tmp 5) (.lit 30)) (.eq (.tmp 6) (.add (.tmp 5) (.lit 1)))) (.imp (.not (.lt (.tmp 5) (.lit 30))) (.eq (.tmp 6) (.tmp 5)))) (.allTmp (.eq (.tmp 7) (.tmp 6)) (.allTmp (.and (.imp (.lt (.tmp 7) (.lit 40)) (.eq (.tmp 8) (.add (.tmp 7) (.lit 1)))) (.imp (.not (.lt (.tmp 7) (.lit 40))) (.eq (.tmp 8) (.tmp 7)))) (.allTmp (.eq (.tmp 9) (.tmp 8)) (.allTmp (.and (.imp (.lt (.tmp 9) (.lit 50)) (.eq (.tmp 10) (.add (.tmp 9) (.lit 1)))) (.imp (.not (.lt (.tmp 9) (.lit 50))) (.eq (.tmp 10) (.tmp 9)))) (.allTmp (.eq (.tmp 11) (.tmp 10)) (.allTmp (.and (.imp (.lt (.tmp 11) (.lit 60)) (.eq (.tmp 12) (.add (.tmp 11) (.lit 1)))) (.imp (.not (.lt (.tmp 11) (.lit 60))) (.eq (.tmp 12) (.tmp 11)))) (.allTmp (.eq (.tmp 13) (.tmp 12)) (.allTmp (.and (.imp (.lt (.tmp 13) (.lit 70)) (.eq (.tmp 14) (.add (.tmp 13) (.lit 1)))) (.imp (.not (.lt (.tmp 13) (.lit 70))) (.eq (.tmp 14) (.tmp 13)))) (.allTmp (.eq (.tmp 15) (.tmp 14)) (.and (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.and .tt (.and .tt .tt))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) .tt))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.tmp 1) (.lit 10)) (.and .tt (.and .tt .tt))) (.imp (.not (.lt (.tmp 1) (.lit 10))) .tt))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.tmp 3) (.lit 20)) (.and .tt (.and .tt .tt))) (.imp (.not (.lt (.tmp 3) (.lit 20))) .tt))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.tmp 5) (.lit 30)) (.and .tt (.and .tt .tt))) (.imp (.not (.lt (.tmp 5) (.lit 30))) .tt))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.tmp 7) (.lit 40)) (.and .tt (.and .tt .tt))) (.imp (.not (.lt (.tmp 7) (.lit 40))) .tt))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.tmp 9) (.lit 50)) (.and .tt (.and .tt .tt))) (.imp (.not (.lt (.tmp 9) (.lit 50))) .tt))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.tmp 11) (.lit 60)) (.and .tt (.and .tt .tt))) (.imp (.not (.lt (.tmp 11) (.lit 60))) .tt))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.tmp 13) (.lit 70)) (.and .tt (.and .tt .tt))) (.imp (.not (.lt (.tmp 13) (.lit 70))) .tt))) .tt)))))))) (.app 0 [(.tmp 15)]))))))))))))))))))
    (by decide +kernel) rfl (fun r h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (∀ t0 : Int, (((x₀ < (0 : Int)) → (t0 = ((0 : Int) - x₀))) ∧ ((¬ (x₀ < (0 : Int))) → (t0 = x₀))) → (∀ t1 : Int, (t1 = t0) → (∀ t2 : Int, (((t1 < (10 : Int)) → (t2 = (t1 + (1 : Int)))) ∧ ((¬ (t1 < (10 : Int))) → (t2 = t1))) → (∀ t3 : Int, (t3 = t2) → (∀ t4 : Int, (((t3 < (20 : Int)) → (t4 = (t3 + (1 : Int)))) ∧ ((¬ (t3 < (20 : Int))) → (t4 = t3))) → (∀ t5 : Int, (t5 = t4) → (∀ t6 : Int, (((t5 < (30 : Int)) → (t6 = (t5 + (1 : Int)))) ∧ ((¬ (t5 < (30 : Int))) → (t6 = t5))) → (∀ t7 : Int, (t7 = t6) → (∀ t8 : Int, (((t7 < (40 : Int)) → (t8 = (t7 + (1 : Int)))) ∧ ((¬ (t7 < (40 : Int))) → (t8 = t7))) → (∀ t9 : Int, (t9 = t8) → (∀ t10 : Int, (((t9 < (50 : Int)) → (t10 = (t9 + (1 : Int)))) ∧ ((¬ (t9 < (50 : Int))) → (t10 = t9))) → (∀ t11 : Int, (t11 = t10) → (∀ t12 : Int, (((t11 < (60 : Int)) → (t12 = (t11 + (1 : Int)))) ∧ ((¬ (t11 < (60 : Int))) → (t12 = t11))) → (∀ t13 : Int, (t13 = t12) → (∀ t14 : Int, (((t13 < (70 : Int)) → (t14 = (t13 + (1 : Int)))) ∧ ((¬ (t13 < (70 : Int))) → (t14 = t13))) → (∀ t15 : Int, (t15 = t14) → ((((True ∧ (True ∧ True)) ∧ (((x₀ < (0 : Int)) → (True ∧ (True ∧ True))) ∧ ((¬ (x₀ < (0 : Int))) → True))) ∧ (((True ∧ (True ∧ True)) ∧ (((t1 < (10 : Int)) → (True ∧ (True ∧ True))) ∧ ((¬ (t1 < (10 : Int))) → True))) ∧ (((True ∧ (True ∧ True)) ∧ (((t3 < (20 : Int)) → (True ∧ (True ∧ True))) ∧ ((¬ (t3 < (20 : Int))) → True))) ∧ (((True ∧ (True ∧ True)) ∧ (((t5 < (30 : Int)) → (True ∧ (True ∧ True))) ∧ ((¬ (t5 < (30 : Int))) → True))) ∧ (((True ∧ (True ∧ True)) ∧ (((t7 < (40 : Int)) → (True ∧ (True ∧ True))) ∧ ((¬ (t7 < (40 : Int))) → True))) ∧ (((True ∧ (True ∧ True)) ∧ (((t9 < (50 : Int)) → (True ∧ (True ∧ True))) ∧ ((¬ (t9 < (50 : Int))) → True))) ∧ (((True ∧ (True ∧ True)) ∧ (((t11 < (60 : Int)) → (True ∧ (True ∧ True))) ∧ ((¬ (t11 < (60 : Int))) → True))) ∧ (((True ∧ (True ∧ True)) ∧ (((t13 < (70 : Int)) → (True ∧ (True ∧ True))) ∧ ((¬ (t13 < (70 : Int))) → True))) ∧ True)))))))) ∧ (t15 ≥ 0))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₉_correct : f₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₉_fn]) (.cons .nil f₉_body) (by simp)

/-- The proof obligation of the top-level expression `(f 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [f₉_fn] (.app (.var ⟨9, "f"⟩) (.int 5)) (fun _ _ => True) [(⟨9, "f"⟩, f₉_fn.clos)] μ := by
  simp [f₉_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(f 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨9, "f"⟩) (.int 5)) (fun _ _ => True) [(⟨9, "f"⟩, f₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [f₉_fn]) (.cons .nil f₉_body) (top1_wp μ)
