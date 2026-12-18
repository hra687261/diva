import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let fold x = ...`, with its contract. -/
def fold₂_fn : RecFun where
  name := ⟨2, "fold"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.ite (.binop .gt (.var ⟨0, "x"⟩) (.int 50)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨0, "x"⟩) (.int 50)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨0, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₃ : Int), arg0 = .int x₀ ∧ res = .int result₃ ∧ (isSInt32 result₃) ∧ ((¬ (x₀ > 50)) ∨ (result₃ = (x₀ - 50))) ∧ ((¬ (x₀ ≤ 50)) ∨ (result₃ = x₀))
      | _, _, _, _ => False }

/-- The proof obligation of `fold`. If the proof fails, write one by hand. -/
theorem fold₂_body : fold₂_fn.BodyOk .none [fold₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] (fun result₃ : Int => (isSInt32 result₃) ∧ ((¬ (x₀ > 50)) ∨ (result₃ = (x₀ - 50))) ∧ ((¬ (x₀ ≤ 50)) ∨ (result₃ = x₀)))
    (.allTmp (.eq (.tmp 0) (.sub (.var ⟨0, "x"⟩) (.lit 50))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.allTmp (.and (.imp (.lt (.lit 50) (.var ⟨0, "x"⟩)) (.eq (.tmp 2) (.tmp 0))) (.imp (.not (.lt (.lit 50) (.var ⟨0, "x"⟩))) (.eq (.tmp 2) (.var ⟨0, "x"⟩)))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.lit 50) (.var ⟨0, "x"⟩)) (.and (.and .tt (.and .tt .tt)) (.and (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.and .tt (.and .tt .tt))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) .tt))) (.not (.eq (.tmp 1) (.lit 0)))) .tt))) (.imp (.not (.lt (.lit 50) (.var ⟨0, "x"⟩))) .tt))) (.app 0 [(.tmp 2)])))))
    (by decide +kernel) rfl (fun r h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (∀ t0 : Int, (t0 = (x₀ - (50 : Int))) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → (∀ t2 : Int, ((((50 : Int) < x₀) → (t2 = t0)) ∧ ((¬ ((50 : Int) < x₀)) → (t2 = x₀))) → (((True ∧ (True ∧ True)) ∧ ((((50 : Int) < x₀) → ((True ∧ (True ∧ True)) ∧ ((((True ∧ (True ∧ True)) ∧ ((((-2147483648 : Int) ≤ t0) → (True ∧ (True ∧ True))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → True))) ∧ (¬ (t1 = (0 : Int)))) ∧ True))) ∧ ((¬ ((50 : Int) < x₀)) → True))) ∧ (isSInt32 t2) ∧ ((¬ (x₀ > 50)) ∨ (t2 = (x₀ - 50))) ∧ ((¬ (x₀ ≤ 50)) ∨ (t2 = x₀))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `fold` meets its contract: every call of `fold` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem fold₂_correct : fold₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [fold₂_fn]) (.cons .nil fold₂_body) (by simp)

/-- The proof obligation of the top-level expression `(fold 70)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [fold₂_fn] (.app (.var ⟨2, "fold"⟩) (.int 70)) (fun _ _ => True) [(⟨2, "fold"⟩, fold₂_fn.clos)] μ := by
  simp [fold₂_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(fold 70)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨2, "fold"⟩) (.int 70)) (fun _ _ => True) [(⟨2, "fold"⟩, fold₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [fold₂_fn]) (.cons .nil fold₂_body) (top1_wp μ)
