import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Util.next x = ...`, with its contract. -/
def Util.next₂_fn : RecFun where
  name := ⟨2, "Util.next"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₃ : Int), arg0 = .int x₀ ∧ res = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `Util.next`. If the proof fails, write one by hand. -/
theorem Util.next₂_body : Util.next₂_fn.BodyOk .none [Util.next₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] (fun r₃ : Int => ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + 1)))
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.lit 1))) (.allTmp (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 4611686018427387903)))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 0)) (.and .tt (.and .tt .tt))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 0))) .tt))) (.not (.eq (.tmp 1) (.lit 0)))) .tt)) (.app 0 [(.tmp 0)]))))
    (by decide +kernel) rfl (fun r h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (∀ t0 : Int, (t0 = (x₀ + (1 : Int))) → (∀ t1 : Int, ((((-4611686018427387904 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (4611686018427387903 : Int)))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → (((True ∧ (True ∧ True)) ∧ ((((True ∧ (True ∧ True)) ∧ ((((-4611686018427387904 : Int) ≤ t0) → (True ∧ (True ∧ True))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t0)) → True))) ∧ (¬ (t1 = (0 : Int)))) ∧ True)) ∧ ((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (x₀ + 1)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `Util.next` meets its contract: every call of `Util.next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Util.next₂_correct : Util.next₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Util.next₂_fn]) (.cons .nil Util.next₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (Util.next 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Util.next₂_fn] (.letin ⟨4, "_"⟩ (.app (.var ⟨2, "Util.next"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨2, "Util.next"⟩, Util.next₂_fn.clos)] μ := by
  simp [Util.next₂_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (Util.next 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "_"⟩ (.app (.var ⟨2, "Util.next"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨2, "Util.next"⟩, Util.next₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [Util.next₂_fn]) (.cons .nil Util.next₂_body) (top1_wp μ)
