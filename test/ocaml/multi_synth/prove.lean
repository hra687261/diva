import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `Lib.twice`. -/
def Lib.twice₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₃ : Int), arg0 = .int x₀ ∧ res = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (2 * x₀))
      | _, _, _, _ => False }

/-- `let Lib.twice x = ...`, with its contract. -/
def Lib.twice₂_fn : RecFun where
  name := ⟨2, "Lib.twice"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := Lib.twice₂_spec

/-- The result of `Lib.twice` is an integer. -/
theorem Lib.twice₂_gives : Lib.twice₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [Lib.twice₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `Lib.twice`. If the proof fails, write one by hand. -/
theorem Lib.twice₂_body : Lib.twice₂_fn.BodyOk .none [Lib.twice₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun (r₃_v : Value) (μ' : Store) => ∃ (r₃ : Int), r₃_v = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (2 * x₀)))
    [(⟨2, "Lib.twice"⟩, none)] [.value] [] [] true
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.appS 0 [.init] [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₃, hres, h⟩ => .intro x₀ (.intro r₃ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ + x₀)) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ (∃ (r₃ : Int), (Value.int t0) = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (2 * x₀))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `Lib.twice` meets its contract: every call of `Lib.twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.twice₂_correct : Lib.twice₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.twice₂_fn]) (.cons .nil Lib.twice₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (Lib.twice 4) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Lib.twice₂_fn] (.letin ⟨4, "_"⟩ (.app (.var ⟨2, "Lib.twice"⟩) (.int 4)) .unit) (fun _ _ => True) [(⟨2, "Lib.twice"⟩, Lib.twice₂_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨2, "Lib.twice"⟩, some 1)] [.int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 4))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 4)), (.int (.tmp 0))]) (.forallInt (.eq (.tmp 2) (.tmp 0)) (.appS 0 [(.tmp 1)] [])))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨Lib.twice₂_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((Lib.twice₂_spec.pre [(Value.int (4 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (Lib.twice₂_spec.post [(Value.int (4 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → True))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Lib.twice₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (Lib.twice 4) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "_"⟩ (.app (.var ⟨2, "Lib.twice"⟩) (.int 4)) .unit) (fun _ _ => True) [(⟨2, "Lib.twice"⟩, Lib.twice₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [Lib.twice₂_fn]) (.cons .nil Lib.twice₂_body) (top1_wp μ)
