import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `next`. -/
def next₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (result₀ : Int), arg0 = .int result₀ ∧ (isSInt32 result₀) ∧ ((0 ≤ result₀) ∧ (result₀ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (result₀ : Int) (result₃ : Int), arg0 = .int result₀ ∧ res = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (result₀ + 1))
      | _, _, _, _ => False }

/-- `let next result = ...`, with its contract. -/
def next₂_fn : RecFun where
  name := ⟨2, "next"⟩
  recursive := false
  x := ⟨0, "result"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "result"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := next₂_spec

/-- The result of `next` is an integer. -/
theorem next₂_gives : next₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [next₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₂_body : next₂_fn.BodyOk .none [next₂_fn] := by
  intro va μ ⟨result₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "result"⟩] [] [] []
    (fun (result₃_v : Value) (μ' : Store) => ∃ (result₃ : Int), result₃_v = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (result₀ + 1)))
    [(⟨2, "next"⟩, none)] [.value] [] [] true
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨0, "result"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.appS 0 [.init] [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₃, hres, h⟩ => .intro result₀ (.intro result₃ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (result₀ + (1 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (result₃ : Int), (Value.int t0) = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (result₀ + 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₂_correct : next₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₂_fn]) (.cons .nil next₂_body) (by simp)

/-- The proof obligation of the top-level expression `(next 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₂_fn] (.app (.var ⟨2, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨2, "next"⟩, next₂_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨2, "next"⟩, some 1)] [.int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 3))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 3)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨next₂_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((next₂_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (next₂_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, next₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(next 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨2, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨2, "next"⟩, next₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₂_fn]) (.cons .nil next₂_body) (top1_wp μ)
