import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `digit`. -/
def digit₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isUInt32 x₀)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₂ : Int), arg0 = .int x₀ ∧ res = .int result₂ ∧ (isUInt32 result₂) ∧ (result₂ < 10)
      | _, _, _, _ => False }

/-- `let digit x = ...`, with its contract. -/
def digit₁_fn : RecFun where
  name := ⟨1, "digit"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .mod (.var ⟨0, "x"⟩) (.int 10))
  ρ := []
  spec := digit₁_spec

/-- The result of `digit` is an integer. -/
theorem digit₁_gives : digit₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [digit₁_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `digit`. If the proof fails, write one by hand. -/
theorem digit₁_body : digit₁_fn.BodyOk .none [digit₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun (result₂_v : Value) (μ' : Store) => ∃ (result₂ : Int), result₂_v = .int result₂ ∧ (isUInt32 result₂) ∧ (result₂ < 10))
    [(⟨1, "digit"⟩, none)] [.value] [] [] true
    (.appS 0 [.init] [(.int (.mod (.var ⟨0, "x"⟩) (.lit 10)))])
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₂, hres, h⟩ => .intro x₀ (.intro result₂ (⟨rfl, hres, h⟩)))
  kernel_show ((∃ (result₂ : Int), (Value.int (Int.tmod x₀ (10 : Int))) = .int result₂ ∧ (isUInt32 result₂) ∧ (result₂ < 10)))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `digit` meets its contract: every call of `digit` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem digit₁_correct : digit₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [digit₁_fn]) (.cons .nil digit₁_body) (by simp)

/-- The contract of `dec`. -/
def dec₄_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₃ : Int), arg0 = .int x₃ ∧ (isUInt32 x₃)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₃ : Int) (result₅ : Int), arg0 = .int x₃ ∧ res = .int result₅ ∧ (isUInt32 result₅) ∧ ((¬ (x₃ > 0)) ∨ (result₅ = (x₃ - 1)))
      | _, _, _, _ => False }

/-- `let dec x = ...`, with its contract. -/
def dec₄_fn : RecFun where
  name := ⟨4, "dec"⟩
  recursive := false
  x := ⟨3, "x"⟩
  body := (.binop .mod (.binop .add (.binop .sub (.var ⟨3, "x"⟩) (.int 1)) (.int 4294967296)) (.int 4294967296))
  ρ := [(⟨1, "digit"⟩, digit₁_fn.clos)]
  spec := dec₄_spec

/-- The result of `dec` is an integer. -/
theorem dec₄_gives : dec₄_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [dec₄_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₄_body : dec₄_fn.BodyOk .none [dec₄_fn, digit₁_fn] := by
  intro va μ ⟨x₃, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨3, "x"⟩] [] [] []
    (fun (result₅_v : Value) (μ' : Store) => ∃ (result₅ : Int), result₅_v = .int result₅ ∧ (isUInt32 result₅) ∧ ((¬ (x₃ > 0)) ∨ (result₅ = (x₃ - 1))))
    [(⟨4, "dec"⟩, none), (⟨1, "digit"⟩, none)] [.value, .value] [] [] true
    (.appS 0 [.init] [(.int (.mod (.add (.sub (.var ⟨3, "x"⟩) (.lit 1)) (.lit 4294967296)) (.lit 4294967296)))])
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₅, hres, h⟩ => .intro x₃ (.intro result₅ (⟨rfl, hres, h⟩)))
  kernel_show ((∃ (result₅ : Int), (Value.int (Int.tmod ((x₃ - (1 : Int)) + (4294967296 : Int)) (4294967296 : Int))) = .int result₅ ∧ (isUInt32 result₅) ∧ ((¬ (x₃ > 0)) ∨ (result₅ = (x₃ - 1)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₄_correct : dec₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₄_fn, digit₁_fn]) (.cons (.cons .nil digit₁_body) dec₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let %c = (digit (dec 0)) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dec₄_fn, digit₁_fn] (.letin ⟨6, "%c"⟩ (.app (.var ⟨1, "digit"⟩) (.app (.var ⟨4, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨6, "%c"⟩) (.int 2147483647)) (.var ⟨6, "%c"⟩) (.binop .sub (.var ⟨6, "%c"⟩) (.int 4294967296)))) (fun _ _ => True) [(⟨4, "dec"⟩, dec₄_fn.clos), (⟨1, "digit"⟩, digit₁_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨4, "dec"⟩, some 1), (⟨1, "digit"⟩, some 1)] [.int, .int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 0))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 0)), (.int (.tmp 0))]) (.and (.appS 3 [(.tmp 1)] [(.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 1), (.tmp 3)] [(.int (.tmp 0)), (.int (.tmp 2))]) (.forallInt (.eq (.tmp 4) (.tmp 2)) (.forallInt (.and (.imp (.le (.tmp 4) (.lit 2147483647)) (.eq (.tmp 5) (.tmp 4))) (.imp (.not (.le (.tmp 4) (.lit 2147483647))) (.eq (.tmp 5) (.sub (.tmp 4) (.lit 4294967296))))) (.appS 0 [(.tmp 3)] [])))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨dec₄_gives, digit₁_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((dec₄_spec.pre [(Value.int (0 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (dec₄_spec.post [(Value.int (0 : Int))] (μ) (Value.int t0) (t1)) → ((digit₁_spec.pre [(Value.int t0)] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (digit₁_spec.post [(Value.int t0)] (t1) (Value.int t2) (t3)) → (∀ t4 : Int, (t4 = t2) → (∀ t5 : Int, (((t4 ≤ (2147483647 : Int)) → (t5 = t4)) ∧ ((¬ (t4 ≤ (2147483647 : Int))) → (t5 = (t4 - (4294967296 : Int))))) → True))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, dec₄_spec, digit₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let %c = (digit (dec 0)) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨6, "%c"⟩ (.app (.var ⟨1, "digit"⟩) (.app (.var ⟨4, "dec"⟩) (.int 0))) (.ite (.binop .le (.var ⟨6, "%c"⟩) (.int 2147483647)) (.var ⟨6, "%c"⟩) (.binop .sub (.var ⟨6, "%c"⟩) (.int 4294967296)))) (fun _ _ => True) [(⟨4, "dec"⟩, dec₄_fn.clos), (⟨1, "digit"⟩, digit₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dec₄_fn, digit₁_fn]) (.cons (.cons .nil digit₁_body) dec₄_body) (top1_wp μ)
