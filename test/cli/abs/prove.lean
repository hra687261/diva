import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `abs`. -/
def abs₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ ((r₂ ≥ 0) ∧ ((r₂ ≥ x₀) ∧ (r₂ ≥ (0 - x₀))))
      | _, _, _, _ => False }

/-- `let abs x = ...`, with its contract. -/
def abs₁_fn : RecFun where
  name := ⟨1, "abs"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.binop .sub (.int 0) (.var ⟨0, "x"⟩)) (.var ⟨0, "x"⟩))
  ρ := []
  spec := abs₁_spec

/-- The result of `abs` is an integer. -/
theorem abs₁_gives : abs₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [abs₁_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `abs`. If the proof fails, write one by hand. -/
theorem abs₁_body : abs₁_fn.BodyOk .none [abs₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun (r₂_v : Value) (μ' : Store) => ∃ (r₂ : Int), r₂_v = .int r₂ ∧ ((r₂ ≥ 0) ∧ ((r₂ ≥ x₀) ∧ (r₂ ≥ (0 - x₀)))))
    [(⟨1, "abs"⟩, none)] [.value] [] [] true
    (.forallInt (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.eq (.tmp 0) (.sub (.lit 0) (.var ⟨0, "x"⟩)))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.eq (.tmp 0) (.var ⟨0, "x"⟩)))) (.appS 0 [.init] [(.int (.tmp 0))]))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₂, hres, h⟩ => .intro x₀ (.intro r₂ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (((x₀ < (0 : Int)) → (t0 = ((0 : Int) - x₀))) ∧ ((¬ (x₀ < (0 : Int))) → (t0 = x₀))) → (∃ (r₂ : Int), (Value.int t0) = .int r₂ ∧ ((r₂ ≥ 0) ∧ ((r₂ ≥ x₀) ∧ (r₂ ≥ (0 - x₀)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `abs` meets its contract: every call of `abs` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem abs₁_correct : abs₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [abs₁_fn]) (.cons .nil abs₁_body) (by simp)

/-- The contract of `dist`. -/
def dist₄_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (a₃ : Int), arg0 = .int a₃ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₃ : Int) (result₅ : Int), arg0 = .int a₃ ∧ res = .int result₅ ∧ (result₅ ≥ 0)
      | _, _, _, _ => False }

/-- `let dist a = ...`, with its contract. -/
def dist₄_fn : RecFun where
  name := ⟨4, "dist"⟩
  recursive := false
  x := ⟨3, "a"⟩
  body := (.app (.var ⟨1, "abs"⟩) (.binop .sub (.var ⟨3, "a"⟩) (.int 10)))
  ρ := [(⟨1, "abs"⟩, abs₁_fn.clos)]
  spec := dist₄_spec

/-- The result of `dist` is an integer. -/
theorem dist₄_gives : dist₄_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [dist₄_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `dist`. If the proof fails, write one by hand. -/
theorem dist₄_body : dist₄_fn.BodyOk .none [dist₄_fn, abs₁_fn] := by
  intro va μ ⟨a₃, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨3, "a"⟩] [] [] []
    (fun (result₅_v : Value) (μ' : Store) => ∃ (result₅ : Int), result₅_v = .int result₅ ∧ (result₅ ≥ 0))
    [(⟨4, "dist"⟩, none), (⟨1, "abs"⟩, some 1)] [.value, .int] [] [] true
    (.and (.appS 3 [.init] [(.int (.sub (.var ⟨3, "a"⟩) (.lit 10)))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.sub (.var ⟨3, "a"⟩) (.lit 10))), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, abs₁_gives, trivial⟩) trivial
    (fun _ _ ⟨result₅, hres, h⟩ => .intro a₃ (.intro result₅ (⟨rfl, hres, h⟩)))
  kernel_show (((abs₁_spec.pre [(Value.int (a₃ - (10 : Int)))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (abs₁_spec.post [(Value.int (a₃ - (10 : Int)))] (μ) (Value.int t0) (t1)) → (∃ (result₅ : Int), (Value.int t0) = .int result₅ ∧ (result₅ ≥ 0))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, abs₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist₄_correct : dist₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist₄_fn, abs₁_fn]) (.cons (.cons .nil abs₁_body) dist₄_body) (by simp)

/-- The proof obligation of the top-level expression `(dist 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dist₄_fn, abs₁_fn] (.app (.var ⟨4, "dist"⟩) (.int 3)) (fun _ _ => True) [(⟨4, "dist"⟩, dist₄_fn.clos), (⟨1, "abs"⟩, abs₁_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨4, "dist"⟩, some 1), (⟨1, "abs"⟩, none)] [.int, .value] [] []
    (.and (.appS 1 [.init] [(.int (.lit 3))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 3)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨dist₄_gives, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((dist₄_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (dist₄_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, dist₄_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(dist 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨4, "dist"⟩) (.int 3)) (fun _ _ => True) [(⟨4, "dist"⟩, dist₄_fn.clos), (⟨1, "abs"⟩, abs₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dist₄_fn, abs₁_fn]) (.cons (.cons .nil abs₁_body) dist₄_body) (top1_wp μ)
