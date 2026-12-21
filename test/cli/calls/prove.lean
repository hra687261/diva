import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `double`. -/
def double₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (x₀ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ (r₂ ≥ 0)
      | _, _, _, _ => False }

/-- `let double x = ...`, with its contract. -/
def double₁_fn : RecFun where
  name := ⟨1, "double"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩))
  ρ := []
  spec := double₁_spec

/-- The result of `double` is an integer. -/
theorem double₁_gives : double₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [double₁_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₁_body : double₁_fn.BodyOk .none [double₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun (r₂_v : Value) (μ' : Store) => ∃ (r₂ : Int), r₂_v = .int r₂ ∧ (r₂ ≥ 0))
    [(⟨1, "double"⟩, none)] [.value] [] [] true
    (.appS 0 [.init] [(.int (.add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)))])
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₂, hres, h⟩ => .intro x₀ (.intro r₂ (⟨rfl, hres, h⟩)))
  kernel_show ((∃ (r₂ : Int), (Value.int (x₀ + x₀)) = .int r₂ ∧ (r₂ ≥ 0)))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₁_correct : double₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₁_fn]) (.cons .nil double₁_body) (by simp)

/-- The contract of `quad`. -/
def quad₄_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₃ : Int), arg0 = .int x₃ ∧ (x₃ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₃ : Int) (r₅ : Int), arg0 = .int x₃ ∧ res = .int r₅ ∧ (r₅ ≥ 0)
      | _, _, _, _ => False }

/-- `let quad x = ...`, with its contract. -/
def quad₄_fn : RecFun where
  name := ⟨4, "quad"⟩
  recursive := false
  x := ⟨3, "x"⟩
  body := (.app (.var ⟨1, "double"⟩) (.app (.var ⟨1, "double"⟩) (.var ⟨3, "x"⟩)))
  ρ := [(⟨1, "double"⟩, double₁_fn.clos)]
  spec := quad₄_spec

/-- The result of `quad` is an integer. -/
theorem quad₄_gives : quad₄_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [quad₄_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₄_body : quad₄_fn.BodyOk .none [quad₄_fn, double₁_fn] := by
  intro va μ ⟨x₃, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨3, "x"⟩] [] [] []
    (fun (r₅_v : Value) (μ' : Store) => ∃ (r₅ : Int), r₅_v = .int r₅ ∧ (r₅ ≥ 0))
    [(⟨4, "quad"⟩, none), (⟨1, "double"⟩, some 1)] [.value, .int] [] [] true
    (.and (.appS 3 [.init] [(.int (.var ⟨3, "x"⟩))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.var ⟨3, "x"⟩)), (.int (.tmp 0))]) (.and (.appS 3 [(.tmp 1)] [(.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 1), (.tmp 3)] [(.int (.tmp 0)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, double₁_gives, trivial⟩) trivial
    (fun _ _ ⟨r₅, hres, h⟩ => .intro x₃ (.intro r₅ (⟨rfl, hres, h⟩)))
  kernel_show (((double₁_spec.pre [(Value.int x₃)] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (double₁_spec.post [(Value.int x₃)] (μ) (Value.int t0) (t1)) → ((double₁_spec.pre [(Value.int t0)] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (double₁_spec.post [(Value.int t0)] (t1) (Value.int t2) (t3)) → (∃ (r₅ : Int), (Value.int t2) = .int r₅ ∧ (r₅ ≥ 0)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, double₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₄_correct : quad₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₄_fn, double₁_fn]) (.cons (.cons .nil double₁_body) quad₄_body) (by simp)

/-- The proof obligation of the top-level expression `(quad 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [quad₄_fn, double₁_fn] (.app (.var ⟨4, "quad"⟩) (.int 3)) (fun _ _ => True) [(⟨4, "quad"⟩, quad₄_fn.clos), (⟨1, "double"⟩, double₁_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨4, "quad"⟩, some 1), (⟨1, "double"⟩, none)] [.int, .value] [] []
    (.and (.appS 1 [.init] [(.int (.lit 3))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 3)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨quad₄_gives, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((quad₄_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (quad₄_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, quad₄_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(quad 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨4, "quad"⟩) (.int 3)) (fun _ _ => True) [(⟨4, "quad"⟩, quad₄_fn.clos), (⟨1, "double"⟩, double₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [quad₄_fn, double₁_fn]) (.cons (.cons .nil double₁_body) quad₄_body) (top1_wp μ)
