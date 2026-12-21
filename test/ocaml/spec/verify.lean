import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `double`. -/
def double₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ ≤ 2000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₃ : Int), arg0 = .int x₀ ∧ res = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + x₀))
      | _, _, _, _ => False }

/-- `let double x = ...`, with its contract. -/
def double₂_fn : RecFun where
  name := ⟨2, "double"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := double₂_spec

/-- The result of `double` is an integer. -/
theorem double₂_gives : double₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [double₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₂_body : double₂_fn.BodyOk .none [double₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun (r₃_v : Value) (μ' : Store) => ∃ (r₃ : Int), r₃_v = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + x₀)))
    [(⟨2, "double"⟩, none)] [.value] [] [] true
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.appS 0 [.init] [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₃, hres, h⟩ => .intro x₀ (.intro r₃ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ + x₀)) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ (∃ (r₃ : Int), (Value.int t0) = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + x₀))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₂_correct : double₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₂_fn]) (.cons .nil double₂_body) (by simp)

/-- The contract of `quad`. -/
def quad₅_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₄ : Int), arg0 = .int x₄ ∧ ((-4611686018427387904) ≤ x₄) ∧ (x₄ ≤ 4611686018427387903) ∧ ((0 ≤ x₄) ∧ (x₄ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₄ : Int) (r₆ : Int), arg0 = .int x₄ ∧ res = .int r₆ ∧ ((-4611686018427387904) ≤ r₆) ∧ (r₆ ≤ 4611686018427387903) ∧ (r₆ ≥ 0)
      | _, _, _, _ => False }

/-- `let quad x = ...`, with its contract. -/
def quad₅_fn : RecFun where
  name := ⟨5, "quad"⟩
  recursive := false
  x := ⟨4, "x"⟩
  body := (.app (.var ⟨2, "double"⟩) (.app (.var ⟨2, "double"⟩) (.var ⟨4, "x"⟩)))
  ρ := [(⟨2, "double"⟩, double₂_fn.clos)]
  spec := quad₅_spec

/-- The result of `quad` is an integer. -/
theorem quad₅_gives : quad₅_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [quad₅_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₅_body : quad₅_fn.BodyOk .none [quad₅_fn, double₂_fn] := by
  intro va μ ⟨x₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨4, "x"⟩] [] [] []
    (fun (r₆_v : Value) (μ' : Store) => ∃ (r₆ : Int), r₆_v = .int r₆ ∧ ((-4611686018427387904) ≤ r₆) ∧ (r₆ ≤ 4611686018427387903) ∧ (r₆ ≥ 0))
    [(⟨5, "quad"⟩, none), (⟨2, "double"⟩, some 1)] [.value, .int] [] [] true
    (.and (.appS 3 [.init] [(.int (.var ⟨4, "x"⟩))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.var ⟨4, "x"⟩)), (.int (.tmp 0))]) (.and (.appS 3 [(.tmp 1)] [(.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 1), (.tmp 3)] [(.int (.tmp 0)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, double₂_gives, trivial⟩) trivial
    (fun _ _ ⟨r₆, hres, h⟩ => .intro x₄ (.intro r₆ (⟨rfl, hres, h⟩)))
  kernel_show (((double₂_spec.pre [(Value.int x₄)] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (double₂_spec.post [(Value.int x₄)] (μ) (Value.int t0) (t1)) → ((double₂_spec.pre [(Value.int t0)] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (double₂_spec.post [(Value.int t0)] (t1) (Value.int t2) (t3)) → (∃ (r₆ : Int), (Value.int t2) = .int r₆ ∧ ((-4611686018427387904) ≤ r₆) ∧ (r₆ ≤ 4611686018427387903) ∧ (r₆ ≥ 0)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, double₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₅_correct : quad₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₅_fn, double₂_fn]) (.cons (.cons .nil double₂_body) quad₅_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (quad 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [quad₅_fn, double₂_fn] (.letin ⟨7, "_"⟩ (.app (.var ⟨5, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨5, "quad"⟩, quad₅_fn.clos), (⟨2, "double"⟩, double₂_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨5, "quad"⟩, some 1), (⟨2, "double"⟩, none)] [.int, .value] [] []
    (.and (.appS 1 [.init] [(.int (.lit 3))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 3)), (.int (.tmp 0))]) (.forallInt (.eq (.tmp 2) (.tmp 0)) (.appS 0 [(.tmp 1)] [])))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨quad₅_gives, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((quad₅_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (quad₅_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → True))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, quad₅_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (quad 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨7, "_"⟩ (.app (.var ⟨5, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨5, "quad"⟩, quad₅_fn.clos), (⟨2, "double"⟩, double₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [quad₅_fn, double₂_fn]) (.cons (.cons .nil double₂_body) quad₅_body) (top1_wp μ)
