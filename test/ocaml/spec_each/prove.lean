import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `inc`. -/
def inc₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₃ : Int), arg0 = .int x₀ ∧ res = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + 1))
      | _, _, _, _ => False }

/-- `let inc x = ...`, with its contract. -/
def inc₂_fn : RecFun where
  name := ⟨2, "inc"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := inc₂_spec

/-- The result of `inc` is an integer. -/
theorem inc₂_gives : inc₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [inc₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `inc`. If the proof fails, write one by hand. -/
theorem inc₂_body : inc₂_fn.BodyOk .none [inc₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun (r₃_v : Value) (μ' : Store) => ∃ (r₃ : Int), r₃_v = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + 1)))
    [(⟨2, "inc"⟩, none)] [.value] [] [] true
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.lit 1))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.appS 0 [.init] [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₃, hres, h⟩ => .intro x₀ (.intro r₃ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ + (1 : Int))) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ (∃ (r₃ : Int), (Value.int t0) = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `inc` meets its contract: every call of `inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inc₂_correct : inc₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inc₂_fn]) (.cons .nil inc₂_body) (by simp)

/-- The contract of `double`. -/
def double₆_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₄ : Int), arg0 = .int x₄ ∧ ((-4611686018427387904) ≤ x₄) ∧ (x₄ ≤ 4611686018427387903)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₄ : Int) (result : Int), arg0 = .int x₄ ∧ res = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- `let double x = ...`, without a contract: it gets the empty contract. Its proof
    says that `double` doesn't fail on integers. -/
def double₆_fn : RecFun where
  name := ⟨6, "double"⟩
  recursive := false
  x := ⟨4, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨4, "x"⟩) (.var ⟨4, "x"⟩)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨2, "inc"⟩, inc₂_fn.clos)]
  spec := double₆_spec

/-- The result of `double` is an integer. -/
theorem double₆_gives : double₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [double₆_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₆_body : double₆_fn.BodyOk .none [double₆_fn, inc₂_fn] := by
  intro va μ ⟨x₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨4, "x"⟩] [] [] []
    (fun (result_v : Value) (μ' : Store) => ∃ (result : Int), result_v = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903))
    [(⟨6, "double"⟩, none), (⟨2, "inc"⟩, none)] [.value, .value] [] [] true
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨4, "x"⟩) (.var ⟨4, "x"⟩))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.appS 0 [.init] [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result, hres, h⟩ => .intro x₄ (.intro result (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₄ + x₄)) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ (∃ (result : Int), (Value.int t0) = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₆_correct : double₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₆_fn, inc₂_fn]) (.cons (.cons .nil inc₂_body) double₆_body) (by simp)

/-- The contract of `quad`. -/
def quad₈_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ ((-4611686018427387904) ≤ x₇) ∧ (x₇ ≤ 4611686018427387903) ∧ ((0 ≤ x₇) ∧ (x₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (r₉ : Int), arg0 = .int x₇ ∧ res = .int r₉ ∧ ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ ≥ 4)
      | _, _, _, _ => False }

/-- `let quad x = ...`, with its contract. -/
def quad₈_fn : RecFun where
  name := ⟨8, "quad"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.app (.var ⟨6, "double"⟩) (.app (.var ⟨6, "double"⟩) (.app (.var ⟨2, "inc"⟩) (.var ⟨7, "x"⟩))))
  ρ := [(⟨6, "double"⟩, double₆_fn.clos), (⟨2, "inc"⟩, inc₂_fn.clos)]
  spec := quad₈_spec

/-- The result of `quad` is an integer. -/
theorem quad₈_gives : quad₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [quad₈_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₈_body : quad₈_fn.BodyOk .none [quad₈_fn, double₆_fn, inc₂_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨7, "x"⟩] [] [] []
    (fun (r₉_v : Value) (μ' : Store) => ∃ (r₉ : Int), r₉_v = .int r₉ ∧ ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ ≥ 4))
    [(⟨8, "quad"⟩, none), (⟨6, "double"⟩, some 1), (⟨2, "inc"⟩, some 1)] [.value, .int, .int] [] [] true
    (.and (.appS 5 [.init] [(.int (.var ⟨7, "x"⟩))]) (.forallInt .tt (.forallStore (.appS 6 [.init, (.tmp 1)] [(.int (.var ⟨7, "x"⟩)), (.int (.tmp 0))]) (.and (.appS 3 [(.tmp 1)] [(.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 1), (.tmp 3)] [(.int (.tmp 0)), (.int (.tmp 2))]) (.and (.appS 3 [(.tmp 3)] [(.int (.tmp 2))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 3), (.tmp 5)] [(.int (.tmp 2)), (.int (.tmp 4))]) (.appS 0 [(.tmp 5)] [(.int (.tmp 4))]))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, double₆_gives, inc₂_gives, trivial⟩) trivial
    (fun _ _ ⟨r₉, hres, h⟩ => .intro x₇ (.intro r₉ (⟨rfl, hres, h⟩)))
  kernel_show (((inc₂_spec.pre [(Value.int x₇)] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (inc₂_spec.post [(Value.int x₇)] (μ) (Value.int t0) (t1)) → ((double₆_spec.pre [(Value.int t0)] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (double₆_spec.post [(Value.int t0)] (t1) (Value.int t2) (t3)) → ((double₆_spec.pre [(Value.int t2)] (t3)) ∧ (∀ t4 : Int, True → (∀ t5 : Store, (double₆_spec.post [(Value.int t2)] (t3) (Value.int t4) (t5)) → (∃ (r₉ : Int), (Value.int t4) = .int r₉ ∧ ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ ≥ 4))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, double₆_spec, inc₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₈_correct : quad₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₈_fn, double₆_fn, inc₂_fn]) (.cons (.cons (.cons .nil inc₂_body) double₆_body) quad₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (quad 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [quad₈_fn, double₆_fn, inc₂_fn] (.letin ⟨10, "_"⟩ (.app (.var ⟨8, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨8, "quad"⟩, quad₈_fn.clos), (⟨6, "double"⟩, double₆_fn.clos), (⟨2, "inc"⟩, inc₂_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨8, "quad"⟩, some 1), (⟨6, "double"⟩, none), (⟨2, "inc"⟩, none)] [.int, .value, .value] [] []
    (.and (.appS 1 [.init] [(.int (.lit 3))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 3)), (.int (.tmp 0))]) (.forallInt (.eq (.tmp 2) (.tmp 0)) (.appS 0 [(.tmp 1)] [])))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨quad₈_gives, trivial, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((quad₈_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (quad₈_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → True))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, quad₈_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (quad 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨10, "_"⟩ (.app (.var ⟨8, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨8, "quad"⟩, quad₈_fn.clos), (⟨6, "double"⟩, double₆_fn.clos), (⟨2, "inc"⟩, inc₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [quad₈_fn, double₆_fn, inc₂_fn]) (.cons (.cons (.cons .nil inc₂_body) double₆_body) quad₈_body) (top1_wp μ)
