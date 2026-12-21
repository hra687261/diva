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
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ (r₂ = (x₀ + x₀))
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
    (fun (r₂_v : Value) (μ' : Store) => ∃ (r₂ : Int), r₂_v = .int r₂ ∧ (r₂ = (x₀ + x₀)))
    [(⟨1, "double"⟩, none)] [.value] [] [] true
    (.appS 0 [.init] [(.int (.add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)))])
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₂, hres, h⟩ => .intro x₀ (.intro r₂ (⟨rfl, hres, h⟩)))
  kernel_show ((∃ (r₂ : Int), (Value.int (x₀ + x₀)) = .int r₂ ∧ (r₂ = (x₀ + x₀))))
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
      | [arg0], _, res, _ => ∃ (x₃ : Int) (r₅ : Int), arg0 = .int x₃ ∧ res = .int r₅ ∧ (r₅ = (4 * x₃))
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
    (fun (r₅_v : Value) (μ' : Store) => ∃ (r₅ : Int), r₅_v = .int r₅ ∧ (r₅ = (4 * x₃)))
    [(⟨4, "quad"⟩, none), (⟨1, "double"⟩, some 1)] [.value, .int] [] [] true
    (.and (.appS 3 [.init] [(.int (.var ⟨3, "x"⟩))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.var ⟨3, "x"⟩)), (.int (.tmp 0))]) (.and (.appS 3 [(.tmp 1)] [(.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 1), (.tmp 3)] [(.int (.tmp 0)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, double₁_gives, trivial⟩) trivial
    (fun _ _ ⟨r₅, hres, h⟩ => .intro x₃ (.intro r₅ (⟨rfl, hres, h⟩)))
  kernel_show (((double₁_spec.pre [(Value.int x₃)] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (double₁_spec.post [(Value.int x₃)] (μ) (Value.int t0) (t1)) → ((double₁_spec.pre [(Value.int t0)] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (double₁_spec.post [(Value.int t0)] (t1) (Value.int t2) (t3)) → (∃ (r₅ : Int), (Value.int t2) = .int r₅ ∧ (r₅ = (4 * x₃))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, double₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₄_correct : quad₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₄_fn, double₁_fn]) (.cons (.cons .nil double₁_body) quad₄_body) (by simp)

/-- The contract of `add`. -/
def add₈_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (x₆ : Int) (y₇ : Int), arg0 = .int x₆ ∧ arg1 = .int y₇ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (x₆ : Int) (y₇ : Int) (r₉ : Int), arg0 = .int x₆ ∧ arg1 = .int y₇ ∧ res = .int r₉ ∧ (r₉ = (x₆ + y₇))
      | _, _, _, _ => False }

/-- `let add x y = ...`, with its contract. -/
def add₈_fn : RecFun where
  name := ⟨8, "add"⟩
  recursive := false
  x := ⟨6, "x"⟩
  rest := [⟨7, "y"⟩]
  body := (.binop .add (.var ⟨6, "x"⟩) (.var ⟨7, "y"⟩))
  ρ := [(⟨4, "quad"⟩, quad₄_fn.clos), (⟨1, "double"⟩, double₁_fn.clos)]
  spec := add₈_spec

/-- The result of `add` is an integer. -/
theorem add₈_gives : add₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [add₈_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₈_body : add₈_fn.BodyOk .none [add₈_fn, quad₄_fn, double₁_fn] := by
  intro va0 va1 μ ⟨x₆, y₇, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body_st [⟨6, "x"⟩, ⟨7, "y"⟩] [] [] []
    (fun (r₉_v : Value) (μ' : Store) => ∃ (r₉ : Int), r₉_v = .int r₉ ∧ (r₉ = (x₆ + y₇)))
    [(⟨8, "add"⟩, none), (⟨4, "quad"⟩, none), (⟨1, "double"⟩, none)] [.value, .value, .value] [] [] true
    (.appS 0 [.init] [(.int (.add (.var ⟨6, "x"⟩) (.var ⟨7, "y"⟩)))])
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₉, hres, h⟩ => .intro x₆ (.intro y₇ (.intro r₉ (⟨rfl, rfl, hres, h⟩))))
  kernel_show ((∃ (r₉ : Int), (Value.int (x₆ + y₇)) = .int r₉ ∧ (r₉ = (x₆ + y₇))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₈_correct : add₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add₈_fn, quad₄_fn, double₁_fn]) (.cons (.cons (.cons .nil double₁_body) quad₄_body) add₈_body) (by simp)

/-- The contract of `add3`. -/
def add3₁₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₀ : Int), arg0 = .int x₁₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₀ : Int) (r₁₂ : Int), arg0 = .int x₁₀ ∧ res = .int r₁₂ ∧ (r₁₂ = (x₁₀ + 3))
      | _, _, _, _ => False }

/-- `let add3 x = ...`, with its contract. -/
def add3₁₁_fn : RecFun where
  name := ⟨11, "add3"⟩
  recursive := false
  x := ⟨10, "x"⟩
  body := (.app (.app (.var ⟨8, "add"⟩) (.app (.app (.var ⟨8, "add"⟩) (.var ⟨10, "x"⟩)) (.int 1))) (.int 2))
  ρ := [(⟨8, "add"⟩, add₈_fn.clos), (⟨4, "quad"⟩, quad₄_fn.clos), (⟨1, "double"⟩, double₁_fn.clos)]
  spec := add3₁₁_spec

/-- The result of `add3` is an integer. -/
theorem add3₁₁_gives : add3₁₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [add3₁₁_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `add3`. If the proof fails, write one by hand. -/
theorem add3₁₁_body : add3₁₁_fn.BodyOk .none [add3₁₁_fn, add₈_fn, quad₄_fn, double₁_fn] := by
  intro va μ ⟨x₁₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨10, "x"⟩] [] [] []
    (fun (r₁₂_v : Value) (μ' : Store) => ∃ (r₁₂ : Int), r₁₂_v = .int r₁₂ ∧ (r₁₂ = (x₁₀ + 3)))
    [(⟨11, "add3"⟩, none), (⟨8, "add"⟩, some 2), (⟨4, "quad"⟩, none), (⟨1, "double"⟩, none)] [.value, .int, .value, .value] [] [] true
    (.and (.appS 3 [.init] [(.int (.var ⟨10, "x"⟩)), (.int (.lit 1))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.var ⟨10, "x"⟩)), (.int (.lit 1)), (.int (.tmp 0))]) (.and (.appS 3 [(.tmp 1)] [(.int (.tmp 0)), (.int (.lit 2))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 1), (.tmp 3)] [(.int (.tmp 0)), (.int (.lit 2)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, add₈_gives, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₁₂, hres, h⟩ => .intro x₁₀ (.intro r₁₂ (⟨rfl, hres, h⟩)))
  kernel_show (((add₈_spec.pre [(Value.int x₁₀), (Value.int (1 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (add₈_spec.post [(Value.int x₁₀), (Value.int (1 : Int))] (μ) (Value.int t0) (t1)) → ((add₈_spec.pre [(Value.int t0), (Value.int (2 : Int))] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (add₈_spec.post [(Value.int t0), (Value.int (2 : Int))] (t1) (Value.int t2) (t3)) → (∃ (r₁₂ : Int), (Value.int t2) = .int r₁₂ ∧ (r₁₂ = (x₁₀ + 3))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, add₈_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `add3` meets its contract: every call of `add3` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add3₁₁_correct : add3₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add3₁₁_fn, add₈_fn, quad₄_fn, double₁_fn]) (.cons (.cons (.cons (.cons .nil double₁_body) quad₄_body) add₈_body) add3₁₁_body) (by simp)

/-- The contract of `sum`. -/
def sum₁₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₄ : Int), arg0 = .int n₁₄ ∧ (n₁₄ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₄ : Int) (r₁₅ : Int), arg0 = .int n₁₄ ∧ res = .int r₁₅ ∧ (r₁₅ ≥ n₁₄)
      | _, _, _, _ => False }

/-- `let rec sum n = ...`, with its contract. -/
def sum₁₃_fn : RecFun where
  name := ⟨13, "sum"⟩
  recursive := true
  x := ⟨14, "n"⟩
  body := (.ite (.binop .le (.var ⟨14, "n"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨14, "n"⟩) (.app (.var ⟨13, "sum"⟩) (.binop .sub (.var ⟨14, "n"⟩) (.int 1)))))
  ρ := [(⟨11, "add3"⟩, add3₁₁_fn.clos), (⟨8, "add"⟩, add₈_fn.clos), (⟨4, "quad"⟩, quad₄_fn.clos), (⟨1, "double"⟩, double₁_fn.clos)]
  spec := sum₁₃_spec

/-- The result of `sum` is an integer. -/
theorem sum₁₃_gives : sum₁₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sum₁₃_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₁₃_body : sum₁₃_fn.BodyOk .none [sum₁₃_fn, add3₁₁_fn, add₈_fn, quad₄_fn, double₁_fn] := by
  intro va μ ⟨n₁₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨14, "n"⟩] [] [] []
    (fun (r₁₅_v : Value) (μ' : Store) => ∃ (r₁₅ : Int), r₁₅_v = .int r₁₅ ∧ (r₁₅ ≥ n₁₄))
    [(⟨13, "sum"⟩, some 1), (⟨11, "add3"⟩, none), (⟨8, "add"⟩, none), (⟨4, "quad"⟩, none), (⟨1, "double"⟩, none)] [.int, .value, .value, .value, .value] [] [] true
    (.and (.imp (.not (.le (.var ⟨14, "n"⟩) (.lit 0))) (.appS 1 [.init] [(.int (.sub (.var ⟨14, "n"⟩) (.lit 1)))])) (.forallInt .tt (.forallStore (.imp (.not (.le (.var ⟨14, "n"⟩) (.lit 0))) (.appS 2 [.init, (.tmp 1)] [(.int (.sub (.var ⟨14, "n"⟩) (.lit 1))), (.int (.tmp 0))])) (.forallInt (.and (.imp (.le (.var ⟨14, "n"⟩) (.lit 0)) (.eq (.tmp 2) (.lit 0))) (.imp (.not (.le (.var ⟨14, "n"⟩) (.lit 0))) (.eq (.tmp 2) (.add (.var ⟨14, "n"⟩) (.tmp 0))))) (.forallStore (.and (.imp (.le (.var ⟨14, "n"⟩) (.lit 0)) (.seq (.tmp 3) .init)) (.imp (.not (.le (.var ⟨14, "n"⟩) (.lit 0))) (.seq (.tmp 3) (.tmp 1)))) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨sum₁₃_gives, trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₁₅, hres, h⟩ => .intro n₁₄ (.intro r₁₅ (⟨rfl, hres, h⟩)))
  kernel_show ((((¬ (n₁₄ ≤ (0 : Int))) → (sum₁₃_spec.pre [(Value.int (n₁₄ - (1 : Int)))] (μ))) ∧ (∀ t0 : Int, True → (∀ t1 : Store, ((¬ (n₁₄ ≤ (0 : Int))) → (sum₁₃_spec.post [(Value.int (n₁₄ - (1 : Int)))] (μ) (Value.int t0) (t1))) → (∀ t2 : Int, (((n₁₄ ≤ (0 : Int)) → (t2 = (0 : Int))) ∧ ((¬ (n₁₄ ≤ (0 : Int))) → (t2 = (n₁₄ + t0)))) → (∀ t3 : Store, (((n₁₄ ≤ (0 : Int)) → (t3 = μ)) ∧ ((¬ (n₁₄ ≤ (0 : Int))) → (t3 = t1))) → (∃ (r₁₅ : Int), (Value.int t2) = .int r₁₅ ∧ (r₁₅ ≥ n₁₄))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, sum₁₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₁₃_correct : sum₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₁₃_fn, add3₁₁_fn, add₈_fn, quad₄_fn, double₁_fn]) (.cons (.cons (.cons (.cons (.cons .nil double₁_body) quad₄_body) add₈_body) add3₁₁_body) sum₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(quad (add3 (sum 4)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum₁₃_fn, add3₁₁_fn, add₈_fn, quad₄_fn, double₁_fn] (.app (.var ⟨4, "quad"⟩) (.app (.var ⟨11, "add3"⟩) (.app (.var ⟨13, "sum"⟩) (.int 4)))) (fun _ _ => True) [(⟨13, "sum"⟩, sum₁₃_fn.clos), (⟨11, "add3"⟩, add3₁₁_fn.clos), (⟨8, "add"⟩, add₈_fn.clos), (⟨4, "quad"⟩, quad₄_fn.clos), (⟨1, "double"⟩, double₁_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨13, "sum"⟩, some 1), (⟨11, "add3"⟩, some 1), (⟨8, "add"⟩, none), (⟨4, "quad"⟩, some 1), (⟨1, "double"⟩, none)] [.int, .int, .value, .int, .value] [] []
    (.and (.appS 1 [.init] [(.int (.lit 4))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 4)), (.int (.tmp 0))]) (.and (.appS 3 [(.tmp 1)] [(.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 1), (.tmp 3)] [(.int (.tmp 0)), (.int (.tmp 2))]) (.and (.appS 7 [(.tmp 3)] [(.int (.tmp 2))]) (.forallInt .tt (.forallStore (.appS 8 [(.tmp 3), (.tmp 5)] [(.int (.tmp 2)), (.int (.tmp 4))]) (.appS 0 [(.tmp 5)] []))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨sum₁₃_gives, add3₁₁_gives, trivial, quad₄_gives, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((sum₁₃_spec.pre [(Value.int (4 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (sum₁₃_spec.post [(Value.int (4 : Int))] (μ) (Value.int t0) (t1)) → ((add3₁₁_spec.pre [(Value.int t0)] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (add3₁₁_spec.post [(Value.int t0)] (t1) (Value.int t2) (t3)) → ((quad₄_spec.pre [(Value.int t2)] (t3)) ∧ (∀ t4 : Int, True → (∀ t5 : Store, (quad₄_spec.post [(Value.int t2)] (t3) (Value.int t4) (t5)) → True)))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, sum₁₃_spec, add3₁₁_spec, quad₄_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(quad (add3 (sum 4)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨4, "quad"⟩) (.app (.var ⟨11, "add3"⟩) (.app (.var ⟨13, "sum"⟩) (.int 4)))) (fun _ _ => True) [(⟨13, "sum"⟩, sum₁₃_fn.clos), (⟨11, "add3"⟩, add3₁₁_fn.clos), (⟨8, "add"⟩, add₈_fn.clos), (⟨4, "quad"⟩, quad₄_fn.clos), (⟨1, "double"⟩, double₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₁₃_fn, add3₁₁_fn, add₈_fn, quad₄_fn, double₁_fn]) (.cons (.cons (.cons (.cons (.cons .nil double₁_body) quad₄_body) add₈_body) add3₁₁_body) sum₁₃_body) (top1_wp μ)
