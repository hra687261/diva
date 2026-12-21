import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `mul`. -/
def mul₀_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₁ : Int) (b₂ : Int), arg0 = .int a₁ ∧ arg1 = .int b₂ ∧ (a₁ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₁ : Int) (b₂ : Int) (r₃ : Int), arg0 = .int a₁ ∧ arg1 = .int b₂ ∧ res = .int r₃ ∧ (r₃ ≥ 0)
      | _, _, _, _ => False }

/-- `let rec mul a b = ...`, with its contract. -/
def mul₀_fn : RecFun where
  name := ⟨0, "mul"⟩
  recursive := true
  x := ⟨1, "a"⟩
  rest := [⟨2, "b"⟩]
  body := (.ite (.binop .le (.var ⟨2, "b"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨1, "a"⟩) (.app (.app (.var ⟨0, "mul"⟩) (.var ⟨1, "a"⟩)) (.binop .sub (.var ⟨2, "b"⟩) (.int 1)))))
  ρ := []
  spec := mul₀_spec

/-- The result of `mul` is an integer. -/
theorem mul₀_gives : mul₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [mul₀_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `mul`. If the proof fails, write one by hand. -/
theorem mul₀_body : mul₀_fn.BodyOk .none [mul₀_fn] := by
  intro va0 va1 μ ⟨a₁, b₂, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body_st [⟨1, "a"⟩, ⟨2, "b"⟩] [] [] []
    (fun (r₃_v : Value) (μ' : Store) => ∃ (r₃ : Int), r₃_v = .int r₃ ∧ (r₃ ≥ 0))
    [(⟨0, "mul"⟩, some 2)] [.int] [] [] true
    (.and (.imp (.not (.le (.var ⟨2, "b"⟩) (.lit 0))) (.appS 1 [.init] [(.int (.var ⟨1, "a"⟩)), (.int (.sub (.var ⟨2, "b"⟩) (.lit 1)))])) (.forallInt .tt (.forallStore (.imp (.not (.le (.var ⟨2, "b"⟩) (.lit 0))) (.appS 2 [.init, (.tmp 1)] [(.int (.var ⟨1, "a"⟩)), (.int (.sub (.var ⟨2, "b"⟩) (.lit 1))), (.int (.tmp 0))])) (.forallInt (.and (.imp (.le (.var ⟨2, "b"⟩) (.lit 0)) (.eq (.tmp 2) (.lit 0))) (.imp (.not (.le (.var ⟨2, "b"⟩) (.lit 0))) (.eq (.tmp 2) (.add (.var ⟨1, "a"⟩) (.tmp 0))))) (.forallStore (.and (.imp (.le (.var ⟨2, "b"⟩) (.lit 0)) (.seq (.tmp 3) .init)) (.imp (.not (.le (.var ⟨2, "b"⟩) (.lit 0))) (.seq (.tmp 3) (.tmp 1)))) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨mul₀_gives, trivial⟩) trivial
    (fun _ _ ⟨r₃, hres, h⟩ => .intro a₁ (.intro b₂ (.intro r₃ (⟨rfl, rfl, hres, h⟩))))
  kernel_show ((((¬ (b₂ ≤ (0 : Int))) → (mul₀_spec.pre [(Value.int a₁), (Value.int (b₂ - (1 : Int)))] (μ))) ∧ (∀ t0 : Int, True → (∀ t1 : Store, ((¬ (b₂ ≤ (0 : Int))) → (mul₀_spec.post [(Value.int a₁), (Value.int (b₂ - (1 : Int)))] (μ) (Value.int t0) (t1))) → (∀ t2 : Int, (((b₂ ≤ (0 : Int)) → (t2 = (0 : Int))) ∧ ((¬ (b₂ ≤ (0 : Int))) → (t2 = (a₁ + t0)))) → (∀ t3 : Store, (((b₂ ≤ (0 : Int)) → (t3 = μ)) ∧ ((¬ (b₂ ≤ (0 : Int))) → (t3 = t1))) → (∃ (r₃ : Int), (Value.int t2) = .int r₃ ∧ (r₃ ≥ 0))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, mul₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `mul` meets its contract: every call of `mul` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem mul₀_correct : mul₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [mul₀_fn]) (.cons .nil mul₀_body) (by simp)

/-- The contract of `max`. -/
def max₆_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₄ : Int) (b₅ : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₄ : Int) (b₅ : Int) (r₇ : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ res = .int r₇ ∧ ((r₇ ≥ a₄) ∧ (r₇ ≥ b₅))
      | _, _, _, _ => False }

/-- `let max a b = ...`, with its contract. -/
def max₆_fn : RecFun where
  name := ⟨6, "max"⟩
  recursive := false
  x := ⟨4, "a"⟩
  rest := [⟨5, "b"⟩]
  body := (.ite (.binop .lt (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩))
  ρ := [(⟨0, "mul"⟩, mul₀_fn.clos)]
  spec := max₆_spec

/-- The result of `max` is an integer. -/
theorem max₆_gives : max₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [max₆_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₆_body : max₆_fn.BodyOk .none [max₆_fn, mul₀_fn] := by
  intro va0 va1 μ ⟨a₄, b₅, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body_st [⟨4, "a"⟩, ⟨5, "b"⟩] [] [] []
    (fun (r₇_v : Value) (μ' : Store) => ∃ (r₇ : Int), r₇_v = .int r₇ ∧ ((r₇ ≥ a₄) ∧ (r₇ ≥ b₅)))
    [(⟨6, "max"⟩, none), (⟨0, "mul"⟩, none)] [.value, .value] [] [] true
    (.forallInt (.and (.imp (.lt (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) (.eq (.tmp 0) (.var ⟨5, "b"⟩))) (.imp (.not (.lt (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩))) (.eq (.tmp 0) (.var ⟨4, "a"⟩)))) (.appS 0 [.init] [(.int (.tmp 0))]))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₇, hres, h⟩ => .intro a₄ (.intro b₅ (.intro r₇ (⟨rfl, rfl, hres, h⟩))))
  kernel_show ((∀ t0 : Int, (((a₄ < b₅) → (t0 = b₅)) ∧ ((¬ (a₄ < b₅)) → (t0 = a₄))) → (∃ (r₇ : Int), (Value.int t0) = .int r₇ ∧ ((r₇ ≥ a₄) ∧ (r₇ ≥ b₅)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₆_correct : max₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₆_fn, mul₀_fn]) (.cons (.cons .nil mul₀_body) max₆_body) (by simp)

/-- The contract of `max3`. -/
def max3₁₁_spec : FunSpec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (a₈ : Int) (b₉ : Int) (c₁₀ : Int), arg0 = .int a₈ ∧ arg1 = .int b₉ ∧ arg2 = .int c₁₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (a₈ : Int) (b₉ : Int) (c₁₀ : Int) (r₁₂ : Int), arg0 = .int a₈ ∧ arg1 = .int b₉ ∧ arg2 = .int c₁₀ ∧ res = .int r₁₂ ∧ ((r₁₂ ≥ a₈) ∧ ((r₁₂ ≥ b₉) ∧ (r₁₂ ≥ c₁₀)))
      | _, _, _, _ => False }

/-- `let max3 a b c = ...`, with its contract. -/
def max3₁₁_fn : RecFun where
  name := ⟨11, "max3"⟩
  recursive := false
  x := ⟨8, "a"⟩
  rest := [⟨9, "b"⟩, ⟨10, "c"⟩]
  body := (.app (.app (.var ⟨6, "max"⟩) (.app (.app (.var ⟨6, "max"⟩) (.var ⟨8, "a"⟩)) (.var ⟨9, "b"⟩))) (.var ⟨10, "c"⟩))
  ρ := [(⟨6, "max"⟩, max₆_fn.clos), (⟨0, "mul"⟩, mul₀_fn.clos)]
  spec := max3₁₁_spec

/-- The result of `max3` is an integer. -/
theorem max3₁₁_gives : max3₁₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [max3₁₁_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `max3`. If the proof fails, write one by hand. -/
theorem max3₁₁_body : max3₁₁_fn.BodyOk .none [max3₁₁_fn, max₆_fn, mul₀_fn] := by
  intro va0 va1 va2 μ ⟨a₈, b₉, c₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body_st [⟨8, "a"⟩, ⟨9, "b"⟩, ⟨10, "c"⟩] [] [] []
    (fun (r₁₂_v : Value) (μ' : Store) => ∃ (r₁₂ : Int), r₁₂_v = .int r₁₂ ∧ ((r₁₂ ≥ a₈) ∧ ((r₁₂ ≥ b₉) ∧ (r₁₂ ≥ c₁₀))))
    [(⟨11, "max3"⟩, none), (⟨6, "max"⟩, some 2), (⟨0, "mul"⟩, none)] [.value, .int, .value] [] [] true
    (.and (.appS 3 [.init] [(.int (.var ⟨8, "a"⟩)), (.int (.var ⟨9, "b"⟩))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.var ⟨8, "a"⟩)), (.int (.var ⟨9, "b"⟩)), (.int (.tmp 0))]) (.and (.appS 3 [(.tmp 1)] [(.int (.tmp 0)), (.int (.var ⟨10, "c"⟩))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 1), (.tmp 3)] [(.int (.tmp 0)), (.int (.var ⟨10, "c"⟩)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨trivial, max₆_gives, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₁₂, hres, h⟩ => .intro a₈ (.intro b₉ (.intro c₁₀ (.intro r₁₂ (⟨rfl, rfl, rfl, hres, h⟩)))))
  kernel_show (((max₆_spec.pre [(Value.int a₈), (Value.int b₉)] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (max₆_spec.post [(Value.int a₈), (Value.int b₉)] (μ) (Value.int t0) (t1)) → ((max₆_spec.pre [(Value.int t0), (Value.int c₁₀)] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (max₆_spec.post [(Value.int t0), (Value.int c₁₀)] (t1) (Value.int t2) (t3)) → (∃ (r₁₂ : Int), (Value.int t2) = .int r₁₂ ∧ ((r₁₂ ≥ a₈) ∧ ((r₁₂ ≥ b₉) ∧ (r₁₂ ≥ c₁₀)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, max₆_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `max3` meets its contract: every call of `max3` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max3₁₁_correct : max3₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max3₁₁_fn, max₆_fn, mul₀_fn]) (.cons (.cons (.cons .nil mul₀_body) max₆_body) max3₁₁_body) (by simp)

/-- The contract of `area`. -/
def area₁₅_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (w₁₃ : Int) (h₁₄ : Int), arg0 = .int w₁₃ ∧ arg1 = .int h₁₄ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (w₁₃ : Int) (h₁₄ : Int) (r₁₆ : Int), arg0 = .int w₁₃ ∧ arg1 = .int h₁₄ ∧ res = .int r₁₆ ∧ (r₁₆ ≥ 0)
      | _, _, _, _ => False }

/-- `let area w h = ...`, with its contract. -/
def area₁₅_fn : RecFun where
  name := ⟨15, "area"⟩
  recursive := false
  x := ⟨13, "w"⟩
  rest := [⟨14, "h"⟩]
  body := (.app (.app (.var ⟨0, "mul"⟩) (.app (.app (.var ⟨6, "max"⟩) (.var ⟨13, "w"⟩)) (.int 0))) (.var ⟨14, "h"⟩))
  ρ := [(⟨11, "max3"⟩, max3₁₁_fn.clos), (⟨6, "max"⟩, max₆_fn.clos), (⟨0, "mul"⟩, mul₀_fn.clos)]
  spec := area₁₅_spec

/-- The result of `area` is an integer. -/
theorem area₁₅_gives : area₁₅_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [area₁₅_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `area`. If the proof fails, write one by hand. -/
theorem area₁₅_body : area₁₅_fn.BodyOk .none [area₁₅_fn, max3₁₁_fn, max₆_fn, mul₀_fn] := by
  intro va0 va1 μ ⟨w₁₃, h₁₄, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body_st [⟨13, "w"⟩, ⟨14, "h"⟩] [] [] []
    (fun (r₁₆_v : Value) (μ' : Store) => ∃ (r₁₆ : Int), r₁₆_v = .int r₁₆ ∧ (r₁₆ ≥ 0))
    [(⟨15, "area"⟩, none), (⟨11, "max3"⟩, none), (⟨6, "max"⟩, some 2), (⟨0, "mul"⟩, some 2)] [.value, .value, .int, .int] [] [] true
    (.and (.appS 5 [.init] [(.int (.var ⟨13, "w"⟩)), (.int (.lit 0))]) (.forallInt .tt (.forallStore (.appS 6 [.init, (.tmp 1)] [(.int (.var ⟨13, "w"⟩)), (.int (.lit 0)), (.int (.tmp 0))]) (.and (.appS 7 [(.tmp 1)] [(.int (.tmp 0)), (.int (.var ⟨14, "h"⟩))]) (.forallInt .tt (.forallStore (.appS 8 [(.tmp 1), (.tmp 3)] [(.int (.tmp 0)), (.int (.var ⟨14, "h"⟩)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, trivial, max₆_gives, mul₀_gives, trivial⟩) trivial
    (fun _ _ ⟨r₁₆, hres, h⟩ => .intro w₁₃ (.intro h₁₄ (.intro r₁₆ (⟨rfl, rfl, hres, h⟩))))
  kernel_show (((max₆_spec.pre [(Value.int w₁₃), (Value.int (0 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (max₆_spec.post [(Value.int w₁₃), (Value.int (0 : Int))] (μ) (Value.int t0) (t1)) → ((mul₀_spec.pre [(Value.int t0), (Value.int h₁₄)] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (mul₀_spec.post [(Value.int t0), (Value.int h₁₄)] (t1) (Value.int t2) (t3)) → (∃ (r₁₆ : Int), (Value.int t2) = .int r₁₆ ∧ (r₁₆ ≥ 0)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, max₆_spec, mul₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `area` meets its contract: every call of `area` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem area₁₅_correct : area₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [area₁₅_fn, max3₁₁_fn, max₆_fn, mul₀_fn]) (.cons (.cons (.cons (.cons .nil mul₀_body) max₆_body) max3₁₁_body) area₁₅_body) (by simp)

/-- The proof obligation of the top-level expression `((area (((max3 1) 5) 2)) 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [area₁₅_fn, max3₁₁_fn, max₆_fn, mul₀_fn] (.app (.app (.var ⟨15, "area"⟩) (.app (.app (.app (.var ⟨11, "max3"⟩) (.int 1)) (.int 5)) (.int 2))) (.int 3)) (fun _ _ => True) [(⟨15, "area"⟩, area₁₅_fn.clos), (⟨11, "max3"⟩, max3₁₁_fn.clos), (⟨6, "max"⟩, max₆_fn.clos), (⟨0, "mul"⟩, mul₀_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨15, "area"⟩, some 2), (⟨11, "max3"⟩, some 3), (⟨6, "max"⟩, none), (⟨0, "mul"⟩, none)] [.int, .int, .value, .value] [] []
    (.and (.appS 3 [.init] [(.int (.lit 1)), (.int (.lit 5)), (.int (.lit 2))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.lit 1)), (.int (.lit 5)), (.int (.lit 2)), (.int (.tmp 0))]) (.and (.appS 1 [(.tmp 1)] [(.int (.tmp 0)), (.int (.lit 3))]) (.forallInt .tt (.forallStore (.appS 2 [(.tmp 1), (.tmp 3)] [(.int (.tmp 0)), (.int (.lit 3)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨area₁₅_gives, max3₁₁_gives, trivial, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((max3₁₁_spec.pre [(Value.int (1 : Int)), (Value.int (5 : Int)), (Value.int (2 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (max3₁₁_spec.post [(Value.int (1 : Int)), (Value.int (5 : Int)), (Value.int (2 : Int))] (μ) (Value.int t0) (t1)) → ((area₁₅_spec.pre [(Value.int t0), (Value.int (3 : Int))] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (area₁₅_spec.post [(Value.int t0), (Value.int (3 : Int))] (t1) (Value.int t2) (t3)) → True))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, area₁₅_spec, max3₁₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `((area (((max3 1) 5) 2)) 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨15, "area"⟩) (.app (.app (.app (.var ⟨11, "max3"⟩) (.int 1)) (.int 5)) (.int 2))) (.int 3)) (fun _ _ => True) [(⟨15, "area"⟩, area₁₅_fn.clos), (⟨11, "max3"⟩, max3₁₁_fn.clos), (⟨6, "max"⟩, max₆_fn.clos), (⟨0, "mul"⟩, mul₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [area₁₅_fn, max3₁₁_fn, max₆_fn, mul₀_fn]) (.cons (.cons (.cons (.cons .nil mul₀_body) max₆_body) max3₁₁_body) area₁₅_body) (top1_wp μ)
