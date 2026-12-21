import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `dec`. -/
def dec₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ (n₀ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) (result₃ : Int), arg0 = .int n₀ ∧ res = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (n₀ - 1))
      | _, _, _, _ => False }

/-- `let dec n = ...`, with its contract. -/
def dec₂_fn : RecFun where
  name := ⟨2, "dec"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨0, "n"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := dec₂_spec

/-- The result of `dec` is an integer. -/
theorem dec₂_gives : dec₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [dec₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₂_body : dec₂_fn.BodyOk .none [dec₂_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "n"⟩] [] [] []
    (fun (result₃_v : Value) (μ' : Store) => ∃ (result₃ : Int), result₃_v = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (n₀ - 1)))
    [(⟨2, "dec"⟩, none)] [.value] [] [] true
    (.forallInt (.eq (.tmp 0) (.sub (.var ⟨0, "n"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.appS 0 [.init] [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₃, hres, h⟩ => .intro n₀ (.intro result₃ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (n₀ - (1 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (result₃ : Int), (Value.int t0) = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (n₀ - 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₂_correct : dec₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₂_fn]) (.cons .nil dec₂_body) (by simp)

/-- The functions of `let rec even and odd`: the name, the parameter and the
    body of each one. -/
def even₄_group : Group := [
  (⟨4, "even"⟩, ⟨6, "n"⟩, (.ite (.binop .eq (.var ⟨6, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨5, "odd"⟩) (.app (.var ⟨2, "dec"⟩) (.var ⟨6, "n"⟩))))),
  (⟨5, "odd"⟩, ⟨8, "n"⟩, (.ite (.binop .eq (.var ⟨8, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨4, "even"⟩) (.app (.var ⟨2, "dec"⟩) (.var ⟨8, "n"⟩)))))]

/-- The contract of `even`. -/
def even₄_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₆ : Int), arg0 = .int n₆ ∧ (isSInt32 n₆) ∧ (n₆ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₆ : Int) (result₇ : Int), arg0 = .int n₆ ∧ res = .int result₇ ∧ (isSInt32 result₇)
      | _, _, _, _ => False }

/-- `let rec even n = ...`, with its contract. -/
def even₄_fn : RecFun where
  name := ⟨4, "even"⟩
  recursive := true
  x := ⟨6, "n"⟩
  body := (.ite (.binop .eq (.var ⟨6, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨5, "odd"⟩) (.app (.var ⟨2, "dec"⟩) (.var ⟨6, "n"⟩))))
  ρ := [(⟨2, "dec"⟩, dec₂_fn.clos)]
  spec := even₄_spec
  group := even₄_group

/-- The result of `even` is an integer. -/
theorem even₄_gives : even₄_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [even₄_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract of `odd`. -/
def odd₅_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ (isSInt32 n₈) ∧ (n₈ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) (result₉ : Int), arg0 = .int n₈ ∧ res = .int result₉ ∧ (isSInt32 result₉)
      | _, _, _, _ => False }

/-- `let rec odd n = ...`, with its contract. -/
def odd₅_fn : RecFun where
  name := ⟨5, "odd"⟩
  recursive := true
  x := ⟨8, "n"⟩
  body := (.ite (.binop .eq (.var ⟨8, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨4, "even"⟩) (.app (.var ⟨2, "dec"⟩) (.var ⟨8, "n"⟩))))
  ρ := [(⟨2, "dec"⟩, dec₂_fn.clos)]
  spec := odd₅_spec
  group := even₄_group

/-- The result of `odd` is an integer. -/
theorem odd₅_gives : odd₅_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [odd₅_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `even`. If the proof fails, write one by hand. -/
theorem even₄_body : even₄_fn.BodyOk .none [even₄_fn, odd₅_fn, dec₂_fn] := by
  intro va μ ⟨n₆, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨6, "n"⟩] [] [] []
    (fun (result₇_v : Value) (μ' : Store) => ∃ (result₇ : Int), result₇_v = .int result₇ ∧ (isSInt32 result₇))
    [(⟨4, "even"⟩, none), (⟨5, "odd"⟩, some 1), (⟨2, "dec"⟩, some 1)] [.value, .int, .int] [] [] true
    (.and (.imp (.not (.eq (.var ⟨6, "n"⟩) (.lit 0))) (.appS 5 [.init] [(.int (.var ⟨6, "n"⟩))])) (.forallInt .tt (.forallStore (.imp (.not (.eq (.var ⟨6, "n"⟩) (.lit 0))) (.appS 6 [.init, (.tmp 1)] [(.int (.var ⟨6, "n"⟩)), (.int (.tmp 0))])) (.and (.imp (.not (.eq (.var ⟨6, "n"⟩) (.lit 0))) (.appS 3 [(.tmp 1)] [(.int (.tmp 0))])) (.forallInt .tt (.forallStore (.imp (.not (.eq (.var ⟨6, "n"⟩) (.lit 0))) (.appS 4 [(.tmp 1), (.tmp 3)] [(.int (.tmp 0)), (.int (.tmp 2))])) (.forallInt (.and (.imp (.eq (.var ⟨6, "n"⟩) (.lit 0)) (.eq (.tmp 4) (.lit 1))) (.imp (.not (.eq (.var ⟨6, "n"⟩) (.lit 0))) (.eq (.tmp 4) (.tmp 2)))) (.forallStore (.and (.imp (.eq (.var ⟨6, "n"⟩) (.lit 0)) (.seq (.tmp 5) .init)) (.imp (.not (.eq (.var ⟨6, "n"⟩) (.lit 0))) (.seq (.tmp 5) (.tmp 3)))) (.appS 0 [(.tmp 5)] [(.int (.tmp 4))])))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, odd₅_gives, dec₂_gives, trivial⟩) trivial
    (fun _ _ ⟨result₇, hres, h⟩ => .intro n₆ (.intro result₇ (⟨rfl, hres, h⟩)))
  kernel_show ((((¬ (n₆ = (0 : Int))) → (dec₂_spec.pre [(Value.int n₆)] (μ))) ∧ (∀ t0 : Int, True → (∀ t1 : Store, ((¬ (n₆ = (0 : Int))) → (dec₂_spec.post [(Value.int n₆)] (μ) (Value.int t0) (t1))) → (((¬ (n₆ = (0 : Int))) → (odd₅_spec.pre [(Value.int t0)] (t1))) ∧ (∀ t2 : Int, True → (∀ t3 : Store, ((¬ (n₆ = (0 : Int))) → (odd₅_spec.post [(Value.int t0)] (t1) (Value.int t2) (t3))) → (∀ t4 : Int, (((n₆ = (0 : Int)) → (t4 = (1 : Int))) ∧ ((¬ (n₆ = (0 : Int))) → (t4 = t2))) → (∀ t5 : Store, (((n₆ = (0 : Int)) → (t5 = μ)) ∧ ((¬ (n₆ = (0 : Int))) → (t5 = t3))) → (∃ (result₇ : Int), (Value.int t4) = .int result₇ ∧ (isSInt32 result₇)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, odd₅_spec, dec₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `odd`. If the proof fails, write one by hand. -/
theorem odd₅_body : odd₅_fn.BodyOk .none [even₄_fn, odd₅_fn, dec₂_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨8, "n"⟩] [] [] []
    (fun (result₉_v : Value) (μ' : Store) => ∃ (result₉ : Int), result₉_v = .int result₉ ∧ (isSInt32 result₉))
    [(⟨4, "even"⟩, some 1), (⟨5, "odd"⟩, none), (⟨2, "dec"⟩, some 1)] [.int, .value, .int] [] [] true
    (.and (.imp (.not (.eq (.var ⟨8, "n"⟩) (.lit 0))) (.appS 5 [.init] [(.int (.var ⟨8, "n"⟩))])) (.forallInt .tt (.forallStore (.imp (.not (.eq (.var ⟨8, "n"⟩) (.lit 0))) (.appS 6 [.init, (.tmp 1)] [(.int (.var ⟨8, "n"⟩)), (.int (.tmp 0))])) (.and (.imp (.not (.eq (.var ⟨8, "n"⟩) (.lit 0))) (.appS 1 [(.tmp 1)] [(.int (.tmp 0))])) (.forallInt .tt (.forallStore (.imp (.not (.eq (.var ⟨8, "n"⟩) (.lit 0))) (.appS 2 [(.tmp 1), (.tmp 3)] [(.int (.tmp 0)), (.int (.tmp 2))])) (.forallInt (.and (.imp (.eq (.var ⟨8, "n"⟩) (.lit 0)) (.eq (.tmp 4) (.lit 0))) (.imp (.not (.eq (.var ⟨8, "n"⟩) (.lit 0))) (.eq (.tmp 4) (.tmp 2)))) (.forallStore (.and (.imp (.eq (.var ⟨8, "n"⟩) (.lit 0)) (.seq (.tmp 5) .init)) (.imp (.not (.eq (.var ⟨8, "n"⟩) (.lit 0))) (.seq (.tmp 5) (.tmp 3)))) (.appS 0 [(.tmp 5)] [(.int (.tmp 4))])))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨even₄_gives, trivial, dec₂_gives, trivial⟩) trivial
    (fun _ _ ⟨result₉, hres, h⟩ => .intro n₈ (.intro result₉ (⟨rfl, hres, h⟩)))
  kernel_show ((((¬ (n₈ = (0 : Int))) → (dec₂_spec.pre [(Value.int n₈)] (μ))) ∧ (∀ t0 : Int, True → (∀ t1 : Store, ((¬ (n₈ = (0 : Int))) → (dec₂_spec.post [(Value.int n₈)] (μ) (Value.int t0) (t1))) → (((¬ (n₈ = (0 : Int))) → (even₄_spec.pre [(Value.int t0)] (t1))) ∧ (∀ t2 : Int, True → (∀ t3 : Store, ((¬ (n₈ = (0 : Int))) → (even₄_spec.post [(Value.int t0)] (t1) (Value.int t2) (t3))) → (∀ t4 : Int, (((n₈ = (0 : Int)) → (t4 = (0 : Int))) ∧ ((¬ (n₈ = (0 : Int))) → (t4 = t2))) → (∀ t5 : Store, (((n₈ = (0 : Int)) → (t5 = μ)) ∧ ((¬ (n₈ = (0 : Int))) → (t5 = t3))) → (∃ (result₉ : Int), (Value.int t4) = .int result₉ ∧ (isSInt32 result₉)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, even₄_spec, dec₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `even` meets its contract: every call of `even` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem even₄_correct : even₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₄_fn, odd₅_fn, dec₂_fn]) (.group [even₄_fn, odd₅_fn] [dec₂_fn] (.cons .nil dec₂_body) ⟨even₄_body, odd₅_body, trivial⟩) (by simp)

/-- `odd` meets its contract: every call of `odd` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem odd₅_correct : odd₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₄_fn, odd₅_fn, dec₂_fn]) (.group [even₄_fn, odd₅_fn] [dec₂_fn] (.cons .nil dec₂_body) ⟨even₄_body, odd₅_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(even 4)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [even₄_fn, odd₅_fn, dec₂_fn] (.app (.var ⟨4, "even"⟩) (.int 4)) (fun _ _ => True) [(⟨4, "even"⟩, even₄_fn.clos), (⟨5, "odd"⟩, odd₅_fn.clos), (⟨2, "dec"⟩, dec₂_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨4, "even"⟩, some 1), (⟨5, "odd"⟩, none), (⟨2, "dec"⟩, none)] [.int, .value, .value] [] []
    (.and (.appS 1 [.init] [(.int (.lit 4))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 4)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨even₄_gives, trivial, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((even₄_spec.pre [(Value.int (4 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (even₄_spec.post [(Value.int (4 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, even₄_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(even 4)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨4, "even"⟩) (.int 4)) (fun _ _ => True) [(⟨4, "even"⟩, even₄_fn.clos), (⟨5, "odd"⟩, odd₅_fn.clos), (⟨2, "dec"⟩, dec₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [even₄_fn, odd₅_fn, dec₂_fn]) (.group [even₄_fn, odd₅_fn] [dec₂_fn] (.cons .nil dec₂_body) ⟨even₄_body, odd₅_body, trivial⟩) (top1_wp μ)
