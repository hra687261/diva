import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec ping and pong`: the name, the parameter and the
    body of each one. -/
def ping₀_group : Group := [
  (⟨0, "ping"⟩, ⟨2, "n"⟩, (.ite (.binop .le (.var ⟨2, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 1) (.app (.var ⟨1, "pong"⟩) (.binop .sub (.var ⟨2, "n"⟩) (.int 1)))))),
  (⟨1, "pong"⟩, ⟨4, "n"⟩, (.ite (.binop .le (.var ⟨4, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 2) (.app (.var ⟨0, "ping"⟩) (.binop .sub (.var ⟨4, "n"⟩) (.int 1))))))]

/-- The contract of `ping`. -/
def ping₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₂ : Int), arg0 = .int n₂ ∧ (n₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂ : Int) (r₃ : Int), arg0 = .int n₂ ∧ res = .int r₃ ∧ (r₃ ≥ 0) ∧ (r₃ ≤ (2 * n₂))
      | _, _, _, _ => False }

/-- `let rec ping n = ...`, with its contract. -/
def ping₀_fn : RecFun where
  name := ⟨0, "ping"⟩
  recursive := true
  x := ⟨2, "n"⟩
  body := (.ite (.binop .le (.var ⟨2, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 1) (.app (.var ⟨1, "pong"⟩) (.binop .sub (.var ⟨2, "n"⟩) (.int 1)))))
  ρ := []
  spec := ping₀_spec
  group := ping₀_group

/-- The result of `ping` is an integer. -/
theorem ping₀_gives : ping₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [ping₀_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract of `pong`. -/
def pong₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₄ : Int), arg0 = .int n₄ ∧ (n₄ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₄ : Int) (r₅ : Int), arg0 = .int n₄ ∧ res = .int r₅ ∧ (r₅ ≥ 0) ∧ (r₅ ≤ (2 * n₄))
      | _, _, _, _ => False }

/-- `let rec pong n = ...`, with its contract. -/
def pong₁_fn : RecFun where
  name := ⟨1, "pong"⟩
  recursive := true
  x := ⟨4, "n"⟩
  body := (.ite (.binop .le (.var ⟨4, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 2) (.app (.var ⟨0, "ping"⟩) (.binop .sub (.var ⟨4, "n"⟩) (.int 1)))))
  ρ := []
  spec := pong₁_spec
  group := ping₀_group

/-- The result of `pong` is an integer. -/
theorem pong₁_gives : pong₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [pong₁_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `ping`. If the proof fails, write one by hand. -/
theorem ping₀_body : ping₀_fn.BodyOk .none [ping₀_fn, pong₁_fn] := by
  intro va μ ⟨n₂, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨2, "n"⟩] [] [] []
    (fun (r₃_v : Value) (μ' : Store) => ∃ (r₃ : Int), r₃_v = .int r₃ ∧ (r₃ ≥ 0) ∧ (r₃ ≤ (2 * n₂)))
    [(⟨0, "ping"⟩, none), (⟨1, "pong"⟩, some 1)] [.value, .int] [] [] true
    (.and (.imp (.not (.le (.var ⟨2, "n"⟩) (.lit 0))) (.appS 3 [.init] [(.int (.sub (.var ⟨2, "n"⟩) (.lit 1)))])) (.forallInt .tt (.forallStore (.imp (.not (.le (.var ⟨2, "n"⟩) (.lit 0))) (.appS 4 [.init, (.tmp 1)] [(.int (.sub (.var ⟨2, "n"⟩) (.lit 1))), (.int (.tmp 0))])) (.forallInt (.and (.imp (.le (.var ⟨2, "n"⟩) (.lit 0)) (.eq (.tmp 2) (.lit 0))) (.imp (.not (.le (.var ⟨2, "n"⟩) (.lit 0))) (.eq (.tmp 2) (.add (.lit 1) (.tmp 0))))) (.forallStore (.and (.imp (.le (.var ⟨2, "n"⟩) (.lit 0)) (.seq (.tmp 3) .init)) (.imp (.not (.le (.var ⟨2, "n"⟩) (.lit 0))) (.seq (.tmp 3) (.tmp 1)))) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, pong₁_gives, trivial⟩) trivial
    (fun _ _ ⟨r₃, hres, h⟩ => .intro n₂ (.intro r₃ (⟨rfl, hres, h⟩)))
  kernel_show ((((¬ (n₂ ≤ (0 : Int))) → (pong₁_spec.pre [(Value.int (n₂ - (1 : Int)))] (μ))) ∧ (∀ t0 : Int, True → (∀ t1 : Store, ((¬ (n₂ ≤ (0 : Int))) → (pong₁_spec.post [(Value.int (n₂ - (1 : Int)))] (μ) (Value.int t0) (t1))) → (∀ t2 : Int, (((n₂ ≤ (0 : Int)) → (t2 = (0 : Int))) ∧ ((¬ (n₂ ≤ (0 : Int))) → (t2 = ((1 : Int) + t0)))) → (∀ t3 : Store, (((n₂ ≤ (0 : Int)) → (t3 = μ)) ∧ ((¬ (n₂ ≤ (0 : Int))) → (t3 = t1))) → (∃ (r₃ : Int), (Value.int t2) = .int r₃ ∧ (r₃ ≥ 0) ∧ (r₃ ≤ (2 * n₂)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, pong₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `pong`. If the proof fails, write one by hand. -/
theorem pong₁_body : pong₁_fn.BodyOk .none [ping₀_fn, pong₁_fn] := by
  intro va μ ⟨n₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨4, "n"⟩] [] [] []
    (fun (r₅_v : Value) (μ' : Store) => ∃ (r₅ : Int), r₅_v = .int r₅ ∧ (r₅ ≥ 0) ∧ (r₅ ≤ (2 * n₄)))
    [(⟨0, "ping"⟩, some 1), (⟨1, "pong"⟩, none)] [.int, .value] [] [] true
    (.and (.imp (.not (.le (.var ⟨4, "n"⟩) (.lit 0))) (.appS 1 [.init] [(.int (.sub (.var ⟨4, "n"⟩) (.lit 1)))])) (.forallInt .tt (.forallStore (.imp (.not (.le (.var ⟨4, "n"⟩) (.lit 0))) (.appS 2 [.init, (.tmp 1)] [(.int (.sub (.var ⟨4, "n"⟩) (.lit 1))), (.int (.tmp 0))])) (.forallInt (.and (.imp (.le (.var ⟨4, "n"⟩) (.lit 0)) (.eq (.tmp 2) (.lit 0))) (.imp (.not (.le (.var ⟨4, "n"⟩) (.lit 0))) (.eq (.tmp 2) (.add (.lit 2) (.tmp 0))))) (.forallStore (.and (.imp (.le (.var ⟨4, "n"⟩) (.lit 0)) (.seq (.tmp 3) .init)) (.imp (.not (.le (.var ⟨4, "n"⟩) (.lit 0))) (.seq (.tmp 3) (.tmp 1)))) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨ping₀_gives, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₅, hres, h⟩ => .intro n₄ (.intro r₅ (⟨rfl, hres, h⟩)))
  kernel_show ((((¬ (n₄ ≤ (0 : Int))) → (ping₀_spec.pre [(Value.int (n₄ - (1 : Int)))] (μ))) ∧ (∀ t0 : Int, True → (∀ t1 : Store, ((¬ (n₄ ≤ (0 : Int))) → (ping₀_spec.post [(Value.int (n₄ - (1 : Int)))] (μ) (Value.int t0) (t1))) → (∀ t2 : Int, (((n₄ ≤ (0 : Int)) → (t2 = (0 : Int))) ∧ ((¬ (n₄ ≤ (0 : Int))) → (t2 = ((2 : Int) + t0)))) → (∀ t3 : Store, (((n₄ ≤ (0 : Int)) → (t3 = μ)) ∧ ((¬ (n₄ ≤ (0 : Int))) → (t3 = t1))) → (∃ (r₅ : Int), (Value.int t2) = .int r₅ ∧ (r₅ ≥ 0) ∧ (r₅ ≤ (2 * n₄)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ping₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `ping` meets its contract: every call of `ping` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ping₀_correct : ping₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ping₀_fn, pong₁_fn]) (.group [ping₀_fn, pong₁_fn] [] .nil ⟨ping₀_body, pong₁_body, trivial⟩) (by simp)

/-- `pong` meets its contract: every call of `pong` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pong₁_correct : pong₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ping₀_fn, pong₁_fn]) (.group [ping₀_fn, pong₁_fn] [] .nil ⟨ping₀_body, pong₁_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(assert ((ping 4) <= 8))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ping₀_fn, pong₁_fn] (.assert (.binop .le (.app (.var ⟨0, "ping"⟩) (.int 4)) (.int 8))) (fun _ _ => True) [(⟨0, "ping"⟩, ping₀_fn.clos), (⟨1, "pong"⟩, pong₁_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨0, "ping"⟩, some 1), (⟨1, "pong"⟩, none)] [.int, .value] [] []
    (.and (.appS 1 [.init] [(.int (.lit 4))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 4)), (.int (.tmp 0))]) (.and (.le (.tmp 0) (.lit 8)) (.appS 0 [(.tmp 1)] [])))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨ping₀_gives, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((ping₀_spec.pre [(Value.int (4 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (ping₀_spec.post [(Value.int (4 : Int))] (μ) (Value.int t0) (t1)) → ((t0 ≤ (8 : Int)) ∧ True))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ping₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(assert ((ping 4) <= 8))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.assert (.binop .le (.app (.var ⟨0, "ping"⟩) (.int 4)) (.int 8))) (fun _ _ => True) [(⟨0, "ping"⟩, ping₀_fn.clos), (⟨1, "pong"⟩, pong₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ping₀_fn, pong₁_fn]) (.group [ping₀_fn, pong₁_fn] [] .nil ⟨ping₀_body, pong₁_body, trivial⟩) (top1_wp μ)
