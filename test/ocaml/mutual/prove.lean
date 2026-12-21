import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec even and odd`: the name, the parameter and the
    body of each one. -/
def even₀_group : Group := [
  (⟨0, "even"⟩, ⟨2, "n"⟩, (.ite (.binop .eq (.var ⟨2, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨1, "odd"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨2, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))),
  (⟨1, "odd"⟩, ⟨5, "n"⟩, (.ite (.binop .eq (.var ⟨5, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨0, "even"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "n"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))))]

/-- The contract of `even`. -/
def even₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₂ : Int), arg0 = .int n₂ ∧ ((-4611686018427387904) ≤ n₂) ∧ (n₂ ≤ 4611686018427387903) ∧ (n₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂ : Int) (result₄ : Bool), arg0 = .int n₂ ∧ res = .bool result₄ ∧ True
      | _, _, _, _ => False }

/-- `let rec even n = ...`, with its contract. -/
def even₀_fn : RecFun where
  name := ⟨0, "even"⟩
  recursive := true
  x := ⟨2, "n"⟩
  body := (.ite (.binop .eq (.var ⟨2, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨1, "odd"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨2, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := []
  spec := even₀_spec
  group := even₀_group

/-- The result of `even` is a boolean. -/
theorem even₀_gives : even₀_spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [even₀_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract of `odd`. -/
def odd₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₅ : Int), arg0 = .int n₅ ∧ ((-4611686018427387904) ≤ n₅) ∧ (n₅ ≤ 4611686018427387903) ∧ (n₅ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅ : Int) (result₇ : Bool), arg0 = .int n₅ ∧ res = .bool result₇ ∧ True
      | _, _, _, _ => False }

/-- `let rec odd n = ...`, with its contract. -/
def odd₁_fn : RecFun where
  name := ⟨1, "odd"⟩
  recursive := true
  x := ⟨5, "n"⟩
  body := (.ite (.binop .eq (.var ⟨5, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨0, "even"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "n"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := []
  spec := odd₁_spec
  group := even₀_group

/-- The result of `odd` is a boolean. -/
theorem odd₁_gives : odd₁_spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [odd₁_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `even`. If the proof fails, write one by hand. -/
theorem even₀_body : even₀_fn.BodyOk .none [even₀_fn, odd₁_fn] := by
  intro va μ ⟨n₂, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨2, "n"⟩] [] [] []
    (fun (result₄_v : Value) (μ' : Store) => ∃ (result₄ : Bool), result₄_v = .bool result₄ ∧ True)
    [(⟨0, "even"⟩, none), (⟨1, "odd"⟩, some 1)] [.value, .bool] [] [] false
    (.forallInt (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨2, "n"⟩) (.lit 1)))) (.and (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903)))) (.and (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.appS 3 [.init] [(.int (.tmp 0))])) (.forallInt .tt (.forallStore (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.appS 4 [.init, (.tmp 2)] [(.int (.tmp 0)), (.bool (.tmp 1))])) (.forallStore (.and (.imp (.eq (.var ⟨2, "n"⟩) (.lit 0)) (.seq (.tmp 3) .init)) (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.seq (.tmp 3) (.tmp 2)))) (.and (.imp (.or (.eq (.var ⟨2, "n"⟩) (.lit 0)) (.and (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.not (.eq (.tmp 1) (.lit 0))))) (.appS 0 [(.tmp 3)] [(.bool (.lit 1))])) (.imp (.not (.or (.eq (.var ⟨2, "n"⟩) (.lit 0)) (.and (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.not (.eq (.tmp 1) (.lit 0)))))) (.appS 0 [(.tmp 3)] [(.bool (.lit 0))])))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, odd₁_gives, trivial⟩) trivial
    (fun _ _ ⟨result₄, hres, h⟩ => .intro n₂ (.intro result₄ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₂ = (0 : Int))) → (t0 = (n₂ - (1 : Int)))) → (((¬ (n₂ = (0 : Int))) → (((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int)))) ∧ (((¬ (n₂ = (0 : Int))) → (odd₁_spec.pre [(Value.int t0)] (μ))) ∧ (∀ t1 : Int, True → (∀ t2 : Store, ((¬ (n₂ = (0 : Int))) → (odd₁_spec.post [(Value.int t0)] (μ) (Value.bool (decide (t1 ≠ 0))) (t2))) → (∀ t3 : Store, (((n₂ = (0 : Int)) → (t3 = μ)) ∧ ((¬ (n₂ = (0 : Int))) → (t3 = t2))) → ((((n₂ = (0 : Int)) ∨ ((¬ (n₂ = (0 : Int))) ∧ (¬ (t1 = (0 : Int))))) → (∃ (result₄ : Bool), (Value.bool (decide ((1 : Int) ≠ 0))) = .bool result₄ ∧ True)) ∧ ((¬ ((n₂ = (0 : Int)) ∨ ((¬ (n₂ = (0 : Int))) ∧ (¬ (t1 = (0 : Int)))))) → (∃ (result₄ : Bool), (Value.bool (decide ((0 : Int) ≠ 0))) = .bool result₄ ∧ True))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, odd₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `odd`. If the proof fails, write one by hand. -/
theorem odd₁_body : odd₁_fn.BodyOk .none [even₀_fn, odd₁_fn] := by
  intro va μ ⟨n₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨5, "n"⟩] [] [] []
    (fun (result₇_v : Value) (μ' : Store) => ∃ (result₇ : Bool), result₇_v = .bool result₇ ∧ True)
    [(⟨0, "even"⟩, some 1), (⟨1, "odd"⟩, none)] [.bool, .value] [] [] false
    (.forallInt (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨5, "n"⟩) (.lit 1)))) (.and (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903)))) (.and (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.appS 1 [.init] [(.int (.tmp 0))])) (.forallInt .tt (.forallStore (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.appS 2 [.init, (.tmp 2)] [(.int (.tmp 0)), (.bool (.tmp 1))])) (.forallStore (.and (.imp (.eq (.var ⟨5, "n"⟩) (.lit 0)) (.seq (.tmp 3) .init)) (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.seq (.tmp 3) (.tmp 2)))) (.and (.imp (.and (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.not (.eq (.tmp 1) (.lit 0)))) (.appS 0 [(.tmp 3)] [(.bool (.lit 1))])) (.imp (.not (.and (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.not (.eq (.tmp 1) (.lit 0))))) (.appS 0 [(.tmp 3)] [(.bool (.lit 0))])))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨even₀_gives, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₇, hres, h⟩ => .intro n₅ (.intro result₇ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₅ = (0 : Int))) → (t0 = (n₅ - (1 : Int)))) → (((¬ (n₅ = (0 : Int))) → (((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int)))) ∧ (((¬ (n₅ = (0 : Int))) → (even₀_spec.pre [(Value.int t0)] (μ))) ∧ (∀ t1 : Int, True → (∀ t2 : Store, ((¬ (n₅ = (0 : Int))) → (even₀_spec.post [(Value.int t0)] (μ) (Value.bool (decide (t1 ≠ 0))) (t2))) → (∀ t3 : Store, (((n₅ = (0 : Int)) → (t3 = μ)) ∧ ((¬ (n₅ = (0 : Int))) → (t3 = t2))) → ((((¬ (n₅ = (0 : Int))) ∧ (¬ (t1 = (0 : Int)))) → (∃ (result₇ : Bool), (Value.bool (decide ((1 : Int) ≠ 0))) = .bool result₇ ∧ True)) ∧ ((¬ ((¬ (n₅ = (0 : Int))) ∧ (¬ (t1 = (0 : Int))))) → (∃ (result₇ : Bool), (Value.bool (decide ((0 : Int) ≠ 0))) = .bool result₇ ∧ True))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, even₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `even` meets its contract: every call of `even` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem even₀_correct : even₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₀_fn, odd₁_fn]) (.group [even₀_fn, odd₁_fn] [] .nil ⟨even₀_body, odd₁_body, trivial⟩) (by simp)

/-- `odd` meets its contract: every call of `odd` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem odd₁_correct : odd₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₀_fn, odd₁_fn]) (.group [even₀_fn, odd₁_fn] [] .nil ⟨even₀_body, odd₁_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(let rec ping n = (if (n <= 0) then 0 else (let %r = (1 + (pong (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) and pong n = (if (n <= 0) then 0 else (let %r = (2 + (ping (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in (assert (if (even 10) then (if (odd 7) then ((ping 4) = 6) else false) else false)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [even₀_fn, odd₁_fn] (.letand ⟨8, "ping"⟩ ⟨10, "n"⟩ (.ite (.binop .le (.var ⟨10, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨9, "pong"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨10, "n"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letrec ⟨9, "pong"⟩ ⟨13, "n"⟩ (.ite (.binop .le (.var ⟨13, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.int 2) (.app (.var ⟨8, "ping"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨13, "n"⟩) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.assert (.ite (.app (.var ⟨0, "even"⟩) (.int 10)) (.ite (.app (.var ⟨1, "odd"⟩) (.int 7)) (.binop .eq (.app (.var ⟨8, "ping"⟩) (.int 4)) (.int 6)) (.bool false)) (.bool false))))) (fun _ _ => True) [(⟨0, "even"⟩, even₀_fn.clos), (⟨1, "odd"⟩, odd₁_fn.clos)] μ := by
  vc_unsupported

/-- The top-level expression `(let rec ping n = (if (n <= 0) then 0 else (let %r = (1 + (pong (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) and pong n = (if (n <= 0) then 0 else (let %r = (2 + (ping (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in (assert (if (even 10) then (if (odd 7) then ((ping 4) = 6) else false) else false)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letand ⟨8, "ping"⟩ ⟨10, "n"⟩ (.ite (.binop .le (.var ⟨10, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨9, "pong"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨10, "n"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letrec ⟨9, "pong"⟩ ⟨13, "n"⟩ (.ite (.binop .le (.var ⟨13, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.int 2) (.app (.var ⟨8, "ping"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨13, "n"⟩) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.assert (.ite (.app (.var ⟨0, "even"⟩) (.int 10)) (.ite (.app (.var ⟨1, "odd"⟩) (.int 7)) (.binop .eq (.app (.var ⟨8, "ping"⟩) (.int 4)) (.int 6)) (.bool false)) (.bool false))))) (fun _ _ => True) [(⟨0, "even"⟩, even₀_fn.clos), (⟨1, "odd"⟩, odd₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [even₀_fn, odd₁_fn]) (.group [even₀_fn, odd₁_fn] [] .nil ⟨even₀_body, odd₁_body, trivial⟩) (top1_wp μ)
