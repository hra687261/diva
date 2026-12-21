import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 22 => some <| fun _ => {
      pre := fun
        | [arg0], μ => ∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .unit ∧ (total₁ ≥ 0) ∧ (isSInt32 count₀) ∧ (isSInt32 total₁)
        | _, _ => False
      post := fun _ μ _ μ' => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[0]? = μ[0]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (total₁ = 0) }
  | _ => none

/-- The contract of `tick`. -/
def tick₅_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ ((0 ≤ count₀) ∧ (count₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[1]? = μ[1]? ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (count₀ ≥ 1)
      | _, _, _, _ => False }

/-- `let tick _ = ...`, with its contract. -/
def tick₅_fn : RecFun where
  name := ⟨5, "tick"⟩
  recursive := false
  x := ⟨2, "_"⟩
  body := (.letin ⟨4, "_"⟩ (.assign (.var ⟨0, "count"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "count"⟩)) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit)
  ρ := [(⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))]
  spec := tick₅_spec

/-- The proof obligation of `tick`. If the proof fails, write one by hand. -/
theorem tick₅_body : tick₅_fn.BodyOk loopContracts [tick₅_fn] := by
  intro va μ ⟨count₀, total₁, hg0, hg1, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "count"⟩, 0), (⟨1, "total"⟩, 1)]
    (fun μ' : Store => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[1]? = μ[1]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (count₀ ≥ 1))
    [(⟨5, "tick"⟩, none)] [.value] [] []
    (.and (.ok .init (.deref (.ref 0))) (.forallVal (.gives .init (.deref (.ref 0)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.forallInt (.eq (.tmp 2) (.add (.tmp 1) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.and (.ok .init (.assign (.ref 0) (.int (.tmp 2)))) (.appS 0 [(.after .init (.assign (.ref 0) (.int (.tmp 2))))] []))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨w0, w1, hc0, hc1, hf0, h⟩ => .intro w0 (.intro w1 (⟨hc0, hc1, hf0, rfl, h⟩)))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 0)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 0)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 + (1 : Int))) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (assignV μ (Value.ref 0) (Value.int t2)).1 = true) ∧ (∃ (count₀ : Int) (total₁ : Int), (assignV μ (Value.ref 0) (Value.int t2)).2[0]? = some [.int count₀] ∧ (assignV μ (Value.ref 0) (Value.int t2)).2[1]? = some [.int total₁] ∧ (assignV μ (Value.ref 0) (Value.int t2)).2[1]? = μ[1]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (count₀ ≥ 1))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `tick` meets its contract: every call of `tick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tick₅_correct : tick₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tick₅_fn]) (.cons .nil tick₅_body) (by simp)

/-- The contract of `add`. -/
def add₁₀_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (v₇ : Int) (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .int v₇ ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (isSInt32 v₇) ∧ ((0 ≤ v₇) ∧ ((v₇ ≤ 100) ∧ ((0 ≤ total₁) ∧ (total₁ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (v₇ : Int) (result₁₁ : Int) (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int v₇ ∧ res = .int result₁₁ ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (isSInt32 result₁₁) ∧ (result₁₁ = total₁)
      | _, _, _, _ => False }

/-- `let add v = ...`, with its contract. -/
def add₁₀_fn : RecFun where
  name := ⟨10, "add"⟩
  recursive := false
  x := ⟨7, "v"⟩
  body := (.letin ⟨9, "_"⟩ (.assign (.var ⟨1, "total"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨1, "total"⟩)) (.var ⟨7, "v"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.deref (.var ⟨1, "total"⟩)))
  ρ := [(⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))]
  spec := add₁₀_spec

/-- The result of `add` is an integer. -/
theorem add₁₀_gives : add₁₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [add₁₀_spec] at h
  split at h
  · obtain ⟨_, r, _, _, _, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₁₀_body : add₁₀_fn.BodyOk loopContracts [add₁₀_fn, tick₅_fn] := by
  intro va μ ⟨v₇, count₀, total₁, hg0, hg1, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨7, "v"⟩] [] [] [(⟨0, "count"⟩, 0), (⟨1, "total"⟩, 1)]
    (fun (result₁₁_v : Value) (μ' : Store) => ∃ (result₁₁ : Int), result₁₁_v = .int result₁₁ ∧ ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[0]? = μ[0]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (isSInt32 result₁₁) ∧ (result₁₁ = total₁))
    [(⟨10, "add"⟩, none), (⟨5, "tick"⟩, none)] [.value, .value] [] [] true
    (.and (.ok .init (.deref (.ref 1))) (.forallVal (.gives .init (.deref (.ref 1)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.forallInt (.eq (.tmp 2) (.add (.tmp 1) (.var ⟨7, "v"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.and (.ok .init (.assign (.ref 1) (.int (.tmp 2)))) (.and (.ok (.after .init (.assign (.ref 1) (.int (.tmp 2)))) (.deref (.ref 1))) (.forallVal (.gives (.after .init (.assign (.ref 1) (.int (.tmp 2)))) (.deref (.ref 1)) (.tmp 3)) (.and (.isInt (.tmp 3)) (.forallInt (.veq (.tmp 3) (.int (.tmp 4))) (.appS 0 [(.after .init (.assign (.ref 1) (.int (.tmp 2))))] [(.int (.tmp 4))]))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₁₁, hres, w0, w1, hc0, hc1, hf0, h⟩ => .intro v₇ (.intro result₁₁ (.intro w0 (.intro w1 (⟨hc0, hc1, hf0, rfl, hres, h⟩)))))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 1)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 1)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 + v₇)) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (assignV μ (Value.ref 1) (Value.int t2)).1 = true) ∧ ((Outcome.isOk (derefV (assignV μ (Value.ref 1) (Value.int t2)).2 (Value.ref 1)) = true) ∧ (∀ t3 : Value, ((derefV (assignV μ (Value.ref 1) (Value.int t2)).2 (Value.ref 1)) = .ok t3) → ((Value.isInt t3 = true) ∧ (∀ t4 : Int, (t3 = (Value.int t4)) → (∃ (result₁₁ : Int), (Value.int t4) = .int result₁₁ ∧ ∃ (count₀ : Int) (total₁ : Int), (assignV μ (Value.ref 1) (Value.int t2)).2[0]? = some [.int count₀] ∧ (assignV μ (Value.ref 1) (Value.int t2)).2[1]? = some [.int total₁] ∧ (assignV μ (Value.ref 1) (Value.int t2)).2[0]? = μ[0]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (isSInt32 result₁₁) ∧ (result₁₁ = total₁))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₁₀_correct : add₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [add₁₀_fn, tick₅_fn]) (.cons (.cons .nil tick₅_body) add₁₀_body) (by simp)

/-- The contract of `bump`. -/
def bump₁₇_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ ((0 ≤ count₀) ∧ (count₀ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[1]? = μ[1]? ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (count₀ ≥ 1)
      | _, _, _, _ => False }

/-- `let bump _ = ...`, with its contract. -/
def bump₁₇_fn : RecFun where
  name := ⟨17, "bump"⟩
  recursive := false
  x := ⟨12, "_"⟩
  body := (.letin ⟨16, "_"⟩ (.ite (.binop .gt (.deref (.var ⟨0, "count"⟩)) (.int 0)) (.letin ⟨14, "_"⟩ (.assign (.var ⟨0, "count"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "count"⟩)) (.int 1)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit) (.letin ⟨15, "_"⟩ (.assign (.var ⟨0, "count"⟩) (.int 1)) .unit)) .unit)
  ρ := [(⟨10, "add"⟩, add₁₀_fn.clos), (⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))]
  spec := bump₁₇_spec

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₁₇_body : bump₁₇_fn.BodyOk loopContracts [bump₁₇_fn, add₁₀_fn, tick₅_fn] := by
  intro va μ ⟨count₀, total₁, hg0, hg1, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "count"⟩, 0), (⟨1, "total"⟩, 1)]
    (fun μ' : Store => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[1]? = μ[1]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (count₀ ≥ 1))
    [(⟨17, "bump"⟩, none), (⟨10, "add"⟩, none), (⟨5, "tick"⟩, none)] [.value, .value, .value] [] []
    (.and (.ok .init (.deref (.ref 0))) (.forallVal (.gives .init (.deref (.ref 0)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.and (.imp (.lt (.lit 0) (.tmp 1)) (.ok .init (.deref (.ref 0)))) (.forallVal (.imp (.lt (.lit 0) (.tmp 1)) (.gives .init (.deref (.ref 0)) (.tmp 2))) (.and (.imp (.lt (.lit 0) (.tmp 1)) (.isInt (.tmp 2))) (.forallInt (.imp (.lt (.lit 0) (.tmp 1)) (.veq (.tmp 2) (.int (.tmp 3)))) (.forallInt (.imp (.lt (.lit 0) (.tmp 1)) (.eq (.tmp 4) (.add (.tmp 3) (.lit 1)))) (.and (.imp (.lt (.lit 0) (.tmp 1)) (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647)))) (.and (.imp (.lt (.lit 0) (.tmp 1)) (.ok .init (.assign (.ref 0) (.int (.tmp 4))))) (.and (.imp (.not (.lt (.lit 0) (.tmp 1))) (.ok .init (.assign (.ref 0) (.int (.lit 1))))) (.forallStore (.and (.imp (.lt (.lit 0) (.tmp 1)) (.seq (.tmp 5) (.after .init (.assign (.ref 0) (.int (.tmp 4)))))) (.imp (.not (.lt (.lit 0) (.tmp 1))) (.seq (.tmp 5) (.after .init (.assign (.ref 0) (.int (.lit 1))))))) (.appS 0 [(.tmp 5)] []))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨w0, w1, hc0, hc1, hf0, h⟩ => .intro w0 (.intro w1 (⟨hc0, hc1, hf0, rfl, h⟩)))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 0)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 0)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → ((((0 : Int) < t1) → (Outcome.isOk (derefV μ (Value.ref 0)) = true)) ∧ (∀ t2 : Value, (((0 : Int) < t1) → ((derefV μ (Value.ref 0)) = .ok t2)) → ((((0 : Int) < t1) → (Value.isInt t2 = true)) ∧ (∀ t3 : Int, (((0 : Int) < t1) → (t2 = (Value.int t3))) → (∀ t4 : Int, (((0 : Int) < t1) → (t4 = (t3 + (1 : Int)))) → ((((0 : Int) < t1) → (((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int)))) ∧ ((((0 : Int) < t1) → (Outcome.isOk (assignV μ (Value.ref 0) (Value.int t4)).1 = true)) ∧ (((¬ ((0 : Int) < t1)) → (Outcome.isOk (assignV μ (Value.ref 0) (Value.int (1 : Int))).1 = true)) ∧ (∀ t5 : Store, ((((0 : Int) < t1) → (t5 = (assignV μ (Value.ref 0) (Value.int t4)).2)) ∧ ((¬ ((0 : Int) < t1)) → (t5 = (assignV μ (Value.ref 0) (Value.int (1 : Int))).2))) → (∃ (count₀ : Int) (total₁ : Int), t5[0]? = some [.int count₀] ∧ t5[1]? = some [.int total₁] ∧ t5[1]? = μ[1]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (count₀ ≥ 1))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₁₇_correct : bump₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [bump₁₇_fn, add₁₀_fn, tick₅_fn]) (.cons (.cons (.cons .nil tick₅_body) add₁₀_body) bump₁₇_body) (by simp)

/-- The contract of `reset`. -/
def reset₂₈_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (total₁ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[0]? = μ[0]? ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (total₁ = 0)
      | _, _, _, _ => False }

/-- `let reset _ = ...`, with its contract. -/
def reset₂₈_fn : RecFun where
  name := ⟨28, "reset"⟩
  recursive := false
  x := ⟨19, "_"⟩
  body := (.letrec ⟨22, "%loop"⟩ ⟨23, "_"⟩ (.ite (.binop .ne (.deref (.var ⟨1, "total"⟩)) (.int 0)) (.letin ⟨27, "_"⟩ (.ite (.binop .gt (.deref (.var ⟨1, "total"⟩)) (.int 0)) (.letin ⟨25, "_"⟩ (.assign (.var ⟨1, "total"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.deref (.var ⟨1, "total"⟩)) (.int 1)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit) (.letin ⟨26, "_"⟩ (.assign (.var ⟨1, "total"⟩) (.int 0)) .unit)) (.app (.var ⟨22, "%loop"⟩) .unit)) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨20, "_"⟩ .unit .unit))) (.app (.var ⟨22, "%loop"⟩) .unit))
  ρ := [(⟨17, "bump"⟩, bump₁₇_fn.clos), (⟨10, "add"⟩, add₁₀_fn.clos), (⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))]
  spec := reset₂₈_spec

/-- The contract on the store of a loop of `reset`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop22_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨22, "%loop"⟩ []

/-- `loop22_sspec` says what the contract of the loop says. -/
theorem loop22_link :
    (Vc.LocalSpec.store loop22_sspec).LocalLink loopContracts ⟨22, "%loop"⟩ [] [.val] .value := by
  refine Vc.StoreSpec.ofContract_link rfl (fun _ _ _ => rfl) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0] =>
      obtain ⟨_, _, _, _, harg0, _⟩ := h
      exact ⟨trivial, trivial⟩
    | [] | _ :: _ :: _ => exact h.elim
  · exact fun _ => trivial

/-- The proof obligation of `reset`. If the proof fails, write one by hand. -/
theorem reset₂₈_body : reset₂₈_fn.BodyOk loopContracts [reset₂₈_fn, bump₁₇_fn, add₁₀_fn, tick₅_fn] := by
  intro va μ ⟨count₀, total₁, hg0, hg1, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "count"⟩, 0), (⟨1, "total"⟩, 1)]
    (fun μ' : Store => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[0]? = μ[0]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (total₁ = 0))
    [(⟨28, "reset"⟩, none), (⟨17, "bump"⟩, none), (⟨10, "add"⟩, none), (⟨5, "tick"⟩, none)] [.value, .value, .value, .value] [.store loop22_sspec] [(⟨22, "%loop"⟩, ⟨4, [], [.val], true, .value⟩)]
    (.and (.forallStore .tt (.forallVal .tt (.imp (.appS 9 [(.tmp 0)] [(.tmp 1)]) (.and (.ok (.tmp 0) (.deref (.ref 1))) (.forallVal (.gives (.tmp 0) (.deref (.ref 1)) (.tmp 2)) (.and (.isInt (.tmp 2)) (.forallInt (.veq (.tmp 2) (.int (.tmp 3))) (.and (.imp (.not (.eq (.tmp 3) (.lit 0))) (.ok (.tmp 0) (.deref (.ref 1)))) (.forallVal (.imp (.not (.eq (.tmp 3) (.lit 0))) (.gives (.tmp 0) (.deref (.ref 1)) (.tmp 4))) (.and (.imp (.not (.eq (.tmp 3) (.lit 0))) (.isInt (.tmp 4))) (.forallInt (.imp (.not (.eq (.tmp 3) (.lit 0))) (.veq (.tmp 4) (.int (.tmp 5)))) (.and (.imp (.not (.eq (.tmp 3) (.lit 0))) (.imp (.lt (.lit 0) (.tmp 5)) (.ok (.tmp 0) (.deref (.ref 1))))) (.forallVal (.imp (.not (.eq (.tmp 3) (.lit 0))) (.imp (.lt (.lit 0) (.tmp 5)) (.gives (.tmp 0) (.deref (.ref 1)) (.tmp 6)))) (.and (.imp (.not (.eq (.tmp 3) (.lit 0))) (.imp (.lt (.lit 0) (.tmp 5)) (.isInt (.tmp 6)))) (.forallInt (.imp (.not (.eq (.tmp 3) (.lit 0))) (.imp (.lt (.lit 0) (.tmp 5)) (.veq (.tmp 6) (.int (.tmp 7))))) (.forallInt (.imp (.not (.eq (.tmp 3) (.lit 0))) (.imp (.lt (.lit 0) (.tmp 5)) (.eq (.tmp 8) (.sub (.tmp 7) (.lit 1))))) (.and (.imp (.not (.eq (.tmp 3) (.lit 0))) (.imp (.lt (.lit 0) (.tmp 5)) (.and (.le (.lit (-2147483648)) (.tmp 8)) (.le (.tmp 8) (.lit 2147483647))))) (.and (.imp (.not (.eq (.tmp 3) (.lit 0))) (.imp (.lt (.lit 0) (.tmp 5)) (.ok (.tmp 0) (.assign (.ref 1) (.int (.tmp 8)))))) (.and (.imp (.not (.eq (.tmp 3) (.lit 0))) (.imp (.not (.lt (.lit 0) (.tmp 5))) (.ok (.tmp 0) (.assign (.ref 1) (.int (.lit 0)))))) (.forallStore (.imp (.not (.eq (.tmp 3) (.lit 0))) (.and (.imp (.lt (.lit 0) (.tmp 5)) (.seq (.tmp 9) (.after (.tmp 0) (.assign (.ref 1) (.int (.tmp 8)))))) (.imp (.not (.lt (.lit 0) (.tmp 5))) (.seq (.tmp 9) (.after (.tmp 0) (.assign (.ref 1) (.int (.lit 0)))))))) (.and (.imp (.not (.eq (.tmp 3) (.lit 0))) (.appS 9 [(.tmp 9)] [.unit])) (.forallVal .tt (.forallStore (.imp (.not (.eq (.tmp 3) (.lit 0))) (.appS 10 [(.tmp 9), (.tmp 11)] [.unit, (.tmp 10)])) (.forallVal (.and (.imp (.not (.eq (.tmp 3) (.lit 0))) (.veq (.tmp 12) (.tmp 10))) (.imp (.not (.not (.eq (.tmp 3) (.lit 0)))) (.veq (.tmp 12) .unit))) (.forallStore (.and (.imp (.not (.eq (.tmp 3) (.lit 0))) (.seq (.tmp 13) (.tmp 11))) (.imp (.not (.not (.eq (.tmp 3) (.lit 0)))) (.seq (.tmp 13) (.tmp 0)))) (.appS 10 [(.tmp 0), (.tmp 13)] [(.tmp 1), (.tmp 12)])))))))))))))))))))))))))) (.and (.appS 9 [.init] [.unit]) (.forallVal .tt (.forallStore (.appS 10 [.init, (.tmp 1)] [.unit, (.tmp 0)]) (.appS 0 [(.tmp 1)] [])))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop22_link⟩, trivial⟩)
    (fun _ _ ⟨w0, w1, hc0, hc1, hf0, h⟩ => .intro w0 (.intro w1 (⟨hc0, hc1, hf0, rfl, h⟩)))
  kernel_show (((∀ t0 : Store, True → (∀ t1 : Value, True → ((loop22_sspec.pre (t0) [t1]) → ((Outcome.isOk (derefV t0 (Value.ref 1)) = true) ∧ (∀ t2 : Value, ((derefV t0 (Value.ref 1)) = .ok t2) → ((Value.isInt t2 = true) ∧ (∀ t3 : Int, (t2 = (Value.int t3)) → (((¬ (t3 = (0 : Int))) → (Outcome.isOk (derefV t0 (Value.ref 1)) = true)) ∧ (∀ t4 : Value, ((¬ (t3 = (0 : Int))) → ((derefV t0 (Value.ref 1)) = .ok t4)) → (((¬ (t3 = (0 : Int))) → (Value.isInt t4 = true)) ∧ (∀ t5 : Int, ((¬ (t3 = (0 : Int))) → (t4 = (Value.int t5))) → (((¬ (t3 = (0 : Int))) → (((0 : Int) < t5) → (Outcome.isOk (derefV t0 (Value.ref 1)) = true))) ∧ (∀ t6 : Value, ((¬ (t3 = (0 : Int))) → (((0 : Int) < t5) → ((derefV t0 (Value.ref 1)) = .ok t6))) → (((¬ (t3 = (0 : Int))) → (((0 : Int) < t5) → (Value.isInt t6 = true))) ∧ (∀ t7 : Int, ((¬ (t3 = (0 : Int))) → (((0 : Int) < t5) → (t6 = (Value.int t7)))) → (∀ t8 : Int, ((¬ (t3 = (0 : Int))) → (((0 : Int) < t5) → (t8 = (t7 - (1 : Int))))) → (((¬ (t3 = (0 : Int))) → (((0 : Int) < t5) → (((-2147483648 : Int) ≤ t8) ∧ (t8 ≤ (2147483647 : Int))))) ∧ (((¬ (t3 = (0 : Int))) → (((0 : Int) < t5) → (Outcome.isOk (assignV t0 (Value.ref 1) (Value.int t8)).1 = true))) ∧ (((¬ (t3 = (0 : Int))) → ((¬ ((0 : Int) < t5)) → (Outcome.isOk (assignV t0 (Value.ref 1) (Value.int (0 : Int))).1 = true))) ∧ (∀ t9 : Store, ((¬ (t3 = (0 : Int))) → ((((0 : Int) < t5) → (t9 = (assignV t0 (Value.ref 1) (Value.int t8)).2)) ∧ ((¬ ((0 : Int) < t5)) → (t9 = (assignV t0 (Value.ref 1) (Value.int (0 : Int))).2)))) → (((¬ (t3 = (0 : Int))) → (loop22_sspec.pre (t9) [Value.unit])) ∧ (∀ t10 : Value, True → (∀ t11 : Store, ((¬ (t3 = (0 : Int))) → (loop22_sspec.post (t9) (t11) [Value.unit, t10])) → (∀ t12 : Value, (((¬ (t3 = (0 : Int))) → (t12 = t10)) ∧ ((¬ (¬ (t3 = (0 : Int)))) → (t12 = Value.unit))) → (∀ t13 : Store, (((¬ (t3 = (0 : Int))) → (t13 = t11)) ∧ ((¬ (¬ (t3 = (0 : Int)))) → (t13 = t0))) → (loop22_sspec.post (t0) (t13) [t1, t12])))))))))))))))))))))))))) ∧ ((loop22_sspec.pre (μ) [Value.unit]) ∧ (∀ t0 : Value, True → (∀ t1 : Store, (loop22_sspec.post (μ) (t1) [Value.unit, t0]) → (∃ (count₀ : Int) (total₁ : Int), t1[0]? = some [.int count₀] ∧ t1[1]? = some [.int total₁] ∧ t1[0]? = μ[0]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (total₁ = 0)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop22_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `reset` meets its contract: every call of `reset` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem reset₂₈_correct : reset₂₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [reset₂₈_fn, bump₁₇_fn, add₁₀_fn, tick₅_fn]) (.cons (.cons (.cons (.cons .nil tick₅_body) add₁₀_body) bump₁₇_body) reset₂₈_body) (by simp)

/-- The contract of `twice`. -/
def twice₃₃_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ ((0 ≤ count₀) ∧ (count₀ < 50))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[1]? = μ[1]? ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁)
      | _, _, _, _ => False }

/-- `let twice _ = ...`, with its contract. -/
def twice₃₃_fn : RecFun where
  name := ⟨33, "twice"⟩
  recursive := false
  x := ⟨30, "_"⟩
  body := (.letin ⟨31, "_"⟩ (.app (.var ⟨5, "tick"⟩) .unit) (.letin ⟨32, "_"⟩ (.app (.var ⟨5, "tick"⟩) .unit) .unit))
  ρ := [(⟨28, "reset"⟩, reset₂₈_fn.clos), (⟨17, "bump"⟩, bump₁₇_fn.clos), (⟨10, "add"⟩, add₁₀_fn.clos), (⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))]
  spec := twice₃₃_spec

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₃₃_body : twice₃₃_fn.BodyOk loopContracts [twice₃₃_fn, reset₂₈_fn, bump₁₇_fn, add₁₀_fn, tick₅_fn] := by
  intro va μ ⟨count₀, total₁, hg0, hg1, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "count"⟩, 0), (⟨1, "total"⟩, 1)]
    (fun μ' : Store => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[1]? = μ[1]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁))
    [(⟨33, "twice"⟩, none), (⟨28, "reset"⟩, none), (⟨17, "bump"⟩, none), (⟨10, "add"⟩, none), (⟨5, "tick"⟩, some 1)] [.value, .value, .value, .value, .value] [] []
    (.and (.appS 9 [.init] [.unit]) (.forallVal .tt (.forallStore (.appS 10 [.init, (.tmp 1)] [.unit, (.tmp 0)]) (.and (.appS 9 [(.tmp 1)] [.unit]) (.forallVal .tt (.forallStore (.appS 10 [(.tmp 1), (.tmp 3)] [.unit, (.tmp 2)]) (.appS 0 [(.tmp 3)] [])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨w0, w1, hc0, hc1, hf0, h⟩ => .intro w0 (.intro w1 (⟨hc0, hc1, hf0, rfl, h⟩)))
  kernel_show (((tick₅_spec.pre [Value.unit] (μ)) ∧ (∀ t0 : Value, True → (∀ t1 : Store, (tick₅_spec.post [Value.unit] (μ) t0 (t1)) → ((tick₅_spec.pre [Value.unit] (t1)) ∧ (∀ t2 : Value, True → (∀ t3 : Store, (tick₅_spec.post [Value.unit] (t1) t2 (t3)) → (∃ (count₀ : Int) (total₁ : Int), t3[0]? = some [.int count₀] ∧ t3[1]? = some [.int total₁] ∧ t3[1]? = μ[1]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, tick₅_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₃₃_correct : twice₃₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₃₃_fn, reset₂₈_fn, bump₁₇_fn, add₁₀_fn, tick₅_fn]) (.cons (.cons (.cons (.cons (.cons .nil tick₅_body) add₁₀_body) bump₁₇_body) reset₂₈_body) twice₃₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (tick ()) in (let _ = (reset ()) in (let %r = (!count + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp loopContracts [twice₃₃_fn, reset₂₈_fn, bump₁₇_fn, add₁₀_fn, tick₅_fn] (.letin ⟨35, "_"⟩ (.app (.var ⟨5, "tick"⟩) .unit) (.letin ⟨36, "_"⟩ (.app (.var ⟨28, "reset"⟩) .unit) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "count"⟩)) (.deref (.var ⟨1, "total"⟩))) (.letin ⟨37, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨33, "twice"⟩, twice₃₃_fn.clos), (⟨28, "reset"⟩, reset₂₈_fn.clos), (⟨17, "bump"⟩, bump₁₇_fn.clos), (⟨10, "add"⟩, add₁₀_fn.clos), (⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))] [[(.int 10)], [(.int 0)]] := by
  generalize hμ : ([[(.int 10)], [(.int 0)]] : Store) = μ
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "count"⟩, 0), (⟨1, "total"⟩, 1)] (fun _ => True) [(⟨33, "twice"⟩, none), (⟨28, "reset"⟩, some 1), (⟨17, "bump"⟩, none), (⟨10, "add"⟩, none), (⟨5, "tick"⟩, some 1)] [.value, .value, .value, .value, .value] [] []
    (.and (.appS 9 [.init] [.unit]) (.forallVal .tt (.forallStore (.appS 10 [.init, (.tmp 1)] [.unit, (.tmp 0)]) (.and (.appS 3 [(.tmp 1)] [.unit]) (.forallVal .tt (.forallStore (.appS 4 [(.tmp 1), (.tmp 3)] [.unit, (.tmp 2)]) (.and (.ok (.tmp 3) (.deref (.ref 0))) (.forallVal (.gives (.tmp 3) (.deref (.ref 0)) (.tmp 4)) (.and (.ok (.tmp 3) (.deref (.ref 1))) (.forallVal (.gives (.tmp 3) (.deref (.ref 1)) (.tmp 5)) (.and (.isInt (.tmp 4)) (.forallInt (.veq (.tmp 4) (.int (.tmp 6))) (.and (.isInt (.tmp 5)) (.forallInt (.veq (.tmp 5) (.int (.tmp 7))) (.forallInt (.eq (.tmp 8) (.add (.tmp 6) (.tmp 7))) (.and (.and (.le (.lit (-2147483648)) (.tmp 8)) (.le (.tmp 8) (.lit 2147483647))) (.appS 0 [(.tmp 3)] [])))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((tick₅_spec.pre [Value.unit] (μ)) ∧ (∀ t0 : Value, True → (∀ t1 : Store, (tick₅_spec.post [Value.unit] (μ) t0 (t1)) → ((reset₂₈_spec.pre [Value.unit] (t1)) ∧ (∀ t2 : Value, True → (∀ t3 : Store, (reset₂₈_spec.post [Value.unit] (t1) t2 (t3)) → ((Outcome.isOk (derefV t3 (Value.ref 0)) = true) ∧ (∀ t4 : Value, ((derefV t3 (Value.ref 0)) = .ok t4) → ((Outcome.isOk (derefV t3 (Value.ref 1)) = true) ∧ (∀ t5 : Value, ((derefV t3 (Value.ref 1)) = .ok t5) → ((Value.isInt t4 = true) ∧ (∀ t6 : Int, (t4 = (Value.int t6)) → ((Value.isInt t5 = true) ∧ (∀ t7 : Int, (t5 = (Value.int t7)) → (∀ t8 : Int, (t8 = (t6 + t7)) → ((((-2147483648 : Int) ≤ t8) ∧ (t8 ≤ (2147483647 : Int))) ∧ True))))))))))))))))
  subst hμ
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, reset₂₈_spec, tick₅_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (tick ()) in (let _ = (reset ()) in (let %r = (!count + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨35, "_"⟩ (.app (.var ⟨5, "tick"⟩) .unit) (.letin ⟨36, "_"⟩ (.app (.var ⟨28, "reset"⟩) .unit) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "count"⟩)) (.deref (.var ⟨1, "total"⟩))) (.letin ⟨37, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨33, "twice"⟩, twice₃₃_fn.clos), (⟨28, "reset"⟩, reset₂₈_fn.clos), (⟨17, "bump"⟩, bump₁₇_fn.clos), (⟨10, "add"⟩, add₁₀_fn.clos), (⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))] [[(.int 10)], [(.int 0)]] :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₃₃_fn, reset₂₈_fn, bump₁₇_fn, add₁₀_fn, tick₅_fn]) (.cons (.cons (.cons (.cons (.cons .nil tick₅_body) add₁₀_body) bump₁₇_body) reset₂₈_body) twice₃₃_body) top1_wp
