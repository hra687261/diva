import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 15 => some <| fun _ => {
      pre := fun
        | [arg0], μ => ∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .unit ∧ (total₁ ≥ 0) ∧ (isSInt32 count₀) ∧ (isSInt32 total₁)
        | _, _ => False
      post := fun _ μ _ μ' => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[0]? = μ[0]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (total₁ = 0) }
  | _ => none

/-- `let tick _ = ...`, with its contract. -/
def tick₅_fn : RecFun where
  name := ⟨5, "tick"⟩
  recursive := false
  x := ⟨2, "_"⟩
  body := (.letin ⟨4, "_"⟩ (.assign (.var ⟨0, "count"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "count"⟩)) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit)
  ρ := [(⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ ((0 ≤ count₀) ∧ (count₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[1]? = μ[1]? ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (count₀ ≥ 1)
      | _, _, _, _ => False }

/-- The proof obligation of `tick`. If the proof fails, write one by hand. -/
theorem tick₅_body : tick₅_fn.BodyOk loopContracts [tick₅_fn] := by
  intro va μ ⟨count₀, total₁, hg0, hg1, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "count"⟩, 0), (⟨1, "total"⟩, 1)]
    (fun μ' : Store => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[1]? = μ[1]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (count₀ ≥ 1))
    [(⟨5, "tick"⟩, none)] [] []
    (.and (.ok .init (.deref (.ref 0))) (.forallVal (.gives .init (.deref (.ref 0)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.forallInt (.eq (.tmp 2) (.add (.tmp 1) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.and (.ok .init (.assign (.ref 0) (.int (.tmp 2)))) (.appS 0 [(.after .init (.assign (.ref 0) (.int (.tmp 2))))] []))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨w0, w1, hc0, hc1, hf0, h⟩ => .intro w0 (.intro w1 (⟨hc0, hc1, hf0, rfl, h⟩)))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 0)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 0)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 + (1 : Int))) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (assignV μ (Value.ref 0) (Value.int t2)).1 = true) ∧ (∃ (count₀ : Int) (total₁ : Int), (assignV μ (Value.ref 0) (Value.int t2)).2[0]? = some [.int count₀] ∧ (assignV μ (Value.ref 0) (Value.int t2)).2[1]? = some [.int total₁] ∧ (assignV μ (Value.ref 0) (Value.int t2)).2[1]? = μ[1]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (count₀ ≥ 1))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `tick` meets its contract: every call of `tick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tick₅_correct : tick₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tick₅_fn]) (.cons .nil tick₅_body) (by simp)

/-- `let add v = ...`, with its contract. -/
def add₁₀_fn : RecFun where
  name := ⟨10, "add"⟩
  recursive := false
  x := ⟨7, "v"⟩
  body := (.letin ⟨9, "_"⟩ (.assign (.var ⟨1, "total"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨1, "total"⟩)) (.var ⟨7, "v"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.deref (.var ⟨1, "total"⟩)))
  ρ := [(⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (v₇ : Int) (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .int v₇ ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (isSInt32 v₇) ∧ ((0 ≤ v₇) ∧ ((v₇ ≤ 100) ∧ ((0 ≤ total₁) ∧ (total₁ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (v₇ : Int) (result₁₁ : Int) (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int v₇ ∧ res = .int result₁₁ ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (isSInt32 result₁₁) ∧ (result₁₁ = total₁)
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₁₀_body : add₁₀_fn.BodyOk loopContracts [add₁₀_fn, tick₅_fn] := by
  intro va μ ⟨v₇, count₀, total₁, hg0, hg1, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨7, "v"⟩] [] [] [(⟨0, "count"⟩, 0), (⟨1, "total"⟩, 1)]
    (fun (result₁₁ : Int) (μ' : Store) => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[0]? = μ[0]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (isSInt32 result₁₁) ∧ (result₁₁ = total₁))
    [(⟨10, "add"⟩, none), (⟨5, "tick"⟩, none)] [] []
    (.and (.ok .init (.deref (.ref 1))) (.forallVal (.gives .init (.deref (.ref 1)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.forallInt (.eq (.tmp 2) (.add (.tmp 1) (.var ⟨7, "v"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.and (.ok .init (.assign (.ref 1) (.int (.tmp 2)))) (.and (.ok (.after .init (.assign (.ref 1) (.int (.tmp 2)))) (.deref (.ref 1))) (.forallVal (.gives (.after .init (.assign (.ref 1) (.int (.tmp 2)))) (.deref (.ref 1)) (.tmp 3)) (.and (.isInt (.tmp 3)) (.forallInt (.veq (.tmp 3) (.int (.tmp 4))) (.appS 0 [(.after .init (.assign (.ref 1) (.int (.tmp 2))))] [(.int (.tmp 4))]))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun r _ ⟨w0, w1, hc0, hc1, hf0, h⟩ => .intro v₇ (.intro r (.intro w0 (.intro w1 (⟨hc0, hc1, hf0, rfl, rfl, h⟩)))))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 1)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 1)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 + v₇)) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (assignV μ (Value.ref 1) (Value.int t2)).1 = true) ∧ ((Outcome.isOk (derefV (assignV μ (Value.ref 1) (Value.int t2)).2 (Value.ref 1)) = true) ∧ (∀ t3 : Value, ((derefV (assignV μ (Value.ref 1) (Value.int t2)).2 (Value.ref 1)) = .ok t3) → ((Value.isInt t3 = true) ∧ (∀ t4 : Int, (t3 = (Value.int t4)) → (∃ (count₀ : Int) (total₁ : Int), (assignV μ (Value.ref 1) (Value.int t2)).2[0]? = some [.int count₀] ∧ (assignV μ (Value.ref 1) (Value.int t2)).2[1]? = some [.int total₁] ∧ (assignV μ (Value.ref 1) (Value.int t2)).2[0]? = μ[0]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (isSInt32 t4) ∧ (t4 = total₁))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₁₀_correct : add₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [add₁₀_fn, tick₅_fn]) (.cons (.cons .nil tick₅_body) add₁₀_body) (by simp)

/-- `let reset _ = ...`, with its contract. -/
def reset₂₁_fn : RecFun where
  name := ⟨21, "reset"⟩
  recursive := false
  x := ⟨12, "_"⟩
  body := (.letrec ⟨15, "%loop"⟩ ⟨16, "_"⟩ (.ite (.binop .ne (.deref (.var ⟨1, "total"⟩)) (.int 0)) (.letin ⟨20, "_"⟩ (.ite (.binop .gt (.deref (.var ⟨1, "total"⟩)) (.int 0)) (.letin ⟨18, "_"⟩ (.assign (.var ⟨1, "total"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.deref (.var ⟨1, "total"⟩)) (.int 1)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit) (.letin ⟨19, "_"⟩ (.assign (.var ⟨1, "total"⟩) (.int 0)) .unit)) (.app (.var ⟨15, "%loop"⟩) .unit)) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨13, "_"⟩ .unit .unit))) (.app (.var ⟨15, "%loop"⟩) .unit))
  ρ := [(⟨10, "add"⟩, add₁₀_fn.clos), (⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (total₁ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[0]? = μ[0]? ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (total₁ = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `reset`. If the proof fails, write one by hand. -/
theorem reset₂₁_body : reset₂₁_fn.BodyOk loopContracts [reset₂₁_fn, add₁₀_fn, tick₅_fn] := by
  intro va μ ⟨count₀, total₁, hg0, hg1, hva, hpre⟩
  subst hva
  simp [reset₂₁_fn, add₁₀_fn, tick₅_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams, hg0, hg1] at hpre ⊢
  all_goals split_subst_omega

/-- `reset` meets its contract: every call of `reset` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem reset₂₁_correct : reset₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [reset₂₁_fn, add₁₀_fn, tick₅_fn]) (.cons (.cons (.cons .nil tick₅_body) add₁₀_body) reset₂₁_body) (by simp)

/-- `let twice _ = ...`, with its contract. -/
def twice₂₆_fn : RecFun where
  name := ⟨26, "twice"⟩
  recursive := false
  x := ⟨23, "_"⟩
  body := (.letin ⟨24, "_"⟩ (.app (.var ⟨5, "tick"⟩) .unit) (.letin ⟨25, "_"⟩ (.app (.var ⟨5, "tick"⟩) .unit) .unit))
  ρ := [(⟨21, "reset"⟩, reset₂₁_fn.clos), (⟨10, "add"⟩, add₁₀_fn.clos), (⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ ((0 ≤ count₀) ∧ (count₀ < 50))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[1]? = μ[1]? ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁)
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₆_body : twice₂₆_fn.BodyOk loopContracts [twice₂₆_fn, reset₂₁_fn, add₁₀_fn, tick₅_fn] := by
  intro va μ ⟨count₀, total₁, hg0, hg1, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "count"⟩, 0), (⟨1, "total"⟩, 1)]
    (fun μ' : Store => ∃ (count₀ : Int) (total₁ : Int), μ'[0]? = some [.int count₀] ∧ μ'[1]? = some [.int total₁] ∧ μ'[1]? = μ[1]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁))
    [(⟨26, "twice"⟩, none), (⟨21, "reset"⟩, none), (⟨10, "add"⟩, none), (⟨5, "tick"⟩, some 1)] [] []
    (.and (.appS 7 [.init] [.unit]) (.forallVal .tt (.forallStore (.appS 8 [.init, (.tmp 1)] [.unit, (.tmp 0)]) (.and (.appS 7 [(.tmp 1)] [.unit]) (.forallVal .tt (.forallStore (.appS 8 [(.tmp 1), (.tmp 3)] [.unit, (.tmp 2)]) (.appS 0 [(.tmp 3)] [])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) trivial
    (fun _ _ ⟨w0, w1, hc0, hc1, hf0, h⟩ => .intro w0 (.intro w1 (⟨hc0, hc1, hf0, rfl, h⟩)))
  kernel_show (((∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ Value.unit = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ ((0 ≤ count₀) ∧ (count₀ < 100))) ∧ (∀ t0 : Value, True → (∀ t1 : Store, (∃ (count₀ : Int) (total₁ : Int), t1[0]? = some [.int count₀] ∧ t1[1]? = some [.int total₁] ∧ t1[1]? = μ[1]? ∧ Value.unit = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (count₀ ≥ 1)) → ((∃ (count₀ : Int) (total₁ : Int), t1[0]? = some [.int count₀] ∧ t1[1]? = some [.int total₁] ∧ Value.unit = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ ((0 ≤ count₀) ∧ (count₀ < 100))) ∧ (∀ t2 : Value, True → (∀ t3 : Store, (∃ (count₀ : Int) (total₁ : Int), t3[0]? = some [.int count₀] ∧ t3[1]? = some [.int total₁] ∧ t3[1]? = t1[1]? ∧ Value.unit = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (count₀ ≥ 1)) → (∃ (count₀ : Int) (total₁ : Int), t3[0]? = some [.int count₀] ∧ t3[1]? = some [.int total₁] ∧ t3[1]? = μ[1]? ∧ (isSInt32 count₀) ∧ (isSInt32 total₁)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₆_correct : twice₂₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₆_fn, reset₂₁_fn, add₁₀_fn, tick₅_fn]) (.cons (.cons (.cons (.cons .nil tick₅_body) add₁₀_body) reset₂₁_body) twice₂₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (tick ()) in (let _ = (reset ()) in (let %r = (!count + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp loopContracts [twice₂₆_fn, reset₂₁_fn, add₁₀_fn, tick₅_fn] (.letin ⟨28, "_"⟩ (.app (.var ⟨5, "tick"⟩) .unit) (.letin ⟨29, "_"⟩ (.app (.var ⟨21, "reset"⟩) .unit) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "count"⟩)) (.deref (.var ⟨1, "total"⟩))) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨26, "twice"⟩, twice₂₆_fn.clos), (⟨21, "reset"⟩, reset₂₁_fn.clos), (⟨10, "add"⟩, add₁₀_fn.clos), (⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))] [[(.int 10)], [(.int 0)]] := by
  generalize hμ : ([[(.int 10)], [(.int 0)]] : Store) = μ
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "count"⟩, 0), (⟨1, "total"⟩, 1)] (fun _ => True) [(⟨26, "twice"⟩, none), (⟨21, "reset"⟩, some 1), (⟨10, "add"⟩, none), (⟨5, "tick"⟩, some 1)] [] []
    (.and (.appS 7 [.init] [.unit]) (.forallVal .tt (.forallStore (.appS 8 [.init, (.tmp 1)] [.unit, (.tmp 0)]) (.and (.appS 3 [(.tmp 1)] [.unit]) (.forallVal .tt (.forallStore (.appS 4 [(.tmp 1), (.tmp 3)] [.unit, (.tmp 2)]) (.and (.ok (.tmp 3) (.deref (.ref 0))) (.forallVal (.gives (.tmp 3) (.deref (.ref 0)) (.tmp 4)) (.and (.ok (.tmp 3) (.deref (.ref 1))) (.forallVal (.gives (.tmp 3) (.deref (.ref 1)) (.tmp 5)) (.and (.isInt (.tmp 4)) (.forallInt (.veq (.tmp 4) (.int (.tmp 6))) (.and (.isInt (.tmp 5)) (.forallInt (.veq (.tmp 5) (.int (.tmp 7))) (.forallInt (.eq (.tmp 8) (.add (.tmp 6) (.tmp 7))) (.and (.and (.le (.lit (-2147483648)) (.tmp 8)) (.le (.tmp 8) (.lit 2147483647))) (.appS 0 [(.tmp 3)] [])))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((∃ (count₀ : Int) (total₁ : Int), μ[0]? = some [.int count₀] ∧ μ[1]? = some [.int total₁] ∧ Value.unit = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ ((0 ≤ count₀) ∧ (count₀ < 100))) ∧ (∀ t0 : Value, True → (∀ t1 : Store, (∃ (count₀ : Int) (total₁ : Int), t1[0]? = some [.int count₀] ∧ t1[1]? = some [.int total₁] ∧ t1[1]? = μ[1]? ∧ Value.unit = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (count₀ ≥ 1)) → ((∃ (count₀ : Int) (total₁ : Int), t1[0]? = some [.int count₀] ∧ t1[1]? = some [.int total₁] ∧ Value.unit = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (total₁ ≥ 0)) ∧ (∀ t2 : Value, True → (∀ t3 : Store, (∃ (count₀ : Int) (total₁ : Int), t3[0]? = some [.int count₀] ∧ t3[1]? = some [.int total₁] ∧ t3[0]? = t1[0]? ∧ Value.unit = .unit ∧ (isSInt32 count₀) ∧ (isSInt32 total₁) ∧ (total₁ = 0)) → ((Outcome.isOk (derefV t3 (Value.ref 0)) = true) ∧ (∀ t4 : Value, ((derefV t3 (Value.ref 0)) = .ok t4) → ((Outcome.isOk (derefV t3 (Value.ref 1)) = true) ∧ (∀ t5 : Value, ((derefV t3 (Value.ref 1)) = .ok t5) → ((Value.isInt t4 = true) ∧ (∀ t6 : Int, (t4 = (Value.int t6)) → ((Value.isInt t5 = true) ∧ (∀ t7 : Int, (t5 = (Value.int t7)) → (∀ t8 : Int, (t8 = (t6 + t7)) → ((((-2147483648 : Int) ≤ t8) ∧ (t8 ≤ (2147483647 : Int))) ∧ True))))))))))))))))
  subst hμ
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let _ = (tick ()) in (let _ = (reset ()) in (let %r = (!count + !total) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨28, "_"⟩ (.app (.var ⟨5, "tick"⟩) .unit) (.letin ⟨29, "_"⟩ (.app (.var ⟨21, "reset"⟩) .unit) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "count"⟩)) (.deref (.var ⟨1, "total"⟩))) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨26, "twice"⟩, twice₂₆_fn.clos), (⟨21, "reset"⟩, reset₂₁_fn.clos), (⟨10, "add"⟩, add₁₀_fn.clos), (⟨5, "tick"⟩, tick₅_fn.clos), (⟨1, "total"⟩, (.ref 1)), (⟨0, "count"⟩, (.ref 0))] [[(.int 10)], [(.int 0)]] :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₂₆_fn, reset₂₁_fn, add₁₀_fn, tick₅_fn]) (.cons (.cons (.cons (.cons .nil tick₅_body) add₁₀_body) reset₂₁_body) twice₂₆_body) top1_wp
