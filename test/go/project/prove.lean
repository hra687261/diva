import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 20 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], μ => ∃ (total₂₁ : Int) (i₂₂ : Int) («mathx.Calls₀» : Int), μ[0]? = some [.int «mathx.Calls₀»] ∧ arg0 = .int total₂₁ ∧ arg1 = .int i₂₂ ∧ (isSInt64 total₂₁) ∧ (isSInt64 i₂₂) ∧ (isSInt64 «mathx.Calls₀»)
        | _, _ => False
      post := fun _ _ res μ' => ∃ (result : Int) («mathx.Calls₀» : Int), μ'[0]? = some [.int «mathx.Calls₀»] ∧ res = .int result ∧ (isSInt64 «mathx.Calls₀») }
  | _ => none

/-- The contract of `mathx.Add`. -/
def mathx.Add₆_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], μ => ∃ (a₁ : Int) (b₂ : Int) («mathx.Calls₀» : Int), μ[0]? = some [.int «mathx.Calls₀»] ∧ arg0 = .int a₁ ∧ arg1 = .int b₂ ∧ (isSInt64 «mathx.Calls₀») ∧ (isSInt64 a₁) ∧ (isSInt64 b₂) ∧ (a₁ ≥ 0) ∧ (b₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, μ' => ∃ (a₁ : Int) (b₂ : Int) («%result₇» : Int) («mathx.Calls₀» : Int), μ'[0]? = some [.int «mathx.Calls₀»] ∧ arg0 = .int a₁ ∧ arg1 = .int b₂ ∧ res = .int «%result₇» ∧ (isSInt64 «mathx.Calls₀») ∧ (isSInt64 «%result₇»)
      | _, _, _, _ => False }

/-- `let mathx.Add a b = ...`, with its contract. -/
def mathx.Add₆_fn : RecFun where
  name := ⟨6, "mathx.Add"⟩
  recursive := false
  x := ⟨1, "a"⟩
  rest := [⟨2, "b"⟩]
  body := (.letin ⟨4, "_"⟩ (.assign (.var ⟨0, "mathx.Calls"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "mathx.Calls"⟩)) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "a"⟩) (.var ⟨2, "b"⟩)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨0, "mathx.Calls"⟩, (.ref 0))]
  spec := mathx.Add₆_spec

/-- The result of `mathx.Add` is an integer. -/
theorem mathx.Add₆_gives : mathx.Add₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [mathx.Add₆_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `mathx.Add`. If the proof fails, write one by hand. -/
theorem mathx.Add₆_body : mathx.Add₆_fn.BodyOk loopContracts [mathx.Add₆_fn] := by
  intro va0 va1 μ ⟨a₁, b₂, «mathx.Calls₀», hg0, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body_st [⟨1, "a"⟩, ⟨2, "b"⟩] [] [] [(⟨0, "mathx.Calls"⟩, 0)]
    (fun («%result₇_v» : Value) (μ' : Store) => ∃ («%result₇» : Int), «%result₇_v» = .int «%result₇» ∧ ∃ («mathx.Calls₀» : Int), μ'[0]? = some [.int «mathx.Calls₀»] ∧ (isSInt64 «mathx.Calls₀») ∧ (isSInt64 «%result₇»))
    [(⟨6, "mathx.Add"⟩, none)] [.value] [] [] true
    (.and (.ok .init (.deref (.ref 0))) (.forallVal (.gives .init (.deref (.ref 0)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.forallInt (.eq (.tmp 2) (.add (.tmp 1) (.lit 1))) (.and (.and (.le (.lit (-9223372036854775808)) (.tmp 2)) (.le (.tmp 2) (.lit 9223372036854775807))) (.and (.ok .init (.assign (.ref 0) (.int (.tmp 2)))) (.forallInt (.eq (.tmp 3) (.add (.var ⟨1, "a"⟩) (.var ⟨2, "b"⟩))) (.and (.and (.le (.lit (-9223372036854775808)) (.tmp 3)) (.le (.tmp 3) (.lit 9223372036854775807))) (.appS 0 [(.after .init (.assign (.ref 0) (.int (.tmp 2))))] [(.int (.tmp 3))]))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₇», hres, w0, hc0, h⟩ => .intro a₁ (.intro b₂ (.intro «%result₇» (.intro w0 (⟨hc0, rfl, rfl, hres, h⟩)))))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 0)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 0)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 + (1 : Int))) → ((((-9223372036854775808 : Int) ≤ t2) ∧ (t2 ≤ (9223372036854775807 : Int))) ∧ ((Outcome.isOk (assignV μ (Value.ref 0) (Value.int t2)).1 = true) ∧ (∀ t3 : Int, (t3 = (a₁ + b₂)) → ((((-9223372036854775808 : Int) ≤ t3) ∧ (t3 ≤ (9223372036854775807 : Int))) ∧ (∃ («%result₇» : Int), (Value.int t3) = .int «%result₇» ∧ ∃ («mathx.Calls₀» : Int), (assignV μ (Value.ref 0) (Value.int t2)).2[0]? = some [.int «mathx.Calls₀»] ∧ (isSInt64 «mathx.Calls₀») ∧ (isSInt64 «%result₇»))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `mathx.Add` meets its contract: every call of `mathx.Add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem mathx.Add₆_correct : mathx.Add₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [mathx.Add₆_fn]) (.cons .nil mathx.Add₆_body) (by simp)

/-- The contract of `twice`. -/
def twice₁₀_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (x₈ : Int) («mathx.Calls₀» : Int), μ[0]? = some [.int «mathx.Calls₀»] ∧ arg0 = .int x₈ ∧ (isSInt64 «mathx.Calls₀») ∧ (isSInt64 x₈)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₈ : Int) (result : Int) («mathx.Calls₀» : Int), μ'[0]? = some [.int «mathx.Calls₀»] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₈ ∧ res = .int result ∧ (isSInt64 «mathx.Calls₀») ∧ (isSInt64 result)
      | _, _, _, _ => False }

/-- `let twice x = ...`, without a contract: it gets the empty contract. Its proof
    says that `twice` doesn't fail on integers. -/
def twice₁₀_fn : RecFun where
  name := ⟨10, "twice"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .mul (.int 2) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨6, "mathx.Add"⟩, mathx.Add₆_fn.clos), (⟨0, "mathx.Calls"⟩, (.ref 0))]
  spec := twice₁₀_spec

/-- The result of `twice` is an integer. -/
theorem twice₁₀_gives : twice₁₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [twice₁₀_spec] at h
  split at h
  · obtain ⟨_, r, _, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₀_body : twice₁₀_fn.BodyOk loopContracts [twice₁₀_fn, mathx.Add₆_fn] := by
  intro va μ ⟨x₈, «mathx.Calls₀», hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨8, "x"⟩] [] [] [(⟨0, "mathx.Calls"⟩, 0)]
    (fun (result_v : Value) (μ' : Store) => ∃ (result : Int), result_v = .int result ∧ ∃ («mathx.Calls₀» : Int), μ'[0]? = some [.int «mathx.Calls₀»] ∧ μ'[0]? = μ[0]? ∧ (isSInt64 «mathx.Calls₀») ∧ (isSInt64 result))
    [(⟨10, "twice"⟩, none), (⟨6, "mathx.Add"⟩, none)] [.value, .value] [] [] true
    (.forallInt (.eq (.tmp 0) (.mul (.lit 2) (.var ⟨8, "x"⟩))) (.and (.and (.le (.lit (-9223372036854775808)) (.tmp 0)) (.le (.tmp 0) (.lit 9223372036854775807))) (.appS 0 [.init] [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result, hres, w0, hc0, hf0, h⟩ => .intro x₈ (.intro result (.intro w0 (⟨hc0, hf0, rfl, hres, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = ((2 : Int) * x₈)) → ((((-9223372036854775808 : Int) ≤ t0) ∧ (t0 ≤ (9223372036854775807 : Int))) ∧ (∃ (result : Int), (Value.int t0) = .int result ∧ ∃ («mathx.Calls₀» : Int), μ[0]? = some [.int «mathx.Calls₀»] ∧ μ[0]? = μ[0]? ∧ (isSInt64 «mathx.Calls₀») ∧ (isSInt64 result)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₀_correct : twice₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₀_fn, mathx.Add₆_fn]) (.cons (.cons .nil mathx.Add₆_body) twice₁₀_body) (by simp)

/-- The contract on the store of a loop of a top-level expression, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop20_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨20, "%loop"⟩ []

/-- `loop20_sspec` says what the contract of the loop says. -/
theorem loop20_link :
    (Vc.LocalSpec.store loop20_sspec).LocalLink loopContracts ⟨20, "%loop"⟩ [] [.int, .int] .int := by
  refine Vc.StoreSpec.ofContract_link rfl (fun _ _ _ => rfl) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0, arg1] =>
      obtain ⟨_, _, _, _, harg0, harg1, _⟩ := h
      exact ⟨⟨_, harg0⟩, ⟨_, harg1⟩, trivial⟩
    | [] | [_] | _ :: _ :: _ :: _ => exact h.elim
  · intro _ vs μ v μ' h
    simp only [Vc.ResKind.Fits] at h ⊢
    grind


/-- The proof obligation of the top-level expression `(let total = 0 in (let i = 0 in (let rec %loop total = (fun i -> (if (i < 3) then (let total = ((mathx.Add total) (twice i)) in (let i = (let %r = (i + 1) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r)) in ((%loop total) i))) else (let %call = () in (let total = total in (let i = i in (let _ = (mathx.Calls := (let %r = (!mathx.Calls + 1) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))) in (if (total > 100) then (let _ = (assert false) in ()) else (let %r = (total + !mathx.Calls) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))))))))) in ((%loop total) i))))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp loopContracts [twice₁₀_fn, mathx.Add₆_fn] (.letin ⟨11, "total"⟩ (.int 0) (.letin ⟨12, "i"⟩ (.int 0) (.letrec ⟨20, "%loop"⟩ ⟨21, "total"⟩ (.lam ⟨22, "i"⟩ (.ite (.binop .lt (.var ⟨22, "i"⟩) (.int 3)) (.letin ⟨23, "total"⟩ (.app (.app (.var ⟨6, "mathx.Add"⟩) (.var ⟨21, "total"⟩)) (.app (.var ⟨10, "twice"⟩) (.var ⟨22, "i"⟩))) (.letin ⟨25, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨22, "i"⟩) (.int 1)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨20, "%loop"⟩) (.var ⟨23, "total"⟩)) (.var ⟨25, "i"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨13, "total"⟩ (.var ⟨21, "total"⟩) (.letin ⟨14, "i"⟩ (.var ⟨22, "i"⟩) (.letin ⟨16, "_"⟩ (.assign (.var ⟨0, "mathx.Calls"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "mathx.Calls"⟩)) (.int 1)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.ite (.binop .gt (.var ⟨13, "total"⟩) (.int 100)) (.letin ⟨17, "_"⟩ (.assert (.bool false)) .unit) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨13, "total"⟩) (.deref (.var ⟨0, "mathx.Calls"⟩))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))))) (.app (.app (.var ⟨20, "%loop"⟩) (.var ⟨11, "total"⟩)) (.var ⟨12, "i"⟩))))) (fun _ _ => True) [(⟨10, "twice"⟩, twice₁₀_fn.clos), (⟨6, "mathx.Add"⟩, mathx.Add₆_fn.clos), (⟨0, "mathx.Calls"⟩, (.ref 0))] [[(.int 0)]] := by
  generalize hμ : ([[(.int 0)]] : Store) = μ
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "mathx.Calls"⟩, 0)] (fun _ => True) [(⟨10, "twice"⟩, some 1), (⟨6, "mathx.Add"⟩, some 2)] [.int, .int] [.store loop20_sspec] [(⟨20, "%loop"⟩, ⟨2, [], [.int, .int], true, .int⟩)]
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.and (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 5 [(.tmp 2)] [(.int (.tmp 3)), (.int (.tmp 4))]) (.and (.imp (.lt (.tmp 4) (.lit 3)) (.appS 1 [(.tmp 2)] [(.int (.tmp 4))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 4) (.lit 3)) (.appS 2 [(.tmp 2), (.tmp 6)] [(.int (.tmp 4)), (.int (.tmp 5))])) (.and (.imp (.lt (.tmp 4) (.lit 3)) (.appS 3 [(.tmp 6)] [(.int (.tmp 3)), (.int (.tmp 5))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 4) (.lit 3)) (.appS 4 [(.tmp 6), (.tmp 8)] [(.int (.tmp 3)), (.int (.tmp 5)), (.int (.tmp 7))])) (.forallInt (.imp (.lt (.tmp 4) (.lit 3)) (.eq (.tmp 9) (.tmp 7))) (.forallInt (.imp (.lt (.tmp 4) (.lit 3)) (.eq (.tmp 10) (.add (.tmp 4) (.lit 1)))) (.and (.imp (.lt (.tmp 4) (.lit 3)) (.and (.le (.lit (-9223372036854775808)) (.tmp 10)) (.le (.tmp 10) (.lit 9223372036854775807)))) (.forallInt (.imp (.lt (.tmp 4) (.lit 3)) (.eq (.tmp 11) (.tmp 10))) (.and (.imp (.lt (.tmp 4) (.lit 3)) (.appS 5 [(.tmp 8)] [(.int (.tmp 9)), (.int (.tmp 11))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 4) (.lit 3)) (.appS 6 [(.tmp 8), (.tmp 13)] [(.int (.tmp 9)), (.int (.tmp 11)), (.int (.tmp 12))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 3))) (.eq (.tmp 14) (.tmp 3))) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 3))) (.eq (.tmp 15) (.tmp 4))) (.and (.imp (.not (.lt (.tmp 4) (.lit 3))) (.ok (.tmp 2) (.deref (.ref 0)))) (.forallVal (.imp (.not (.lt (.tmp 4) (.lit 3))) (.gives (.tmp 2) (.deref (.ref 0)) (.tmp 16))) (.and (.imp (.not (.lt (.tmp 4) (.lit 3))) (.isInt (.tmp 16))) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 3))) (.veq (.tmp 16) (.int (.tmp 17)))) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 3))) (.eq (.tmp 18) (.add (.tmp 17) (.lit 1)))) (.and (.imp (.not (.lt (.tmp 4) (.lit 3))) (.and (.le (.lit (-9223372036854775808)) (.tmp 18)) (.le (.tmp 18) (.lit 9223372036854775807)))) (.and (.imp (.not (.lt (.tmp 4) (.lit 3))) (.ok (.tmp 2) (.assign (.ref 0) (.int (.tmp 18))))) (.and (.imp (.not (.lt (.tmp 4) (.lit 3))) (.not (.lt (.lit 100) (.tmp 14)))) (.and (.imp (.not (.lt (.tmp 4) (.lit 3))) (.imp (.not (.lt (.lit 100) (.tmp 14))) (.ok (.after (.tmp 2) (.assign (.ref 0) (.int (.tmp 18)))) (.deref (.ref 0))))) (.forallVal (.imp (.not (.lt (.tmp 4) (.lit 3))) (.imp (.not (.lt (.lit 100) (.tmp 14))) (.gives (.after (.tmp 2) (.assign (.ref 0) (.int (.tmp 18)))) (.deref (.ref 0)) (.tmp 19)))) (.and (.imp (.not (.lt (.tmp 4) (.lit 3))) (.imp (.not (.lt (.lit 100) (.tmp 14))) (.isInt (.tmp 19)))) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 3))) (.imp (.not (.lt (.lit 100) (.tmp 14))) (.veq (.tmp 19) (.int (.tmp 20))))) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 3))) (.imp (.not (.lt (.lit 100) (.tmp 14))) (.eq (.tmp 21) (.add (.tmp 14) (.tmp 20))))) (.and (.imp (.not (.lt (.tmp 4) (.lit 3))) (.imp (.not (.lt (.lit 100) (.tmp 14))) (.and (.le (.lit (-9223372036854775808)) (.tmp 21)) (.le (.tmp 21) (.lit 9223372036854775807))))) (.forallVal (.imp (.not (.lt (.tmp 4) (.lit 3))) (.and (.imp (.lt (.lit 100) (.tmp 14)) (.veq (.tmp 22) .unit)) (.imp (.not (.lt (.lit 100) (.tmp 14))) (.veq (.tmp 22) (.int (.tmp 21)))))) (.and (.imp (.not (.lt (.tmp 4) (.lit 3))) (.isInt (.tmp 22))) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 3))) (.veq (.tmp 22) (.int (.tmp 23)))) (.forallInt (.and (.imp (.lt (.tmp 4) (.lit 3)) (.eq (.tmp 24) (.tmp 12))) (.imp (.not (.lt (.tmp 4) (.lit 3))) (.eq (.tmp 24) (.tmp 23)))) (.forallStore (.and (.imp (.lt (.tmp 4) (.lit 3)) (.seq (.tmp 25) (.tmp 13))) (.imp (.not (.lt (.tmp 4) (.lit 3))) (.seq (.tmp 25) (.after (.tmp 2) (.assign (.ref 0) (.int (.tmp 18))))))) (.appS 6 [(.tmp 2), (.tmp 25)] [(.int (.tmp 3)), (.int (.tmp 4)), (.int (.tmp 24))]))))))))))))))))))))))))))))))))))))))) (.and (.appS 5 [.init] [(.int (.tmp 0)), (.int (.tmp 1))]) (.forallInt .tt (.forallStore (.appS 6 [.init, (.tmp 3)] [(.int (.tmp 0)), (.int (.tmp 1)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨twice₁₀_gives, mathx.Add₆_gives, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop20_link⟩, trivial⟩) (fun _ _ _ => trivial)
  kernel_show (∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((∀ t2 : Store, True → (∀ t3 : Int, True → (∀ t4 : Int, True → ((loop20_sspec.pre (t2) [(Value.int t3), (Value.int t4)]) → (((t4 < (3 : Int)) → (twice₁₀_spec.pre [(Value.int t4)] (t2))) ∧ (∀ t5 : Int, True → (∀ t6 : Store, ((t4 < (3 : Int)) → (twice₁₀_spec.post [(Value.int t4)] (t2) (Value.int t5) (t6))) → (((t4 < (3 : Int)) → (mathx.Add₆_spec.pre [(Value.int t3), (Value.int t5)] (t6))) ∧ (∀ t7 : Int, True → (∀ t8 : Store, ((t4 < (3 : Int)) → (mathx.Add₆_spec.post [(Value.int t3), (Value.int t5)] (t6) (Value.int t7) (t8))) → (∀ t9 : Int, ((t4 < (3 : Int)) → (t9 = t7)) → (∀ t10 : Int, ((t4 < (3 : Int)) → (t10 = (t4 + (1 : Int)))) → (((t4 < (3 : Int)) → (((-9223372036854775808 : Int) ≤ t10) ∧ (t10 ≤ (9223372036854775807 : Int)))) ∧ (∀ t11 : Int, ((t4 < (3 : Int)) → (t11 = t10)) → (((t4 < (3 : Int)) → (loop20_sspec.pre (t8) [(Value.int t9), (Value.int t11)])) ∧ (∀ t12 : Int, True → (∀ t13 : Store, ((t4 < (3 : Int)) → (loop20_sspec.post (t8) (t13) [(Value.int t9), (Value.int t11), (Value.int t12)])) → (∀ t14 : Int, ((¬ (t4 < (3 : Int))) → (t14 = t3)) → (∀ t15 : Int, ((¬ (t4 < (3 : Int))) → (t15 = t4)) → (((¬ (t4 < (3 : Int))) → (Outcome.isOk (derefV t2 (Value.ref 0)) = true)) ∧ (∀ t16 : Value, ((¬ (t4 < (3 : Int))) → ((derefV t2 (Value.ref 0)) = .ok t16)) → (((¬ (t4 < (3 : Int))) → (Value.isInt t16 = true)) ∧ (∀ t17 : Int, ((¬ (t4 < (3 : Int))) → (t16 = (Value.int t17))) → (∀ t18 : Int, ((¬ (t4 < (3 : Int))) → (t18 = (t17 + (1 : Int)))) → (((¬ (t4 < (3 : Int))) → (((-9223372036854775808 : Int) ≤ t18) ∧ (t18 ≤ (9223372036854775807 : Int)))) ∧ (((¬ (t4 < (3 : Int))) → (Outcome.isOk (assignV t2 (Value.ref 0) (Value.int t18)).1 = true)) ∧ (((¬ (t4 < (3 : Int))) → (¬ ((100 : Int) < t14))) ∧ (((¬ (t4 < (3 : Int))) → ((¬ ((100 : Int) < t14)) → (Outcome.isOk (derefV (assignV t2 (Value.ref 0) (Value.int t18)).2 (Value.ref 0)) = true))) ∧ (∀ t19 : Value, ((¬ (t4 < (3 : Int))) → ((¬ ((100 : Int) < t14)) → ((derefV (assignV t2 (Value.ref 0) (Value.int t18)).2 (Value.ref 0)) = .ok t19))) → (((¬ (t4 < (3 : Int))) → ((¬ ((100 : Int) < t14)) → (Value.isInt t19 = true))) ∧ (∀ t20 : Int, ((¬ (t4 < (3 : Int))) → ((¬ ((100 : Int) < t14)) → (t19 = (Value.int t20)))) → (∀ t21 : Int, ((¬ (t4 < (3 : Int))) → ((¬ ((100 : Int) < t14)) → (t21 = (t14 + t20)))) → (((¬ (t4 < (3 : Int))) → ((¬ ((100 : Int) < t14)) → (((-9223372036854775808 : Int) ≤ t21) ∧ (t21 ≤ (9223372036854775807 : Int))))) ∧ (∀ t22 : Value, ((¬ (t4 < (3 : Int))) → ((((100 : Int) < t14) → (t22 = Value.unit)) ∧ ((¬ ((100 : Int) < t14)) → (t22 = (Value.int t21))))) → (((¬ (t4 < (3 : Int))) → (Value.isInt t22 = true)) ∧ (∀ t23 : Int, ((¬ (t4 < (3 : Int))) → (t22 = (Value.int t23))) → (∀ t24 : Int, (((t4 < (3 : Int)) → (t24 = t12)) ∧ ((¬ (t4 < (3 : Int))) → (t24 = t23))) → (∀ t25 : Store, (((t4 < (3 : Int)) → (t25 = t13)) ∧ ((¬ (t4 < (3 : Int))) → (t25 = (assignV t2 (Value.ref 0) (Value.int t18)).2))) → (loop20_sspec.post (t2) (t25) [(Value.int t3), (Value.int t4), (Value.int t24)]))))))))))))))))))))))))))))))))))))))) ∧ ((loop20_sspec.pre (μ) [(Value.int t0), (Value.int t1)]) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (loop20_sspec.post (μ) (t3) [(Value.int t0), (Value.int t1), (Value.int t2)]) → True))))))
  subst hμ
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop20_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, twice₁₀_spec, mathx.Add₆_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let total = 0 in (let i = 0 in (let rec %loop total = (fun i -> (if (i < 3) then (let total = ((mathx.Add total) (twice i)) in (let i = (let %r = (i + 1) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r)) in ((%loop total) i))) else (let %call = () in (let total = total in (let i = i in (let _ = (mathx.Calls := (let %r = (!mathx.Calls + 1) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))) in (if (total > 100) then (let _ = (assert false) in ()) else (let %r = (total + !mathx.Calls) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))))))))) in ((%loop total) i))))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨11, "total"⟩ (.int 0) (.letin ⟨12, "i"⟩ (.int 0) (.letrec ⟨20, "%loop"⟩ ⟨21, "total"⟩ (.lam ⟨22, "i"⟩ (.ite (.binop .lt (.var ⟨22, "i"⟩) (.int 3)) (.letin ⟨23, "total"⟩ (.app (.app (.var ⟨6, "mathx.Add"⟩) (.var ⟨21, "total"⟩)) (.app (.var ⟨10, "twice"⟩) (.var ⟨22, "i"⟩))) (.letin ⟨25, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨22, "i"⟩) (.int 1)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨20, "%loop"⟩) (.var ⟨23, "total"⟩)) (.var ⟨25, "i"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨13, "total"⟩ (.var ⟨21, "total"⟩) (.letin ⟨14, "i"⟩ (.var ⟨22, "i"⟩) (.letin ⟨16, "_"⟩ (.assign (.var ⟨0, "mathx.Calls"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "mathx.Calls"⟩)) (.int 1)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.ite (.binop .gt (.var ⟨13, "total"⟩) (.int 100)) (.letin ⟨17, "_"⟩ (.assert (.bool false)) .unit) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨13, "total"⟩) (.deref (.var ⟨0, "mathx.Calls"⟩))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))))) (.app (.app (.var ⟨20, "%loop"⟩) (.var ⟨11, "total"⟩)) (.var ⟨12, "i"⟩))))) (fun _ _ => True) [(⟨10, "twice"⟩, twice₁₀_fn.clos), (⟨6, "mathx.Add"⟩, mathx.Add₆_fn.clos), (⟨0, "mathx.Calls"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₀_fn, mathx.Add₆_fn]) (.cons (.cons .nil mathx.Add₆_body) twice₁₀_body) top1_wp
