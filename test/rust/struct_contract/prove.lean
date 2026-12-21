import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 11 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (c₁₂_0 : Int) (c₁₂_1 : Int) (n₇ : Int), arg0 = .record [.int c₁₂_0, .int c₁₂_1] ∧ ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ isSInt32 c₁₂_0 ∧ isSInt32 c₁₂_1 ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000)) ∧ (((0 ≤ c₁₂_0) ∧ (c₁₂_0 ≤ n₇)) ∧ (c₁₂_1 = (2 * c₁₂_0)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₇ : Int) («%result₁₈» : Int), ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ res = .int «%result₁₈» ∧ (isSInt32 «%result₁₈») ∧ («%result₁₈» = (2 * n₇)) }
  | _ => none

/-- The contract of `swap`. -/
def swap₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (p₀_0 : Int) (p₀_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ ((((0 ≤ p₀_0) ∧ (p₀_0 ≤ 100)) ∧ (0 ≤ p₀_1)) ∧ (p₀_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₀_0 : Int) (p₀_1 : Int) («%result₂_0» : Int) («%result₂_1» : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ res = .record [.int «%result₂_0», .int «%result₂_1»] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ isSInt32 «%result₂_0» ∧ isSInt32 «%result₂_1» ∧ ((«%result₂_0» = p₀_1) ∧ («%result₂_1» = p₀_0))
      | _, _, _, _ => False }

/-- `let swap p = ...`, with its contract. -/
def swap₁_fn : RecFun where
  name := ⟨1, "swap"⟩
  recursive := false
  x := ⟨0, "p"⟩
  body := (.record [(.field (.var ⟨0, "p"⟩) 1), (.field (.var ⟨0, "p"⟩) 0)])
  ρ := []
  spec := swap₁_spec

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₁_body : swap₁_fn.BodyOk loopContracts [swap₁_fn] := by
  intro p₀ μ ⟨p₀_0, p₀_1, hva, hr0, hr1, hpre⟩
  apply Vc.vc_body [] [⟨0, "p"⟩] [] []
    (fun («%result₂_v» : Value) (μ' : Store) => ∃ («%result₂_0» : Int) («%result₂_1» : Int), «%result₂_v» = .record [.int «%result₂_0», .int «%result₂_1»] ∧ isSInt32 «%result₂_0» ∧ isSInt32 «%result₂_1» ∧ ((«%result₂_0» = p₀_1) ∧ («%result₂_1» = p₀_0)))
    [(⟨1, "swap"⟩, none)] [.value] [] [] false
    (.and (.vok (.field 1 (.var ⟨0, "p"⟩))) (.forallVal (.vgives (.field 1 (.var ⟨0, "p"⟩)) (.tmp 0)) (.and (.vok (.field 0 (.var ⟨0, "p"⟩))) (.forallVal (.vgives (.field 0 (.var ⟨0, "p"⟩)) (.tmp 1)) (.forallVal (.vgives (.record (.cons (.tmp 0) (.cons (.tmp 1) .nil))) (.tmp 2)) (.appS 0 [.init] [(.tmp 2)]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₂_0», «%result₂_1», hres, hq0, hq1, h⟩ => .intro p₀_0 (.intro p₀_1 (.intro «%result₂_0» (.intro «%result₂_1» (⟨hva, hres, hr0, hr1, hq0, hq1, h⟩)))))
  kernel_show (((Outcome.isOk (fieldV p₀ 1) = true) ∧ (∀ t0 : Value, ((fieldV p₀ 1) = .ok t0) → ((Outcome.isOk (fieldV p₀ 0) = true) ∧ (∀ t1 : Value, ((fieldV p₀ 0) = .ok t1) → (∀ t2 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons t1 Value.nil))))) = .ok t2) → (∃ («%result₂_0» : Int) («%result₂_1» : Int), t2 = .record [.int «%result₂_0», .int «%result₂_1»] ∧ isSInt32 «%result₂_0» ∧ isSInt32 «%result₂_1» ∧ ((«%result₂_0» = p₀_1) ∧ («%result₂_1» = p₀_0)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₁_correct : swap₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [swap₁_fn]) (.cons .nil swap₁_body) (by simp)

/-- The contract of `height`. -/
def height₅_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (s₃_0_0 : Int) (s₃_0_1 : Int) (s₃_1_0 : Int) (s₃_1_1 : Int), arg0 = .record [.record [.int s₃_0_0, .int s₃_0_1], .record [.int s₃_1_0, .int s₃_1_1]] ∧ isSInt32 s₃_0_0 ∧ isSInt32 s₃_0_1 ∧ isSInt32 s₃_1_0 ∧ isSInt32 s₃_1_1 ∧ (((0 ≤ s₃_0_1) ∧ (s₃_0_1 ≤ s₃_1_1)) ∧ (s₃_1_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₃_0_0 : Int) (s₃_0_1 : Int) (s₃_1_0 : Int) (s₃_1_1 : Int) («%result₆» : Int), arg0 = .record [.record [.int s₃_0_0, .int s₃_0_1], .record [.int s₃_1_0, .int s₃_1_1]] ∧ res = .int «%result₆» ∧ isSInt32 s₃_0_0 ∧ isSInt32 s₃_0_1 ∧ isSInt32 s₃_1_0 ∧ isSInt32 s₃_1_1 ∧ (isSInt32 «%result₆») ∧ («%result₆» = (s₃_1_1 - s₃_0_1))
      | _, _, _, _ => False }

/-- `let height s = ...`, with its contract. -/
def height₅_fn : RecFun where
  name := ⟨5, "height"⟩
  recursive := false
  x := ⟨3, "s"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .sub (.field (.field (.var ⟨3, "s"⟩) 1) 1) (.field (.field (.var ⟨3, "s"⟩) 0) 1)) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨1, "swap"⟩, swap₁_fn.clos)]
  spec := height₅_spec

/-- The result of `height` is an integer. -/
theorem height₅_gives : height₅_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [height₅_spec] at h
  split at h
  · obtain ⟨_, _, _, _, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `height`. If the proof fails, write one by hand. -/
theorem height₅_body : height₅_fn.BodyOk loopContracts [height₅_fn, swap₁_fn] := by
  intro s₃ μ ⟨s₃_0_0, s₃_0_1, s₃_1_0, s₃_1_1, hva, hr0, hr1, hr2, hr3, hpre⟩
  apply Vc.vc_body [] [⟨3, "s"⟩] [] []
    (fun («%result₆_v» : Value) (μ' : Store) => ∃ («%result₆» : Int), «%result₆_v» = .int «%result₆» ∧ (isSInt32 «%result₆») ∧ («%result₆» = (s₃_1_1 - s₃_0_1)))
    [(⟨5, "height"⟩, none), (⟨1, "swap"⟩, none)] [.value, .value] [] [] true
    (.and (.vok (.field 1 (.var ⟨3, "s"⟩))) (.forallVal (.vgives (.field 1 (.var ⟨3, "s"⟩)) (.tmp 0)) (.and (.vok (.field 1 (.tmp 0))) (.forallVal (.vgives (.field 1 (.tmp 0)) (.tmp 1)) (.and (.vok (.field 0 (.var ⟨3, "s"⟩))) (.forallVal (.vgives (.field 0 (.var ⟨3, "s"⟩)) (.tmp 2)) (.and (.vok (.field 1 (.tmp 2))) (.forallVal (.vgives (.field 1 (.tmp 2)) (.tmp 3)) (.and (.isInt (.tmp 1)) (.forallInt (.veq (.tmp 1) (.int (.tmp 4))) (.and (.isInt (.tmp 3)) (.forallInt (.veq (.tmp 3) (.int (.tmp 5))) (.forallInt (.eq (.tmp 6) (.sub (.tmp 4) (.tmp 5))) (.and (.and (.le (.lit (-2147483648)) (.tmp 6)) (.le (.tmp 6) (.lit 2147483647))) (.appS 0 [.init] [(.int (.tmp 6))])))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₆», hres, h⟩ => .intro s₃_0_0 (.intro s₃_0_1 (.intro s₃_1_0 (.intro s₃_1_1 (.intro «%result₆» (⟨hva, hres, hr0, hr1, hr2, hr3, h⟩))))))
  kernel_show (((Outcome.isOk (fieldV s₃ 1) = true) ∧ (∀ t0 : Value, ((fieldV s₃ 1) = .ok t0) → ((Outcome.isOk (fieldV t0 1) = true) ∧ (∀ t1 : Value, ((fieldV t0 1) = .ok t1) → ((Outcome.isOk (fieldV s₃ 0) = true) ∧ (∀ t2 : Value, ((fieldV s₃ 0) = .ok t2) → ((Outcome.isOk (fieldV t2 1) = true) ∧ (∀ t3 : Value, ((fieldV t2 1) = .ok t3) → ((Value.isInt t1 = true) ∧ (∀ t4 : Int, (t1 = (Value.int t4)) → ((Value.isInt t3 = true) ∧ (∀ t5 : Int, (t3 = (Value.int t5)) → (∀ t6 : Int, (t6 = (t4 - t5)) → ((((-2147483648 : Int) ≤ t6) ∧ (t6 ≤ (2147483647 : Int))) ∧ (∃ («%result₆» : Int), (Value.int t6) = .int «%result₆» ∧ (isSInt32 «%result₆») ∧ («%result₆» = (s₃_1_1 - s₃_0_1))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 hr2 hr3 ⊢
  all_goals split_omega

/-- `height` meets its contract: every call of `height` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem height₅_correct : height₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [height₅_fn, swap₁_fn]) (.cons (.cons .nil swap₁_body) height₅_body) (by simp)

/-- The contract of `twice`. -/
def twice₁₇_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) («%result₁₈» : Int), arg0 = .int n₇ ∧ res = .int «%result₁₈» ∧ (isSInt32 «%result₁₈») ∧ («%result₁₈» = (2 * n₇))
      | _, _, _, _ => False }

/-- `let twice n = ...`, with its contract. -/
def twice₁₇_fn : RecFun where
  name := ⟨17, "twice"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨8, "c"⟩ (.record [(.int 0), (.int 0)]) (.letrec ⟨11, "%loop"⟩ ⟨12, "c"⟩ (.ite (.binop .lt (.field (.var ⟨12, "c"⟩) 0) (.var ⟨7, "n"⟩)) (.letin ⟨14, "c"⟩ (.setField (.var ⟨12, "c"⟩) 1 (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨12, "c"⟩) 1) (.int 2)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨16, "c"⟩ (.setField (.var ⟨14, "c"⟩) 0 (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨14, "c"⟩) 0) (.int 1)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨16, "c"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨9, "c"⟩ (.var ⟨12, "c"⟩) (.field (.var ⟨9, "c"⟩) 1)))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨8, "c"⟩))))
  ρ := [(⟨5, "height"⟩, height₅_fn.clos), (⟨1, "swap"⟩, swap₁_fn.clos)]
  spec := twice₁₇_spec

/-- The result of `twice` is an integer. -/
theorem twice₁₇_gives : twice₁₇_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [twice₁₇_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `twice`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop11_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨11, "%loop"⟩ [⟨7, "n"⟩]

/-- `loop11_sspec` says what the contract of the loop says. -/
theorem loop11_link :
    loop11_sspec.LocalLink loopContracts ⟨11, "%loop"⟩ [⟨7, "n"⟩] [.val] .int := by
  refine Vc.StoreSpec.ofContract_link rfl (fun E os h => by
    match os, h with
    | [o0], ⟨ho0, _⟩ =>
      simp only [ho0, List.map, List.zip, List.zipWith, List.lookup, Var.mk_beq_mk]
      rfl
    | [], h | _ :: _ :: _, h =>
      exact absurd (Vc.Lookups.length h) (by simp)) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0] =>
      obtain ⟨_, _, _, harg0, _⟩ := h
      exact ⟨trivial, trivial⟩
    | [] | _ :: _ :: _ => exact h.elim
  · intro _ vs μ v μ' h
    simp only [Vc.ResKind.Fits] at h ⊢
    grind

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₇_body : twice₁₇_fn.BodyOk loopContracts [twice₁₇_fn, height₅_fn, swap₁_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨7, "n"⟩] [] [] []
    (fun («%result₁₈_v» : Value) (μ' : Store) => ∃ («%result₁₈» : Int), «%result₁₈_v» = .int «%result₁₈» ∧ (isSInt32 «%result₁₈») ∧ («%result₁₈» = (2 * n₇)))
    [(⟨17, "twice"⟩, none), (⟨5, "height"⟩, none), (⟨1, "swap"⟩, none)] [.value, .value, .value] [loop11_sspec] [(⟨11, "%loop"⟩, ⟨3, [⟨7, "n"⟩], [.val], .int⟩)] true
    (.forallVal (.vgives (.record (.cons (.int (.lit 0)) (.cons (.int (.lit 0)) .nil))) (.tmp 0)) (.and (.forallStore .tt (.forallVal .tt (.imp (.appS 7 [(.tmp 1)] [(.int (.var ⟨7, "n"⟩)), (.tmp 2)]) (.and (.vok (.field 0 (.tmp 2))) (.forallVal (.vgives (.field 0 (.tmp 2)) (.tmp 3)) (.and (.isInt (.tmp 3)) (.forallInt (.veq (.tmp 3) (.int (.tmp 4))) (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.vok (.field 1 (.tmp 2)))) (.forallVal (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.vgives (.field 1 (.tmp 2)) (.tmp 5))) (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.isInt (.tmp 5))) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.veq (.tmp 5) (.int (.tmp 6)))) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.eq (.tmp 7) (.add (.tmp 6) (.lit 2)))) (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647)))) (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.vok (.setField 1 (.tmp 2) (.int (.tmp 7))))) (.forallVal (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.vgives (.setField 1 (.tmp 2) (.int (.tmp 7))) (.tmp 8))) (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.vok (.field 0 (.tmp 8)))) (.forallVal (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.vgives (.field 0 (.tmp 8)) (.tmp 9))) (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.isInt (.tmp 9))) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.veq (.tmp 9) (.int (.tmp 10)))) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.eq (.tmp 11) (.add (.tmp 10) (.lit 1)))) (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 11)) (.le (.tmp 11) (.lit 2147483647)))) (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.vok (.setField 0 (.tmp 8) (.int (.tmp 11))))) (.forallVal (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.vgives (.setField 0 (.tmp 8) (.int (.tmp 11))) (.tmp 12))) (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.appS 7 [(.tmp 1)] [(.int (.var ⟨7, "n"⟩)), (.tmp 12)])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.appS 8 [(.tmp 1), (.tmp 14)] [(.int (.var ⟨7, "n"⟩)), (.tmp 12), (.int (.tmp 13))])) (.and (.imp (.not (.lt (.tmp 4) (.var ⟨7, "n"⟩))) (.vok (.field 1 (.tmp 2)))) (.forallVal (.imp (.not (.lt (.tmp 4) (.var ⟨7, "n"⟩))) (.vgives (.field 1 (.tmp 2)) (.tmp 15))) (.and (.imp (.not (.lt (.tmp 4) (.var ⟨7, "n"⟩))) (.isInt (.tmp 15))) (.forallInt (.imp (.not (.lt (.tmp 4) (.var ⟨7, "n"⟩))) (.veq (.tmp 15) (.int (.tmp 16)))) (.forallInt (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.eq (.tmp 17) (.tmp 13))) (.imp (.not (.lt (.tmp 4) (.var ⟨7, "n"⟩))) (.eq (.tmp 17) (.tmp 16)))) (.forallStore (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.seq (.tmp 18) (.tmp 14))) (.imp (.not (.lt (.tmp 4) (.var ⟨7, "n"⟩))) (.seq (.tmp 18) (.tmp 1)))) (.appS 8 [(.tmp 1), (.tmp 18)] [(.int (.var ⟨7, "n"⟩)), (.tmp 2), (.int (.tmp 17))]))))))))))))))))))))))))))))))))) (.and (.appS 7 [.init] [(.int (.var ⟨7, "n"⟩)), (.tmp 0)]) (.forallInt .tt (.forallStore (.appS 8 [.init, (.tmp 2)] [(.int (.var ⟨7, "n"⟩)), (.tmp 0), (.int (.tmp 1))]) (.appS 0 [(.tmp 2)] [(.int (.tmp 1))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop11_link⟩, trivial⟩)
    (fun _ _ ⟨«%result₁₈», hres, h⟩ => .intro n₇ (.intro «%result₁₈» (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (0 : Int)) Value.nil))))) = .ok t0) → ((∀ t1 : Store, True → (∀ t2 : Value, True → ((loop11_sspec.pre (t1) [(Value.int n₇), t2]) → ((Outcome.isOk (fieldV t2 0) = true) ∧ (∀ t3 : Value, ((fieldV t2 0) = .ok t3) → ((Value.isInt t3 = true) ∧ (∀ t4 : Int, (t3 = (Value.int t4)) → (((t4 < n₇) → (Outcome.isOk (fieldV t2 1) = true)) ∧ (∀ t5 : Value, ((t4 < n₇) → ((fieldV t2 1) = .ok t5)) → (((t4 < n₇) → (Value.isInt t5 = true)) ∧ (∀ t6 : Int, ((t4 < n₇) → (t5 = (Value.int t6))) → (∀ t7 : Int, ((t4 < n₇) → (t7 = (t6 + (2 : Int)))) → (((t4 < n₇) → (((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int)))) ∧ (((t4 < n₇) → (Outcome.isOk (setFieldV t2 1 (Value.int t7)) = true)) ∧ (∀ t8 : Value, ((t4 < n₇) → ((setFieldV t2 1 (Value.int t7)) = .ok t8)) → (((t4 < n₇) → (Outcome.isOk (fieldV t8 0) = true)) ∧ (∀ t9 : Value, ((t4 < n₇) → ((fieldV t8 0) = .ok t9)) → (((t4 < n₇) → (Value.isInt t9 = true)) ∧ (∀ t10 : Int, ((t4 < n₇) → (t9 = (Value.int t10))) → (∀ t11 : Int, ((t4 < n₇) → (t11 = (t10 + (1 : Int)))) → (((t4 < n₇) → (((-2147483648 : Int) ≤ t11) ∧ (t11 ≤ (2147483647 : Int)))) ∧ (((t4 < n₇) → (Outcome.isOk (setFieldV t8 0 (Value.int t11)) = true)) ∧ (∀ t12 : Value, ((t4 < n₇) → ((setFieldV t8 0 (Value.int t11)) = .ok t12)) → (((t4 < n₇) → (loop11_sspec.pre (t1) [(Value.int n₇), t12])) ∧ (∀ t13 : Int, True → (∀ t14 : Store, ((t4 < n₇) → (loop11_sspec.post (t1) (t14) [(Value.int n₇), t12, (Value.int t13)])) → (((¬ (t4 < n₇)) → (Outcome.isOk (fieldV t2 1) = true)) ∧ (∀ t15 : Value, ((¬ (t4 < n₇)) → ((fieldV t2 1) = .ok t15)) → (((¬ (t4 < n₇)) → (Value.isInt t15 = true)) ∧ (∀ t16 : Int, ((¬ (t4 < n₇)) → (t15 = (Value.int t16))) → (∀ t17 : Int, (((t4 < n₇) → (t17 = t13)) ∧ ((¬ (t4 < n₇)) → (t17 = t16))) → (∀ t18 : Store, (((t4 < n₇) → (t18 = t14)) ∧ ((¬ (t4 < n₇)) → (t18 = t1))) → (loop11_sspec.post (t1) (t18) [(Value.int n₇), t2, (Value.int t17)]))))))))))))))))))))))))))))))))) ∧ ((loop11_sspec.pre (μ) [(Value.int n₇), t0]) ∧ (∀ t1 : Int, True → (∀ t2 : Store, (loop11_sspec.post (μ) (t2) [(Value.int n₇), t0, (Value.int t1)]) → (∃ («%result₁₈» : Int), (Value.int t1) = .int «%result₁₈» ∧ (isSInt32 «%result₁₈») ∧ («%result₁₈» = (2 * n₇)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop11_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₇_correct : twice₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₇_fn, height₅_fn, swap₁_fn]) (.cons (.cons (.cons .nil swap₁_body) height₅_body) twice₁₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let q = (swap {1; 2}) in (let s = {{0; 1}; {0; 4}} in (let %r = ((let %r = ((let %r = (q.0 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (height s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₇_fn, height₅_fn, swap₁_fn] (.letin ⟨19, "q"⟩ (.app (.var ⟨1, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨20, "s"⟩ (.record [(.record [(.int 0), (.int 1)]), (.record [(.int 0), (.int 4)])]) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨19, "q"⟩) 0) (.int 10)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨19, "q"⟩) 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨5, "height"⟩) (.var ⟨20, "s"⟩))) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨17, "twice"⟩, twice₁₇_fn.clos), (⟨5, "height"⟩, height₅_fn.clos), (⟨1, "swap"⟩, swap₁_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨17, "twice"⟩, none), (⟨5, "height"⟩, some 1), (⟨1, "swap"⟩, some 1)] [.value, .int, .value] [] []
    (.forallVal (.vgives (.record (.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))) (.tmp 0)) (.and (.appS 5 [.init] [(.tmp 0)]) (.forallVal .tt (.forallStore (.appS 6 [.init, (.tmp 2)] [(.tmp 0), (.tmp 1)]) (.forallVal (.vgives (.record (.cons (.int (.lit 0)) (.cons (.int (.lit 1)) .nil))) (.tmp 3)) (.forallVal (.vgives (.record (.cons (.int (.lit 0)) (.cons (.int (.lit 4)) .nil))) (.tmp 4)) (.forallVal (.vgives (.record (.cons (.tmp 3) (.cons (.tmp 4) .nil))) (.tmp 5)) (.and (.vok (.field 0 (.tmp 1))) (.forallVal (.vgives (.field 0 (.tmp 1)) (.tmp 6)) (.and (.isInt (.tmp 6)) (.forallInt (.veq (.tmp 6) (.int (.tmp 7))) (.forallInt (.eq (.tmp 8) (.mul (.tmp 7) (.lit 10))) (.and (.and (.le (.lit (-2147483648)) (.tmp 8)) (.le (.tmp 8) (.lit 2147483647))) (.and (.vok (.field 1 (.tmp 1))) (.forallVal (.vgives (.field 1 (.tmp 1)) (.tmp 9)) (.and (.isInt (.tmp 9)) (.forallInt (.veq (.tmp 9) (.int (.tmp 10))) (.forallInt (.eq (.tmp 11) (.add (.tmp 8) (.tmp 10))) (.and (.and (.le (.lit (-2147483648)) (.tmp 11)) (.le (.tmp 11) (.lit 2147483647))) (.and (.appS 3 [(.tmp 2)] [(.tmp 5)]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 2), (.tmp 13)] [(.tmp 5), (.int (.tmp 12))]) (.forallInt (.eq (.tmp 14) (.add (.tmp 11) (.tmp 12))) (.and (.and (.le (.lit (-2147483648)) (.tmp 14)) (.le (.tmp 14) (.lit 2147483647))) (.appS 0 [(.tmp 13)] [])))))))))))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, height₅_gives, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show (∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil))))) = .ok t0) → ((swap₁_spec.pre [t0] (μ)) ∧ (∀ t1 : Value, True → (∀ t2 : Store, (swap₁_spec.post [t0] (μ) t1 (t2)) → (∀ t3 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (1 : Int)) Value.nil))))) = .ok t3) → (∀ t4 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (4 : Int)) Value.nil))))) = .ok t4) → (∀ t5 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t3 (Value.cons t4 Value.nil))))) = .ok t5) → ((Outcome.isOk (fieldV t1 0) = true) ∧ (∀ t6 : Value, ((fieldV t1 0) = .ok t6) → ((Value.isInt t6 = true) ∧ (∀ t7 : Int, (t6 = (Value.int t7)) → (∀ t8 : Int, (t8 = (t7 * (10 : Int))) → ((((-2147483648 : Int) ≤ t8) ∧ (t8 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (fieldV t1 1) = true) ∧ (∀ t9 : Value, ((fieldV t1 1) = .ok t9) → ((Value.isInt t9 = true) ∧ (∀ t10 : Int, (t9 = (Value.int t10)) → (∀ t11 : Int, (t11 = (t8 + t10)) → ((((-2147483648 : Int) ≤ t11) ∧ (t11 ≤ (2147483647 : Int))) ∧ ((height₅_spec.pre [t5] (t2)) ∧ (∀ t12 : Int, True → (∀ t13 : Store, (height₅_spec.post [t5] (t2) (Value.int t12) (t13)) → (∀ t14 : Int, (t14 = (t11 + t12)) → ((((-2147483648 : Int) ≤ t14) ∧ (t14 ≤ (2147483647 : Int))) ∧ True))))))))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, height₅_spec, swap₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let q = (swap {1; 2}) in (let s = {{0; 1}; {0; 4}} in (let %r = ((let %r = ((let %r = (q.0 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (height s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨19, "q"⟩ (.app (.var ⟨1, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨20, "s"⟩ (.record [(.record [(.int 0), (.int 1)]), (.record [(.int 0), (.int 4)])]) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨19, "q"⟩) 0) (.int 10)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨19, "q"⟩) 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨5, "height"⟩) (.var ⟨20, "s"⟩))) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨17, "twice"⟩, twice₁₇_fn.clos), (⟨5, "height"⟩, height₅_fn.clos), (⟨1, "swap"⟩, swap₁_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₇_fn, height₅_fn, swap₁_fn]) (.cons (.cons (.cons .nil swap₁_body) height₅_body) twice₁₇_body) (top1_wp μ)
