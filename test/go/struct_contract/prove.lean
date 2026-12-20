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

/-- `let swap p = ...`, with its contract. -/
def swap₁_fn : RecFun where
  name := ⟨1, "swap"⟩
  recursive := false
  x := ⟨0, "p"⟩
  body := (.record [(.field (.var ⟨0, "p"⟩) 1), (.field (.var ⟨0, "p"⟩) 0)])
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₀_0 : Int) (p₀_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ ((((0 ≤ p₀_0) ∧ (p₀_0 ≤ 100)) ∧ (0 ≤ p₀_1)) ∧ (p₀_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₀_0 : Int) (p₀_1 : Int) («%result₂_0» : Int) («%result₂_1» : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ res = .record [.int «%result₂_0», .int «%result₂_1»] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ isSInt32 «%result₂_0» ∧ isSInt32 «%result₂_1» ∧ ((«%result₂_0» = p₀_1) ∧ («%result₂_1» = p₀_0))
      | _, _, _, _ => False }

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₁_body : swap₁_fn.BodyOk loopContracts [swap₁_fn] := by
  intro p₀ μ ⟨p₀_0, p₀_1, hva, hr0, hr1, hpre⟩
  apply Vc.vc_body_val [] [⟨0, "p"⟩] []
    (fun («%result₂» : Value) => ∃ («%result₂_0» : Int) («%result₂_1» : Int), «%result₂» = .record [.int «%result₂_0», .int «%result₂_1»] ∧ isSInt32 «%result₂_0» ∧ isSInt32 «%result₂_1» ∧ ((«%result₂_0» = p₀_1) ∧ («%result₂_1» = p₀_0)))
    [(⟨1, "swap"⟩, none)] [none] [] []
    (.and (.vok (.field 1 (.var ⟨0, "p"⟩))) (.forallVal (.vgives (.field 1 (.var ⟨0, "p"⟩)) (.tmp 0)) (.and (.vok (.field 0 (.var ⟨0, "p"⟩))) (.forallVal (.vgives (.field 0 (.var ⟨0, "p"⟩)) (.tmp 1)) (.forallVal (.vgives (.record (.cons (.tmp 0) (.cons (.tmp 1) .nil))) (.tmp 2)) (.app 0 [(.tmp 2)]))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₂_0», «%result₂_1», hres, hq0, hq1, h⟩ => .intro p₀_0 (.intro p₀_1 (.intro «%result₂_0» (.intro «%result₂_1» (⟨hva, hres, hr0, hr1, hq0, hq1, h⟩)))))
  kernel_show (((Outcome.isOk (fieldV p₀ 1) = true) ∧ (∀ t0 : Value, ((fieldV p₀ 1) = .ok t0) → ((Outcome.isOk (fieldV p₀ 0) = true) ∧ (∀ t1 : Value, ((fieldV p₀ 0) = .ok t1) → (∀ t2 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons t1 Value.nil))))) = .ok t2) → (∃ («%result₂_0» : Int) («%result₂_1» : Int), t2 = .record [.int «%result₂_0», .int «%result₂_1»] ∧ isSInt32 «%result₂_0» ∧ isSInt32 «%result₂_1» ∧ ((«%result₂_0» = p₀_1) ∧ («%result₂_1» = p₀_0)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₁_correct : swap₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [swap₁_fn]) (.cons .nil swap₁_body) (by simp)

/-- `let height s = ...`, with its contract. -/
def height₅_fn : RecFun where
  name := ⟨5, "height"⟩
  recursive := false
  x := ⟨3, "s"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .sub (.field (.field (.var ⟨3, "s"⟩) 1) 1) (.field (.field (.var ⟨3, "s"⟩) 0) 1)) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨1, "swap"⟩, swap₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (s₃_0_0 : Int) (s₃_0_1 : Int) (s₃_1_0 : Int) (s₃_1_1 : Int), arg0 = .record [.record [.int s₃_0_0, .int s₃_0_1], .record [.int s₃_1_0, .int s₃_1_1]] ∧ isSInt32 s₃_0_0 ∧ isSInt32 s₃_0_1 ∧ isSInt32 s₃_1_0 ∧ isSInt32 s₃_1_1 ∧ (((0 ≤ s₃_0_1) ∧ (s₃_0_1 ≤ s₃_1_1)) ∧ (s₃_1_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₃_0_0 : Int) (s₃_0_1 : Int) (s₃_1_0 : Int) (s₃_1_1 : Int) («%result₆» : Int), arg0 = .record [.record [.int s₃_0_0, .int s₃_0_1], .record [.int s₃_1_0, .int s₃_1_1]] ∧ res = .int «%result₆» ∧ isSInt32 s₃_0_0 ∧ isSInt32 s₃_0_1 ∧ isSInt32 s₃_1_0 ∧ isSInt32 s₃_1_1 ∧ (isSInt32 «%result₆») ∧ («%result₆» = (s₃_1_1 - s₃_0_1))
      | _, _, _, _ => False }

/-- The proof obligation of `height`. If the proof fails, write one by hand. -/
theorem height₅_body : height₅_fn.BodyOk loopContracts [height₅_fn, swap₁_fn] := by
  intro s₃ μ ⟨s₃_0_0, s₃_0_1, s₃_1_0, s₃_1_1, hva, hr0, hr1, hr2, hr3, hpre⟩
  apply Vc.vc_body [] [⟨3, "s"⟩] []
    (fun «%result₆» : Int => (isSInt32 «%result₆») ∧ («%result₆» = (s₃_1_1 - s₃_0_1)))
    [(⟨5, "height"⟩, none), (⟨1, "swap"⟩, none)] [none, none] [] []
    (.and (.vok (.field 1 (.var ⟨3, "s"⟩))) (.forallVal (.vgives (.field 1 (.var ⟨3, "s"⟩)) (.tmp 0)) (.and (.vok (.field 1 (.tmp 0))) (.forallVal (.vgives (.field 1 (.tmp 0)) (.tmp 1)) (.and (.vok (.field 0 (.var ⟨3, "s"⟩))) (.forallVal (.vgives (.field 0 (.var ⟨3, "s"⟩)) (.tmp 2)) (.and (.vok (.field 1 (.tmp 2))) (.forallVal (.vgives (.field 1 (.tmp 2)) (.tmp 3)) (.and (.isInt (.tmp 1)) (.forallInt (.veq (.tmp 1) (.int (.tmp 4))) (.and (.isInt (.tmp 3)) (.forallInt (.veq (.tmp 3) (.int (.tmp 5))) (.forallInt (.eq (.tmp 6) (.sub (.tmp 4) (.tmp 5))) (.and (.and (.le (.lit (-2147483648)) (.tmp 6)) (.le (.tmp 6) (.lit 2147483647))) (.app 0 [(.int (.tmp 6))])))))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro s₃_0_0 (.intro s₃_0_1 (.intro s₃_1_0 (.intro s₃_1_1 (.intro r (⟨hva, rfl, hr0, hr1, hr2, hr3, h⟩))))))
  kernel_show (((Outcome.isOk (fieldV s₃ 1) = true) ∧ (∀ t0 : Value, ((fieldV s₃ 1) = .ok t0) → ((Outcome.isOk (fieldV t0 1) = true) ∧ (∀ t1 : Value, ((fieldV t0 1) = .ok t1) → ((Outcome.isOk (fieldV s₃ 0) = true) ∧ (∀ t2 : Value, ((fieldV s₃ 0) = .ok t2) → ((Outcome.isOk (fieldV t2 1) = true) ∧ (∀ t3 : Value, ((fieldV t2 1) = .ok t3) → ((Value.isInt t1 = true) ∧ (∀ t4 : Int, (t1 = (Value.int t4)) → ((Value.isInt t3 = true) ∧ (∀ t5 : Int, (t3 = (Value.int t5)) → (∀ t6 : Int, (t6 = (t4 - t5)) → ((((-2147483648 : Int) ≤ t6) ∧ (t6 ≤ (2147483647 : Int))) ∧ ((isSInt32 t6) ∧ (t6 = (s₃_1_1 - s₃_0_1))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre hr0 hr1 hr2 hr3 ⊢
  all_goals split_omega

/-- `height` meets its contract: every call of `height` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem height₅_correct : height₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [height₅_fn, swap₁_fn]) (.cons (.cons .nil swap₁_body) height₅_body) (by simp)

/-- `let twice n = ...`, with its contract. -/
def twice₁₇_fn : RecFun where
  name := ⟨17, "twice"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨8, "c"⟩ (.record [(.int 0), (.int 0)]) (.letrec ⟨11, "%loop"⟩ ⟨12, "c"⟩ (.ite (.binop .lt (.field (.var ⟨12, "c"⟩) 0) (.var ⟨7, "n"⟩)) (.letin ⟨14, "c"⟩ (.setField (.var ⟨12, "c"⟩) 1 (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨12, "c"⟩) 1) (.int 2)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨16, "c"⟩ (.setField (.var ⟨14, "c"⟩) 0 (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨14, "c"⟩) 0) (.int 1)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨16, "c"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨9, "c"⟩ (.var ⟨12, "c"⟩) (.field (.var ⟨9, "c"⟩) 1)))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨8, "c"⟩))))
  ρ := [(⟨5, "height"⟩, height₅_fn.clos), (⟨1, "swap"⟩, swap₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) («%result₁₈» : Int), arg0 = .int n₇ ∧ res = .int «%result₁₈» ∧ (isSInt32 «%result₁₈») ∧ («%result₁₈» = (2 * n₇))
      | _, _, _, _ => False }

/-- The contract on integers and records of a loop of `twice`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop11_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₇, c₁₂] => ∃ (c₁₂_0 : Int) (c₁₂_1 : Int), c₁₂ = .record [.int c₁₂_0, .int c₁₂_1] ∧ isSInt32 c₁₂_0 ∧ isSInt32 c₁₂_1 ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000)) ∧ (((0 ≤ c₁₂_0) ∧ (c₁₂_0 ≤ n₇)) ∧ (c₁₂_1 = (2 * c₁₂_0)))
    | _ => False
  post := fun
    | [.int n₇, _, .int «%result₁₈»] => (isSInt32 «%result₁₈») ∧ («%result₁₈» = (2 * n₇))
    | _ => False

/-- `loop11_ispec` says what the contract of the loop says. -/
theorem loop11_link :
    (Vc.LocalSpec.int loop11_ispec).LocalLink loopContracts ⟨11, "%loop"⟩ [⟨7, "n"⟩]
      [.val] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₇], ⟨hn₇, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop11_ispec] at h
      generalize hvs : List.map Value.int [n₇] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        obtain ⟨_, _, hr0, h⟩ := h
        exact ⟨_, _, _, hr0, hn₇, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop11_ispec] at hp
      generalize hvs : List.map Value.int [n₇] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        obtain ⟨n₇', r, hn₇', hv, h⟩ := h
        rw [hn₇] at hn₇'
        cases hn₇'
        exact ⟨r, hv, h⟩
      · exact hp.elim
    · intro vs _ h
      match vs with
      | [arg0] =>
        obtain ⟨c₁₂_0, c₁₂_1, n₇', harg0, hn₇', h⟩ := h
        rw [hn₇] at hn₇'
        cases hn₇'
        subst harg0
        exact ⟨⟨trivial, trivial⟩, _, _, rfl, h⟩
      | [] => exact h.elim
      | _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop11_ispec] at hp
      generalize hvs : List.map Value.int [n₇] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, r, hn₇, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₇_body : twice₁₇_fn.BodyOk loopContracts [twice₁₇_fn, height₅_fn, swap₁_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨7, "n"⟩] [] []
    (fun «%result₁₈» : Int => (isSInt32 «%result₁₈») ∧ («%result₁₈» = (2 * n₇)))
    [(⟨17, "twice"⟩, none), (⟨5, "height"⟩, none), (⟨1, "swap"⟩, none)] [none, none, none] [.int loop11_ispec] [(⟨11, "%loop"⟩, ⟨3, [⟨7, "n"⟩], [.val], false⟩)]
    (.forallVal (.vgives (.record (.cons (.int (.lit 0)) (.cons (.int (.lit 0)) .nil))) (.tmp 0)) (.and (.forallVal .tt (.imp (.app 7 [(.int (.var ⟨7, "n"⟩)), (.tmp 1)]) (.and (.vok (.field 0 (.tmp 1))) (.forallVal (.vgives (.field 0 (.tmp 1)) (.tmp 2)) (.and (.isInt (.tmp 2)) (.forallInt (.veq (.tmp 2) (.int (.tmp 3))) (.and (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.vok (.field 1 (.tmp 1)))) (.forallVal (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.vgives (.field 1 (.tmp 1)) (.tmp 4))) (.and (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.isInt (.tmp 4))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.veq (.tmp 4) (.int (.tmp 5)))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.eq (.tmp 6) (.add (.tmp 5) (.lit 2)))) (.and (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 6)) (.le (.tmp 6) (.lit 2147483647)))) (.and (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.vok (.setField 1 (.tmp 1) (.int (.tmp 6))))) (.forallVal (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.vgives (.setField 1 (.tmp 1) (.int (.tmp 6))) (.tmp 7))) (.and (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.vok (.field 0 (.tmp 7)))) (.forallVal (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.vgives (.field 0 (.tmp 7)) (.tmp 8))) (.and (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.isInt (.tmp 8))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.veq (.tmp 8) (.int (.tmp 9)))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.eq (.tmp 10) (.add (.tmp 9) (.lit 1)))) (.and (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 10)) (.le (.tmp 10) (.lit 2147483647)))) (.and (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.vok (.setField 0 (.tmp 7) (.int (.tmp 10))))) (.forallVal (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.vgives (.setField 0 (.tmp 7) (.int (.tmp 10))) (.tmp 11))) (.and (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.app 7 [(.int (.var ⟨7, "n"⟩)), (.tmp 11)])) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.app 8 [(.int (.var ⟨7, "n"⟩)), (.tmp 11), (.int (.tmp 12))])) (.and (.imp (.not (.lt (.tmp 3) (.var ⟨7, "n"⟩))) (.vok (.field 1 (.tmp 1)))) (.forallVal (.imp (.not (.lt (.tmp 3) (.var ⟨7, "n"⟩))) (.vgives (.field 1 (.tmp 1)) (.tmp 13))) (.and (.imp (.not (.lt (.tmp 3) (.var ⟨7, "n"⟩))) (.isInt (.tmp 13))) (.forallInt (.imp (.not (.lt (.tmp 3) (.var ⟨7, "n"⟩))) (.veq (.tmp 13) (.int (.tmp 14)))) (.forallInt (.and (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.eq (.tmp 15) (.tmp 12))) (.imp (.not (.lt (.tmp 3) (.var ⟨7, "n"⟩))) (.eq (.tmp 15) (.tmp 14)))) (.app 8 [(.int (.var ⟨7, "n"⟩)), (.tmp 1), (.int (.tmp 15))])))))))))))))))))))))))))))))) (.and (.app 7 [(.int (.var ⟨7, "n"⟩)), (.tmp 0)]) (.forallInt (.app 8 [(.int (.var ⟨7, "n"⟩)), (.tmp 0), (.int (.tmp 1))]) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop11_link⟩, trivial⟩)
    (fun r _ h => .intro n₇ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (0 : Int)) Value.nil))))) = .ok t0) → ((∀ t1 : Value, True → ((∃ (c₁₂_0 : Int) (c₁₂_1 : Int), t1 = .record [.int c₁₂_0, .int c₁₂_1] ∧ isSInt32 c₁₂_0 ∧ isSInt32 c₁₂_1 ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000)) ∧ (((0 ≤ c₁₂_0) ∧ (c₁₂_0 ≤ n₇)) ∧ (c₁₂_1 = (2 * c₁₂_0)))) → ((Outcome.isOk (fieldV t1 0) = true) ∧ (∀ t2 : Value, ((fieldV t1 0) = .ok t2) → ((Value.isInt t2 = true) ∧ (∀ t3 : Int, (t2 = (Value.int t3)) → (((t3 < n₇) → (Outcome.isOk (fieldV t1 1) = true)) ∧ (∀ t4 : Value, ((t3 < n₇) → ((fieldV t1 1) = .ok t4)) → (((t3 < n₇) → (Value.isInt t4 = true)) ∧ (∀ t5 : Int, ((t3 < n₇) → (t4 = (Value.int t5))) → (∀ t6 : Int, ((t3 < n₇) → (t6 = (t5 + (2 : Int)))) → (((t3 < n₇) → (((-2147483648 : Int) ≤ t6) ∧ (t6 ≤ (2147483647 : Int)))) ∧ (((t3 < n₇) → (Outcome.isOk (setFieldV t1 1 (Value.int t6)) = true)) ∧ (∀ t7 : Value, ((t3 < n₇) → ((setFieldV t1 1 (Value.int t6)) = .ok t7)) → (((t3 < n₇) → (Outcome.isOk (fieldV t7 0) = true)) ∧ (∀ t8 : Value, ((t3 < n₇) → ((fieldV t7 0) = .ok t8)) → (((t3 < n₇) → (Value.isInt t8 = true)) ∧ (∀ t9 : Int, ((t3 < n₇) → (t8 = (Value.int t9))) → (∀ t10 : Int, ((t3 < n₇) → (t10 = (t9 + (1 : Int)))) → (((t3 < n₇) → (((-2147483648 : Int) ≤ t10) ∧ (t10 ≤ (2147483647 : Int)))) ∧ (((t3 < n₇) → (Outcome.isOk (setFieldV t7 0 (Value.int t10)) = true)) ∧ (∀ t11 : Value, ((t3 < n₇) → ((setFieldV t7 0 (Value.int t10)) = .ok t11)) → (((t3 < n₇) → (∃ (c₁₂_0 : Int) (c₁₂_1 : Int), t11 = .record [.int c₁₂_0, .int c₁₂_1] ∧ isSInt32 c₁₂_0 ∧ isSInt32 c₁₂_1 ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000)) ∧ (((0 ≤ c₁₂_0) ∧ (c₁₂_0 ≤ n₇)) ∧ (c₁₂_1 = (2 * c₁₂_0))))) ∧ (∀ t12 : Int, ((t3 < n₇) → ((isSInt32 t12) ∧ (t12 = (2 * n₇)))) → (((¬ (t3 < n₇)) → (Outcome.isOk (fieldV t1 1) = true)) ∧ (∀ t13 : Value, ((¬ (t3 < n₇)) → ((fieldV t1 1) = .ok t13)) → (((¬ (t3 < n₇)) → (Value.isInt t13 = true)) ∧ (∀ t14 : Int, ((¬ (t3 < n₇)) → (t13 = (Value.int t14))) → (∀ t15 : Int, (((t3 < n₇) → (t15 = t12)) ∧ ((¬ (t3 < n₇)) → (t15 = t14))) → ((isSInt32 t15) ∧ (t15 = (2 * n₇)))))))))))))))))))))))))))))))) ∧ ((∃ (c₁₂_0 : Int) (c₁₂_1 : Int), t0 = .record [.int c₁₂_0, .int c₁₂_1] ∧ isSInt32 c₁₂_0 ∧ isSInt32 c₁₂_1 ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000)) ∧ (((0 ≤ c₁₂_0) ∧ (c₁₂_0 ≤ n₇)) ∧ (c₁₂_1 = (2 * c₁₂_0)))) ∧ (∀ t1 : Int, ((isSInt32 t1) ∧ (t1 = (2 * n₇))) → ((isSInt32 t1) ∧ (t1 = (2 * n₇))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₇_correct : twice₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₇_fn, height₅_fn, swap₁_fn]) (.cons (.cons (.cons .nil swap₁_body) height₅_body) twice₁₇_body) (by simp)

/-- The contract of `height` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def height₅_ispec : Vc.IntSpec where
  pre := fun
    | [s₃] => ∃ (s₃_0_0 : Int) (s₃_0_1 : Int) (s₃_1_0 : Int) (s₃_1_1 : Int), s₃ = .record [.record [.int s₃_0_0, .int s₃_0_1], .record [.int s₃_1_0, .int s₃_1_1]] ∧ isSInt32 s₃_0_0 ∧ isSInt32 s₃_0_1 ∧ isSInt32 s₃_1_0 ∧ isSInt32 s₃_1_1 ∧ (((0 ≤ s₃_0_1) ∧ (s₃_0_1 ≤ s₃_1_1)) ∧ (s₃_1_1 ≤ 100))
    | _ => False
  post := fun
    | [s₃, .int «%result₆»] => ∃ (s₃_0_0 : Int) (s₃_0_1 : Int) (s₃_1_0 : Int) (s₃_1_1 : Int), s₃ = .record [.record [.int s₃_0_0, .int s₃_0_1], .record [.int s₃_1_0, .int s₃_1_1]] ∧ isSInt32 s₃_0_0 ∧ isSInt32 s₃_0_1 ∧ isSInt32 s₃_1_0 ∧ isSInt32 s₃_1_1 ∧ (isSInt32 «%result₆») ∧ («%result₆» = (s₃_1_1 - s₃_0_1))
    | _ => False

/-- `height₅_ispec` says what the contract of `height` says. -/
theorem height₅_link : height₅_ispec.Link height₅_fn.spec := by
  constructor
  · intro vs _ h
    simp only [height₅_ispec] at h
    split at h
    · obtain ⟨_, _, _, _, hr0, h⟩ := h
      exact ⟨_, _, _, _, hr0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [height₅_ispec] at hp
    split at hp
    · obtain ⟨_, _, _, _, r, h0, hv, h⟩ := h
      exact ⟨r, hv, _, _, _, _, h0, h⟩
    · exact hp.elim

/-- The contract of `swap` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def swap₁_ispec : Vc.IntSpec where
  pre := fun
    | [p₀] => ∃ (p₀_0 : Int) (p₀_1 : Int), p₀ = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ ((((0 ≤ p₀_0) ∧ (p₀_0 ≤ 100)) ∧ (0 ≤ p₀_1)) ∧ (p₀_1 ≤ 100))
    | _ => False
  post := fun
    | [p₀, «%result₂»] => ∃ (p₀_0 : Int) (p₀_1 : Int) («%result₂_0» : Int) («%result₂_1» : Int), p₀ = .record [.int p₀_0, .int p₀_1] ∧ «%result₂» = .record [.int «%result₂_0», .int «%result₂_1»] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ isSInt32 «%result₂_0» ∧ isSInt32 «%result₂_1» ∧ ((«%result₂_0» = p₀_1) ∧ («%result₂_1» = p₀_0))
    | _ => False
  res := .value

/-- `swap₁_ispec` says what the contract of `swap` says. -/
theorem swap₁_link : swap₁_ispec.Link swap₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [swap₁_ispec] at h
    split at h
    · obtain ⟨_, _, hr0, h⟩ := h
      exact ⟨_, _, hr0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [swap₁_ispec] at hp
    split at hp
    · obtain ⟨_, _, _, _, h0, hv, h⟩ := h
      exact ⟨_, _, _, _, h0, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let q = (swap {1; 2}) in (let s = {{0; 1}; {0; 4}} in (let %r = ((let %r = ((let %r = (q.0 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (height s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₇_fn, height₅_fn, swap₁_fn] (.letin ⟨19, "q"⟩ (.app (.var ⟨1, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨20, "s"⟩ (.record [(.record [(.int 0), (.int 1)]), (.record [(.int 0), (.int 4)])]) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨19, "q"⟩) 0) (.int 10)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨19, "q"⟩) 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨5, "height"⟩) (.var ⟨20, "s"⟩))) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨17, "twice"⟩, twice₁₇_fn.clos), (⟨5, "height"⟩, height₅_fn.clos), (⟨1, "swap"⟩, swap₁_fn.clos)] μ := by
  apply Vc.vc_top [(⟨17, "twice"⟩, none), (⟨5, "height"⟩, some 1), (⟨1, "swap"⟩, some 1)] [none, some height₅_ispec, some swap₁_ispec]
    (.forallVal (.vgives (.record (.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))) (.tmp 0)) (.and (.app 5 [(.tmp 0)]) (.forallVal (.app 6 [(.tmp 0), (.tmp 1)]) (.forallVal (.vgives (.record (.cons (.int (.lit 0)) (.cons (.int (.lit 1)) .nil))) (.tmp 2)) (.forallVal (.vgives (.record (.cons (.int (.lit 0)) (.cons (.int (.lit 4)) .nil))) (.tmp 3)) (.forallVal (.vgives (.record (.cons (.tmp 2) (.cons (.tmp 3) .nil))) (.tmp 4)) (.and (.vok (.field 0 (.tmp 1))) (.forallVal (.vgives (.field 0 (.tmp 1)) (.tmp 5)) (.and (.isInt (.tmp 5)) (.forallInt (.veq (.tmp 5) (.int (.tmp 6))) (.forallInt (.eq (.tmp 7) (.mul (.tmp 6) (.lit 10))) (.and (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647))) (.and (.vok (.field 1 (.tmp 1))) (.forallVal (.vgives (.field 1 (.tmp 1)) (.tmp 8)) (.and (.isInt (.tmp 8)) (.forallInt (.veq (.tmp 8) (.int (.tmp 9))) (.forallInt (.eq (.tmp 10) (.add (.tmp 7) (.tmp 9))) (.and (.and (.le (.lit (-2147483648)) (.tmp 10)) (.le (.tmp 10) (.lit 2147483647))) (.and (.app 3 [(.tmp 4)]) (.forallInt (.app 4 [(.tmp 4), (.int (.tmp 11))]) (.forallInt (.eq (.tmp 12) (.add (.tmp 10) (.tmp 11))) (.and (.le (.lit (-2147483648)) (.tmp 12)) (.le (.tmp 12) (.lit 2147483647))))))))))))))))))))))))
    (by decide +kernel) (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, height₅_link, swap₁_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil))))) = .ok t0) → ((∃ (p₀_0 : Int) (p₀_1 : Int), t0 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ ((((0 ≤ p₀_0) ∧ (p₀_0 ≤ 100)) ∧ (0 ≤ p₀_1)) ∧ (p₀_1 ≤ 100))) ∧ (∀ t1 : Value, (∃ (p₀_0 : Int) (p₀_1 : Int) («%result₂_0» : Int) («%result₂_1» : Int), t0 = .record [.int p₀_0, .int p₀_1] ∧ t1 = .record [.int «%result₂_0», .int «%result₂_1»] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ isSInt32 «%result₂_0» ∧ isSInt32 «%result₂_1» ∧ ((«%result₂_0» = p₀_1) ∧ («%result₂_1» = p₀_0))) → (∀ t2 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (1 : Int)) Value.nil))))) = .ok t2) → (∀ t3 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (4 : Int)) Value.nil))))) = .ok t3) → (∀ t4 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t2 (Value.cons t3 Value.nil))))) = .ok t4) → ((Outcome.isOk (fieldV t1 0) = true) ∧ (∀ t5 : Value, ((fieldV t1 0) = .ok t5) → ((Value.isInt t5 = true) ∧ (∀ t6 : Int, (t5 = (Value.int t6)) → (∀ t7 : Int, (t7 = (t6 * (10 : Int))) → ((((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (fieldV t1 1) = true) ∧ (∀ t8 : Value, ((fieldV t1 1) = .ok t8) → ((Value.isInt t8 = true) ∧ (∀ t9 : Int, (t8 = (Value.int t9)) → (∀ t10 : Int, (t10 = (t7 + t9)) → ((((-2147483648 : Int) ≤ t10) ∧ (t10 ≤ (2147483647 : Int))) ∧ ((∃ (s₃_0_0 : Int) (s₃_0_1 : Int) (s₃_1_0 : Int) (s₃_1_1 : Int), t4 = .record [.record [.int s₃_0_0, .int s₃_0_1], .record [.int s₃_1_0, .int s₃_1_1]] ∧ isSInt32 s₃_0_0 ∧ isSInt32 s₃_0_1 ∧ isSInt32 s₃_1_0 ∧ isSInt32 s₃_1_1 ∧ (((0 ≤ s₃_0_1) ∧ (s₃_0_1 ≤ s₃_1_1)) ∧ (s₃_1_1 ≤ 100))) ∧ (∀ t11 : Int, (∃ (s₃_0_0 : Int) (s₃_0_1 : Int) (s₃_1_0 : Int) (s₃_1_1 : Int), t4 = .record [.record [.int s₃_0_0, .int s₃_0_1], .record [.int s₃_1_0, .int s₃_1_1]] ∧ isSInt32 s₃_0_0 ∧ isSInt32 s₃_0_1 ∧ isSInt32 s₃_1_0 ∧ isSInt32 s₃_1_1 ∧ (isSInt32 t11) ∧ (t11 = (s₃_1_1 - s₃_0_1))) → (∀ t12 : Int, (t12 = (t10 + t11)) → (((-2147483648 : Int) ≤ t12) ∧ (t12 ≤ (2147483647 : Int))))))))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let q = (swap {1; 2}) in (let s = {{0; 1}; {0; 4}} in (let %r = ((let %r = ((let %r = (q.0 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (height s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨19, "q"⟩ (.app (.var ⟨1, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨20, "s"⟩ (.record [(.record [(.int 0), (.int 1)]), (.record [(.int 0), (.int 4)])]) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨19, "q"⟩) 0) (.int 10)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨19, "q"⟩) 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨5, "height"⟩) (.var ⟨20, "s"⟩))) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨17, "twice"⟩, twice₁₇_fn.clos), (⟨5, "height"⟩, height₅_fn.clos), (⟨1, "swap"⟩, swap₁_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₇_fn, height₅_fn, swap₁_fn]) (.cons (.cons (.cons .nil swap₁_body) height₅_body) twice₁₇_body) (top1_wp μ)
