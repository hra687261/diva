import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 4 => some <| fun ρ => {
      pre := fun
        | [arg0], μ => ∃ (i₅ : Int) (s₀_0 : Diva.Value) (s₀_1 : Int) (s₀_2 : Int), arg0 = .int i₅ ∧ ρ.lookup ⟨0, "s"⟩ = some (.record [s₀_0, .int s₀_1, .int s₀_2]) ∧ isUInt64 s₀_1 ∧ isUInt64 s₀_2 ∧ Diva.Store.elemsIn μ s₀_0 (fun x => isSInt32 x) ∧ ((s₀_1 + s₀_2) ≤ (Diva.Store.alen μ s₀_0)) ∧ (s₀_2 > 0) ∧ (isUInt64 i₅) ∧ ((¬ (i₅ ≤ s₀_2)) ∨ ((0 ≤ i₅) ∧ (i₅ < s₀_2))) ∧ ((i₅ ≤ s₀_2) ∧ ((Diva.Store.elem μ s₀_0 (s₀_1 + i₅)) ≥ (0 - 1000000)))
        | _, _ => False
      post := fun _ μ res μ' => ∃ («%result₉» : Int), μ <+: μ' ∧ res = .int «%result₉» ∧ (isSInt32 «%result₉») }
  | 12 => some <| fun ρ => {
      pre := fun
        | [arg0], μ => ∃ (i₁₃ : Int) (s₁₀_0 : Diva.Value) (s₁₀_1 : Int) (s₁₀_2 : Int), arg0 = .int i₁₃ ∧ ρ.lookup ⟨10, "s"⟩ = some (.record [s₁₀_0, .int s₁₀_1, .int s₁₀_2]) ∧ isUInt64 s₁₀_1 ∧ isUInt64 s₁₀_2 ∧ Diva.Store.elemsIn μ s₁₀_0 (fun x => isSInt32 x) ∧ ((s₁₀_1 + s₁₀_2) ≤ (Diva.Store.alen μ s₁₀_0)) ∧ ((¬ (s₁₀_2 > 0)) ∨ ((0 ≤ 0) ∧ (0 < s₁₀_2))) ∧ (s₁₀_2 > 0) ∧ (isUInt64 i₁₃) ∧ ((¬ (i₁₃ ≤ s₁₀_2)) ∨ ((0 ≤ 0) ∧ (0 < s₁₀_2))) ∧ ((i₁₃ ≤ s₁₀_2) ∧ ((Diva.Store.elem μ s₁₀_0 (s₁₀_1 + 0)) = 3))
        | _, _ => False
      post := fun _ μ _ μ' => ∃ (s₁₀_0 : Diva.Value) (s₁₀_1 : Int) (s₁₀_2 : Int), ρ.lookup ⟨10, "s"⟩ = some (.record [s₁₀_0, .int s₁₀_1, .int s₁₀_2]) ∧ Diva.Store.frame μ μ' [s₁₀_0] ∧ isUInt64 s₁₀_1 ∧ isUInt64 s₁₀_2 ∧ Diva.Store.elemsIn μ' s₁₀_0 (fun x => isSInt32 x) ∧ True }
  | _ => none

/-- The contract of `last`. -/
def last₈_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (s₀_0 : Diva.Value) (s₀_1 : Int) (s₀_2 : Int), arg0 = .record [s₀_0, .int s₀_1, .int s₀_2] ∧ isUInt64 s₀_1 ∧ isUInt64 s₀_2 ∧ Diva.Store.elemsIn μ s₀_0 (fun x => isSInt32 x) ∧ ((s₀_1 + s₀_2) ≤ (Diva.Store.alen μ s₀_0)) ∧ (s₀_2 > 0)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (s₀_0 : Diva.Value) (s₀_1 : Int) (s₀_2 : Int) («%result₉» : Int), μ <+: μ' ∧ arg0 = .record [s₀_0, .int s₀_1, .int s₀_2] ∧ res = .int «%result₉» ∧ isUInt64 s₀_1 ∧ isUInt64 s₀_2 ∧ (isSInt32 «%result₉»)
      | _, _, _, _ => False }

/-- `let last s = ...`, with its contract. -/
def last₈_fn : RecFun where
  name := ⟨8, "last"⟩
  recursive := false
  x := ⟨0, "s"⟩
  body := (.letin ⟨1, "i"⟩ (.int 0) (.letrec ⟨4, "%loop"⟩ ⟨5, "i"⟩ (.ite (.binop .lt (.var ⟨5, "i"⟩) (.field (.var ⟨0, "s"⟩) 2)) (.letin ⟨7, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨5, "i"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨7, "i"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨2, "i"⟩ (.var ⟨5, "i"⟩) (.int 0)))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨1, "i"⟩))))
  ρ := []
  spec := last₈_spec

/-- The result of `last` is an integer. -/
theorem last₈_gives : last₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [last₈_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `last`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop4_sspec : FunSpec := Vc.ofContract loopContracts ⟨4, "%loop"⟩ [⟨0, "s"⟩]

/-- `loop4_sspec` says what the contract of the loop says. -/
theorem loop4_link :
    Vc.LocalLink loop4_sspec loopContracts ⟨4, "%loop"⟩ [⟨0, "s"⟩] [.int] .int := by
  refine Vc.ofContract_link rfl (fun E os h => by
    match os, h with
    | [o0], ⟨ho0, _⟩ =>
      simp only [ho0, List.zip, List.zipWith, List.lookup, Var.mk_beq_mk]
      rfl
    | [], h | _ :: _ :: _, h =>
      exact absurd (Vc.Lookups.length h) (by simp)) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0] =>
      obtain ⟨_, _, _, _, harg0, _⟩ := h
      exact ⟨⟨_, harg0⟩, trivial⟩
    | [] | _ :: _ :: _ => exact h.elim
  · intro _ vs μ v μ' h
    simp only [Formula.SlotKind.Fits] at h ⊢
    grind

/-- The proof obligation of `last`. If the proof fails, write one by hand. -/
theorem last₈_body : last₈_fn.BodyOk loopContracts [last₈_fn] := by
  intro s₀ μ ⟨s₀_0, s₀_1, s₀_2, hva, hr0, hr1, he0, hpre⟩
  apply Vc.vc_body [(⟨0, "s"⟩, .val)] []
    (fun («%result₉_v» : Value) (μ' : Store) => ∃ («%result₉» : Int), «%result₉_v» = .int «%result₉» ∧ μ <+: μ' ∧ (isSInt32 «%result₉»))
    [(⟨8, "last"⟩, none)] [(⟨4, "%loop"⟩, loop4_sspec)] [(⟨4, "%loop"⟩, ⟨[⟨0, "s"⟩], [.int], .int⟩)] true
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.and (.forall_ .store .tt (.forall_ .int .tt (.imp (.pre ⟨4, "%loop"⟩ [(.var ⟨0, "s"⟩), (.int (.tmp 2))] (.tmp 1)) (.and (.vok (.field 2 (.var ⟨0, "s"⟩))) (.forall_ .val (.vgives (.field 2 (.var ⟨0, "s"⟩)) (.tmp 3)) (.and (.isInt (.tmp 3)) (.forall_ .int (.veq (.tmp 3) (.int (.tmp 4))) (.forall_ .int (.imp (.lt (.tmp 2) (.tmp 4)) (.eq (.tmp 5) (.add (.tmp 2) (.lit 1)))) (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.and (.le (.lit 0) (.tmp 5)) (.le (.tmp 5) (.lit 18446744073709551615)))) (.forall_ .int (.imp (.lt (.tmp 2) (.tmp 4)) (.eq (.tmp 6) (.tmp 5))) (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.pre ⟨4, "%loop"⟩ [(.var ⟨0, "s"⟩), (.int (.tmp 6))] (.tmp 1))) (.forall_ .int .tt (.forall_ .store (.imp (.lt (.tmp 2) (.tmp 4)) (.postOf ⟨4, "%loop"⟩ [(.var ⟨0, "s"⟩), (.int (.tmp 6))] (.tmp 1) (.int (.tmp 7)) (.tmp 8))) (.forall_ .int (.imp (.not (.lt (.tmp 2) (.tmp 4))) (.eq (.tmp 9) (.tmp 2))) (.forall_ .int (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.eq (.tmp 10) (.tmp 7))) (.imp (.not (.lt (.tmp 2) (.tmp 4))) (.eq (.tmp 10) (.lit 0)))) (.forall_ .store (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.seq (.tmp 11) (.tmp 8))) (.imp (.not (.lt (.tmp 2) (.tmp 4))) (.seq (.tmp 11) (.tmp 1)))) (.postOf ⟨4, "%loop"⟩ [(.var ⟨0, "s"⟩), (.int (.tmp 2))] (.tmp 1) (.int (.tmp 10)) (.tmp 11)))))))))))))))))) (.and (.pre ⟨4, "%loop"⟩ [(.var ⟨0, "s"⟩), (.int (.tmp 0))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨4, "%loop"⟩ [(.var ⟨0, "s"⟩), (.int (.tmp 0))] .init (.int (.tmp 1)) (.tmp 2)) (.post (.tmp 2) [(.int (.tmp 1))]))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop4_link⟩, trivial⟩)
    (fun _ _ ⟨«%result₉», hres, hf0, h⟩ => .intro s₀_0 (.intro s₀_1 (.intro s₀_2 (.intro «%result₉» (⟨hf0, hva, hres, hr0, hr1, h⟩)))))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → ((∀ t1 : Store, True → (∀ t2 : Int, True → ((loop4_sspec.pre [s₀, (Value.int t2)] (t1)) → ((Outcome.isOk (fieldV s₀ 2) = true) ∧ (∀ t3 : Value, ((fieldV s₀ 2) = .ok t3) → ((Value.isInt t3 = true) ∧ (∀ t4 : Int, (t3 = (Value.int t4)) → (∀ t5 : Int, ((t2 < t4) → (t5 = (t2 + (1 : Int)))) → (((t2 < t4) → (((0 : Int) ≤ t5) ∧ (t5 ≤ (18446744073709551615 : Int)))) ∧ (∀ t6 : Int, ((t2 < t4) → (t6 = t5)) → (((t2 < t4) → (loop4_sspec.pre [s₀, (Value.int t6)] (t1))) ∧ (∀ t7 : Int, True → (∀ t8 : Store, ((t2 < t4) → (loop4_sspec.post [s₀, (Value.int t6)] (t1) (Value.int t7) (t8))) → (∀ t9 : Int, ((¬ (t2 < t4)) → (t9 = t2)) → (∀ t10 : Int, (((t2 < t4) → (t10 = t7)) ∧ ((¬ (t2 < t4)) → (t10 = (0 : Int)))) → (∀ t11 : Store, (((t2 < t4) → (t11 = t8)) ∧ ((¬ (t2 < t4)) → (t11 = t1))) → (loop4_sspec.post [s₀, (Value.int t2)] (t1) (Value.int t10) (t11)))))))))))))))))) ∧ ((loop4_sspec.pre [s₀, (Value.int t0)] (μ)) ∧ (∀ t1 : Int, True → (∀ t2 : Store, (loop4_sspec.post [s₀, (Value.int t0)] (μ) (Value.int t1) (t2)) → (∃ («%result₉» : Int), (Value.int t1) = .int «%result₉» ∧ μ <+: t2 ∧ (isSInt32 «%result₉»))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop4_sspec, Vc.ofContract, Vc.splitEnv, loopContracts, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Int.reduceBEq, Bool.false_and, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `last` meets its contract: every call of `last` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem last₈_correct : last₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [last₈_fn]) (.cons .nil last₈_body) (by simp)

/-- The contract of `clear`. -/
def clear₂₅_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (s₁₀_0 : Diva.Value) (s₁₀_1 : Int) (s₁₀_2 : Int), arg0 = .record [s₁₀_0, .int s₁₀_1, .int s₁₀_2] ∧ isUInt64 s₁₀_1 ∧ isUInt64 s₁₀_2 ∧ Diva.Store.elemsIn μ s₁₀_0 (fun x => isSInt32 x) ∧ ((s₁₀_1 + s₁₀_2) ≤ (Diva.Store.alen μ s₁₀_0)) ∧ ((¬ (s₁₀_2 > 0)) ∨ ((0 ≤ 0) ∧ (0 < s₁₀_2))) ∧ ((s₁₀_2 > 0) ∧ ((Diva.Store.elem μ s₁₀_0 (s₁₀_1 + 0)) = 3))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (s₁₀_0 : Diva.Value) (s₁₀_1 : Int) (s₁₀_2 : Int), Diva.Store.frame μ μ' [s₁₀_0] ∧ Diva.Store.elemsIn μ' s₁₀_0 (fun x => isSInt32 x) ∧ arg0 = .record [s₁₀_0, .int s₁₀_1, .int s₁₀_2] ∧ isUInt64 s₁₀_1 ∧ isUInt64 s₁₀_2 ∧ True
      | _, _, _, _ => False }

/-- `let clear s = ...`, with its contract. -/
def clear₂₅_fn : RecFun where
  name := ⟨25, "clear"⟩
  recursive := false
  x := ⟨10, "s"⟩
  body := (.letin ⟨11, "i"⟩ (.int 0) (.letrec ⟨12, "%loop"⟩ ⟨13, "i"⟩ (.ite (.binop .lt (.var ⟨13, "i"⟩) (.field (.var ⟨10, "s"⟩) 2)) (.letin ⟨14, "%v"⟩ (.int 0) (.letin ⟨15, "%s"⟩ (.var ⟨10, "s"⟩) (.letin ⟨16, "%i"⟩ (.var ⟨13, "i"⟩) (.letin ⟨17, "%l"⟩ (.field (.var ⟨15, "%s"⟩) 2) (.letin ⟨18, "_"⟩ (.assert (.binop .lt (.var ⟨16, "%i"⟩) (.var ⟨17, "%l"⟩))) (.letin ⟨22, "_"⟩ (.letin ⟨19, "%v"⟩ (.var ⟨14, "%v"⟩) (.letin ⟨20, "%a"⟩ (.field (.var ⟨15, "%s"⟩) 0) (.letin ⟨21, "%i"⟩ (.binop .add (.field (.var ⟨15, "%s"⟩) 1) (.var ⟨16, "%i"⟩)) (.set (.var ⟨20, "%a"⟩) (.var ⟨21, "%i"⟩) (.var ⟨19, "%v"⟩))))) (.letin ⟨24, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨13, "i"⟩) (.int 1)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨24, "i"⟩))))))))) .unit) (.app (.var ⟨12, "%loop"⟩) (.var ⟨11, "i"⟩))))
  ρ := [(⟨8, "last"⟩, last₈_fn.clos)]
  spec := clear₂₅_spec

/-- The contract on the store of a loop of `clear`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop12_sspec : FunSpec := Vc.ofContract loopContracts ⟨12, "%loop"⟩ [⟨10, "s"⟩]

/-- `loop12_sspec` says what the contract of the loop says. -/
theorem loop12_link :
    Vc.LocalLink loop12_sspec loopContracts ⟨12, "%loop"⟩ [⟨10, "s"⟩] [.int] .val := by
  refine Vc.ofContract_link rfl (fun E os h => by
    match os, h with
    | [o0], ⟨ho0, _⟩ =>
      simp only [ho0, List.zip, List.zipWith, List.lookup, Var.mk_beq_mk]
      rfl
    | [], h | _ :: _ :: _, h =>
      exact absurd (Vc.Lookups.length h) (by simp)) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0] =>
      obtain ⟨_, _, _, _, harg0, _⟩ := h
      exact ⟨⟨_, harg0⟩, trivial⟩
    | [] | _ :: _ :: _ => exact h.elim
  · exact fun _ => trivial

/-- The proof obligation of `clear`. If the proof fails, write one by hand. -/
theorem clear₂₅_body : clear₂₅_fn.BodyOk loopContracts [clear₂₅_fn, last₈_fn] := by
  intro s₁₀ μ ⟨s₁₀_0, s₁₀_1, s₁₀_2, hva, hr0, hr1, he0, hpre⟩
  apply Vc.vc_body_unit [(⟨10, "s"⟩, .val)] []
    (fun μ' : Store => Diva.Store.frame μ μ' [s₁₀_0] ∧ Diva.Store.elemsIn μ' s₁₀_0 (fun x => isSInt32 x) ∧ True)
    [(⟨25, "clear"⟩, none), (⟨8, "last"⟩, none)] [(⟨12, "%loop"⟩, loop12_sspec)] [(⟨12, "%loop"⟩, ⟨[⟨10, "s"⟩], [.int], .val⟩)]
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.and (.forall_ .store .tt (.forall_ .int .tt (.imp (.pre ⟨12, "%loop"⟩ [(.var ⟨10, "s"⟩), (.int (.tmp 2))] (.tmp 1)) (.and (.vok (.field 2 (.var ⟨10, "s"⟩))) (.forall_ .val (.vgives (.field 2 (.var ⟨10, "s"⟩)) (.tmp 3)) (.and (.isInt (.tmp 3)) (.forall_ .int (.veq (.tmp 3) (.int (.tmp 4))) (.forall_ .int (.imp (.lt (.tmp 2) (.tmp 4)) (.eq (.tmp 5) (.lit 0))) (.forall_ .int (.imp (.lt (.tmp 2) (.tmp 4)) (.eq (.tmp 6) (.tmp 2))) (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.vok (.field 2 (.var ⟨10, "s"⟩)))) (.forall_ .val (.imp (.lt (.tmp 2) (.tmp 4)) (.vgives (.field 2 (.var ⟨10, "s"⟩)) (.tmp 7))) (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.isInt (.tmp 7))) (.forall_ .int (.imp (.lt (.tmp 2) (.tmp 4)) (.veq (.tmp 7) (.int (.tmp 8)))) (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.lt (.tmp 6) (.tmp 8))) (.forall_ .int (.imp (.lt (.tmp 2) (.tmp 4)) (.eq (.tmp 9) (.tmp 5))) (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.vok (.field 0 (.var ⟨10, "s"⟩)))) (.forall_ .val (.imp (.lt (.tmp 2) (.tmp 4)) (.vgives (.field 0 (.var ⟨10, "s"⟩)) (.tmp 10))) (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.vok (.field 1 (.var ⟨10, "s"⟩)))) (.forall_ .val (.imp (.lt (.tmp 2) (.tmp 4)) (.vgives (.field 1 (.var ⟨10, "s"⟩)) (.tmp 11))) (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.isInt (.tmp 11))) (.forall_ .int (.imp (.lt (.tmp 2) (.tmp 4)) (.veq (.tmp 11) (.int (.tmp 12)))) (.forall_ .int (.imp (.lt (.tmp 2) (.tmp 4)) (.eq (.tmp 13) (.add (.tmp 12) (.tmp 6)))) (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.ok (.tmp 1) (.set (.tmp 10) (.int (.tmp 13)) (.int (.tmp 9))))) (.forall_ .int (.imp (.lt (.tmp 2) (.tmp 4)) (.eq (.tmp 14) (.add (.tmp 2) (.lit 1)))) (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.and (.le (.lit 0) (.tmp 14)) (.le (.tmp 14) (.lit 18446744073709551615)))) (.forall_ .int (.imp (.lt (.tmp 2) (.tmp 4)) (.eq (.tmp 15) (.tmp 14))) (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.pre ⟨12, "%loop"⟩ [(.var ⟨10, "s"⟩), (.int (.tmp 15))] (.after (.tmp 1) (.set (.tmp 10) (.int (.tmp 13)) (.int (.tmp 9)))))) (.forall_ .val .tt (.forall_ .store (.imp (.lt (.tmp 2) (.tmp 4)) (.postOf ⟨12, "%loop"⟩ [(.var ⟨10, "s"⟩), (.int (.tmp 15))] (.after (.tmp 1) (.set (.tmp 10) (.int (.tmp 13)) (.int (.tmp 9)))) (.tmp 16) (.tmp 17))) (.forall_ .val (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.veq (.tmp 18) (.tmp 16))) (.imp (.not (.lt (.tmp 2) (.tmp 4))) (.veq (.tmp 18) .unit))) (.forall_ .store (.and (.imp (.lt (.tmp 2) (.tmp 4)) (.seq (.tmp 19) (.tmp 17))) (.imp (.not (.lt (.tmp 2) (.tmp 4))) (.seq (.tmp 19) (.tmp 1)))) (.postOf ⟨12, "%loop"⟩ [(.var ⟨10, "s"⟩), (.int (.tmp 2))] (.tmp 1) (.tmp 18) (.tmp 19))))))))))))))))))))))))))))))))) (.and (.pre ⟨12, "%loop"⟩ [(.var ⟨10, "s"⟩), (.int (.tmp 0))] .init) (.forall_ .val .tt (.forall_ .store (.postOf ⟨12, "%loop"⟩ [(.var ⟨10, "s"⟩), (.int (.tmp 0))] .init (.tmp 1) (.tmp 2)) (.post (.tmp 2) []))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop12_link⟩, trivial⟩)
    (fun _ _ ⟨hf0, hee0, h⟩ => .intro s₁₀_0 (.intro s₁₀_1 (.intro s₁₀_2 (⟨hf0, hee0, hva, hr0, hr1, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → ((∀ t1 : Store, True → (∀ t2 : Int, True → ((loop12_sspec.pre [s₁₀, (Value.int t2)] (t1)) → ((Outcome.isOk (fieldV s₁₀ 2) = true) ∧ (∀ t3 : Value, ((fieldV s₁₀ 2) = .ok t3) → ((Value.isInt t3 = true) ∧ (∀ t4 : Int, (t3 = (Value.int t4)) → (∀ t5 : Int, ((t2 < t4) → (t5 = (0 : Int))) → (∀ t6 : Int, ((t2 < t4) → (t6 = t2)) → (((t2 < t4) → (Outcome.isOk (fieldV s₁₀ 2) = true)) ∧ (∀ t7 : Value, ((t2 < t4) → ((fieldV s₁₀ 2) = .ok t7)) → (((t2 < t4) → (Value.isInt t7 = true)) ∧ (∀ t8 : Int, ((t2 < t4) → (t7 = (Value.int t8))) → (((t2 < t4) → (t6 < t8)) ∧ (∀ t9 : Int, ((t2 < t4) → (t9 = t5)) → (((t2 < t4) → (Outcome.isOk (fieldV s₁₀ 0) = true)) ∧ (∀ t10 : Value, ((t2 < t4) → ((fieldV s₁₀ 0) = .ok t10)) → (((t2 < t4) → (Outcome.isOk (fieldV s₁₀ 1) = true)) ∧ (∀ t11 : Value, ((t2 < t4) → ((fieldV s₁₀ 1) = .ok t11)) → (((t2 < t4) → (Value.isInt t11 = true)) ∧ (∀ t12 : Int, ((t2 < t4) → (t11 = (Value.int t12))) → (∀ t13 : Int, ((t2 < t4) → (t13 = (t12 + t6))) → (((t2 < t4) → (Outcome.isOk (setV t1 t10 (Value.int t13) (Value.int t9)).1 = true)) ∧ (∀ t14 : Int, ((t2 < t4) → (t14 = (t2 + (1 : Int)))) → (((t2 < t4) → (((0 : Int) ≤ t14) ∧ (t14 ≤ (18446744073709551615 : Int)))) ∧ (∀ t15 : Int, ((t2 < t4) → (t15 = t14)) → (((t2 < t4) → (loop12_sspec.pre [s₁₀, (Value.int t15)] ((setV t1 t10 (Value.int t13) (Value.int t9)).2))) ∧ (∀ t16 : Value, True → (∀ t17 : Store, ((t2 < t4) → (loop12_sspec.post [s₁₀, (Value.int t15)] ((setV t1 t10 (Value.int t13) (Value.int t9)).2) t16 (t17))) → (∀ t18 : Value, (((t2 < t4) → (t18 = t16)) ∧ ((¬ (t2 < t4)) → (t18 = Value.unit))) → (∀ t19 : Store, (((t2 < t4) → (t19 = t17)) ∧ ((¬ (t2 < t4)) → (t19 = t1))) → (loop12_sspec.post [s₁₀, (Value.int t2)] (t1) t18 (t19))))))))))))))))))))))))))))))))) ∧ ((loop12_sspec.pre [s₁₀, (Value.int t0)] (μ)) ∧ (∀ t1 : Value, True → (∀ t2 : Store, (loop12_sspec.post [s₁₀, (Value.int t0)] (μ) t1 (t2)) → (Diva.Store.frame μ t2 [s₁₀_0] ∧ Diva.Store.elemsIn t2 s₁₀_0 (fun x => isSInt32 x) ∧ True)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop12_sspec, Vc.ofContract, Vc.splitEnv, loopContracts, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Int.reduceBEq, Bool.false_and, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `clear` meets its contract: every call of `clear` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clear₂₅_correct : clear₂₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [clear₂₅_fn, last₈_fn]) (.cons (.cons .nil last₈_body) clear₂₅_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (let %a = (Array.make 1 3) in %a) in (let _ = (clear (let %s = a in {%s; 0; 1})) in (let _ = (last (let %s = a in {%s; 0; 1})) in 0)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [clear₂₅_fn, last₈_fn] (.letin ⟨28, "a"⟩ (.letin ⟨27, "%a"⟩ (.alloc 0 (.int 1) (.int 3)) (.var ⟨27, "%a"⟩)) (.letin ⟨30, "_"⟩ (.app (.var ⟨25, "clear"⟩) (.letin ⟨29, "%s"⟩ (.var ⟨28, "a"⟩) (.record [(.var ⟨29, "%s"⟩), (.int 0), (.int 1)]))) (.letin ⟨32, "_"⟩ (.app (.var ⟨8, "last"⟩) (.letin ⟨31, "%s"⟩ (.var ⟨28, "a"⟩) (.record [(.var ⟨31, "%s"⟩), (.int 0), (.int 1)]))) (.int 0)))) (fun _ _ => True) [(⟨25, "clear"⟩, clear₂₅_fn.clos), (⟨8, "last"⟩, last₈_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨25, "clear"⟩, some ⟨1, [], .val⟩), (⟨8, "last"⟩, some ⟨1, [], .int⟩)] [] []
    (.and (.ok .init (.alloc (.int (.lit 1)) (.int (.lit 3)))) (.forall_ .val (.gives .init (.alloc (.int (.lit 1)) (.int (.lit 3))) (.tmp 0)) (.forall_ .val (.vgives (.record (.cons (.tmp 0) (.cons (.int (.lit 0)) (.cons (.int (.lit 1)) .nil)))) (.tmp 1)) (.and (.pre ⟨25, "clear"⟩ [(.tmp 1)] (.after .init (.alloc (.int (.lit 1)) (.int (.lit 3))))) (.forall_ .val .tt (.forall_ .store (.postOf ⟨25, "clear"⟩ [(.tmp 1)] (.after .init (.alloc (.int (.lit 1)) (.int (.lit 3)))) (.tmp 2) (.tmp 3)) (.forall_ .val (.vgives (.record (.cons (.tmp 0) (.cons (.int (.lit 0)) (.cons (.int (.lit 1)) .nil)))) (.tmp 4)) (.and (.pre ⟨8, "last"⟩ [(.tmp 4)] (.tmp 3)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨8, "last"⟩ [(.tmp 4)] (.tmp 3) (.int (.tmp 5)) (.tmp 6)) (.forall_ .int (.eq (.tmp 7) (.tmp 5)) (.post (.tmp 6) []))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, trivial⟩, rfl, ⟨rfl, rfl, rfl, last₈_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((Outcome.isOk (allocV μ (Value.int (1 : Int)) (Value.int (3 : Int))).1 = true) ∧ (∀ t0 : Value, ((allocV μ (Value.int (1 : Int)) (Value.int (3 : Int))).1 = .ok t0) → (∀ t1 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (1 : Int)) Value.nil)))))) = .ok t1) → ((clear₂₅_spec.pre [t1] ((allocV μ (Value.int (1 : Int)) (Value.int (3 : Int))).2)) ∧ (∀ t2 : Value, True → (∀ t3 : Store, (clear₂₅_spec.post [t1] ((allocV μ (Value.int (1 : Int)) (Value.int (3 : Int))).2) t2 (t3)) → (∀ t4 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (1 : Int)) Value.nil)))))) = .ok t4) → ((last₈_spec.pre [t4] (t3)) ∧ (∀ t5 : Int, True → (∀ t6 : Store, (last₈_spec.post [t4] (t3) (Value.int t5) (t6)) → (∀ t7 : Int, (t7 = t5) → True)))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, clear₂₅_spec, last₈_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let a = (let %a = (Array.make 1 3) in %a) in (let _ = (clear (let %s = a in {%s; 0; 1})) in (let _ = (last (let %s = a in {%s; 0; 1})) in 0)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨28, "a"⟩ (.letin ⟨27, "%a"⟩ (.alloc 0 (.int 1) (.int 3)) (.var ⟨27, "%a"⟩)) (.letin ⟨30, "_"⟩ (.app (.var ⟨25, "clear"⟩) (.letin ⟨29, "%s"⟩ (.var ⟨28, "a"⟩) (.record [(.var ⟨29, "%s"⟩), (.int 0), (.int 1)]))) (.letin ⟨32, "_"⟩ (.app (.var ⟨8, "last"⟩) (.letin ⟨31, "%s"⟩ (.var ⟨28, "a"⟩) (.record [(.var ⟨31, "%s"⟩), (.int 0), (.int 1)]))) (.int 0)))) (fun _ _ => True) [(⟨25, "clear"⟩, clear₂₅_fn.clos), (⟨8, "last"⟩, last₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [clear₂₅_fn, last₈_fn]) (.cons (.cons .nil last₈_body) clear₂₅_body) (top1_wp μ)
