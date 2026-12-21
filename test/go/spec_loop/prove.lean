import Diva.Verify.Vc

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
        | [arg0], _ => ∃ (i₅ : Int) (n₀ : Int), arg0 = .int i₅ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 i₅) ∧ ((0 ≤ i₅) ∧ (i₅ ≤ n₀))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₀ : Int) («%result₉» : Int), ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ res = .int «%result₉» ∧ (isSInt32 «%result₉») ∧ («%result₉» = n₀) }
  | _ => none

/-- The contract of `count`. -/
def count₈_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) («%result₉» : Int), arg0 = .int n₀ ∧ res = .int «%result₉» ∧ (isSInt32 «%result₉») ∧ («%result₉» = n₀)
      | _, _, _, _ => False }

/-- `let count n = ...`, with its contract. -/
def count₈_fn : RecFun where
  name := ⟨8, "count"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "i"⟩ (.int 0) (.letrec ⟨4, "%loop"⟩ ⟨5, "i"⟩ (.ite (.binop .lt (.var ⟨5, "i"⟩) (.var ⟨0, "n"⟩)) (.letin ⟨7, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨5, "i"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨7, "i"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨2, "i"⟩ (.var ⟨5, "i"⟩) (.var ⟨2, "i"⟩)))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨1, "i"⟩))))
  ρ := []
  spec := count₈_spec

/-- The result of `count` is an integer. -/
theorem count₈_gives : count₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [count₈_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `count`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop4_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨4, "%loop"⟩ [⟨0, "n"⟩]

/-- `loop4_sspec` says what the contract of the loop says. -/
theorem loop4_link :
    (Vc.LocalSpec.store loop4_sspec).LocalLink loopContracts ⟨4, "%loop"⟩ [⟨0, "n"⟩] [.int] .int := by
  refine Vc.StoreSpec.ofContract_link rfl (fun E os h => by
    match os, h with
    | [o0], ⟨ho0, _⟩ =>
      simp only [ho0, List.map, List.zip, List.zipWith, List.lookup, Var.mk_beq_mk]
      rfl
    | [], h | _ :: _ :: _, h =>
      exact absurd (Vc.Lookups.length h) (by simp)) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0] =>
      obtain ⟨_, _, harg0, _⟩ := h
      exact ⟨⟨_, harg0⟩, trivial⟩
    | [] | _ :: _ :: _ => exact h.elim
  · intro _ vs μ v μ' h
    simp only [Vc.ResKind.Fits] at h ⊢
    grind

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₈_body : count₈_fn.BodyOk loopContracts [count₈_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "n"⟩] [] [] []
    (fun («%result₉_v» : Value) (μ' : Store) => ∃ («%result₉» : Int), «%result₉_v» = .int «%result₉» ∧ (isSInt32 «%result₉») ∧ («%result₉» = n₀))
    [(⟨8, "count"⟩, none)] [.value] [.store loop4_sspec] [(⟨4, "%loop"⟩, ⟨1, [⟨0, "n"⟩], [.int], true, .int⟩)] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.and (.forallStore .tt (.forallInt .tt (.imp (.appS 3 [(.tmp 1)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 2))]) (.forallInt (.imp (.lt (.tmp 2) (.var ⟨0, "n"⟩)) (.eq (.tmp 3) (.add (.tmp 2) (.lit 1)))) (.and (.imp (.lt (.tmp 2) (.var ⟨0, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 2) (.var ⟨0, "n"⟩)) (.eq (.tmp 4) (.tmp 3))) (.and (.imp (.lt (.tmp 2) (.var ⟨0, "n"⟩)) (.appS 3 [(.tmp 1)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 4))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 2) (.var ⟨0, "n"⟩)) (.appS 4 [(.tmp 1), (.tmp 6)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 5))])) (.forallInt (.imp (.not (.lt (.tmp 2) (.var ⟨0, "n"⟩))) (.eq (.tmp 7) (.tmp 2))) (.forallInt (.and (.imp (.lt (.tmp 2) (.var ⟨0, "n"⟩)) (.eq (.tmp 8) (.tmp 5))) (.imp (.not (.lt (.tmp 2) (.var ⟨0, "n"⟩))) (.eq (.tmp 8) (.tmp 7)))) (.forallStore (.and (.imp (.lt (.tmp 2) (.var ⟨0, "n"⟩)) (.seq (.tmp 9) (.tmp 6))) (.imp (.not (.lt (.tmp 2) (.var ⟨0, "n"⟩))) (.seq (.tmp 9) (.tmp 1)))) (.appS 4 [(.tmp 1), (.tmp 9)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 8))]))))))))))))) (.and (.appS 3 [.init] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 2)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))]) (.appS 0 [(.tmp 2)] [(.int (.tmp 1))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop4_link⟩, trivial⟩)
    (fun _ _ ⟨«%result₉», hres, h⟩ => .intro n₀ (.intro «%result₉» (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → ((∀ t1 : Store, True → (∀ t2 : Int, True → ((loop4_sspec.pre (t1) [(Value.int n₀), (Value.int t2)]) → (∀ t3 : Int, ((t2 < n₀) → (t3 = (t2 + (1 : Int)))) → (((t2 < n₀) → (((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int)))) ∧ (∀ t4 : Int, ((t2 < n₀) → (t4 = t3)) → (((t2 < n₀) → (loop4_sspec.pre (t1) [(Value.int n₀), (Value.int t4)])) ∧ (∀ t5 : Int, True → (∀ t6 : Store, ((t2 < n₀) → (loop4_sspec.post (t1) (t6) [(Value.int n₀), (Value.int t4), (Value.int t5)])) → (∀ t7 : Int, ((¬ (t2 < n₀)) → (t7 = t2)) → (∀ t8 : Int, (((t2 < n₀) → (t8 = t5)) ∧ ((¬ (t2 < n₀)) → (t8 = t7))) → (∀ t9 : Store, (((t2 < n₀) → (t9 = t6)) ∧ ((¬ (t2 < n₀)) → (t9 = t1))) → (loop4_sspec.post (t1) (t9) [(Value.int n₀), (Value.int t2), (Value.int t8)]))))))))))))) ∧ ((loop4_sspec.pre (μ) [(Value.int n₀), (Value.int t0)]) ∧ (∀ t1 : Int, True → (∀ t2 : Store, (loop4_sspec.post (μ) (t2) [(Value.int n₀), (Value.int t0), (Value.int t1)]) → (∃ («%result₉» : Int), (Value.int t1) = .int «%result₉» ∧ (isSInt32 «%result₉») ∧ («%result₉» = n₀))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop4_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₈_correct : count₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [count₈_fn]) (.cons .nil count₈_body) (by simp)

/-- The proof obligation of the top-level expression `(count 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [count₈_fn] (.app (.var ⟨8, "count"⟩) (.int 5)) (fun _ _ => True) [(⟨8, "count"⟩, count₈_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨8, "count"⟩, some 1)] [.int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 5))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 5)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨count₈_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((count₈_spec.pre [(Value.int (5 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (count₈_spec.post [(Value.int (5 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, count₈_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(count 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨8, "count"⟩) (.int 5)) (fun _ _ => True) [(⟨8, "count"⟩, count₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [count₈_fn]) (.cons .nil count₈_body) (top1_wp μ)
