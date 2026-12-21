import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 3 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (x₄ : Int) (x₀ : Int), arg0 = .int x₄ ∧ ρ.lookup ⟨0, "x"⟩ = some (.int x₀) ∧ (isSInt32 x₀) ∧ (isSInt32 x₄)
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₈» : Int), res = .int «%result₈» ∧ (isSInt32 «%result₈») ∧ («%result₈» ≤ 0) }
  | 12 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (x₁₃ : Int) (x₉ : Int), arg0 = .int x₁₃ ∧ ρ.lookup ⟨9, "x"⟩ = some (.int x₉) ∧ (isSInt32 x₉) ∧ (isSInt32 x₁₃)
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₁₇» : Int), res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ ((«%result₁₇» ≤ 0) ∨ («%result₁₇» ≥ 1000)) }
  | _ => none

/-- The contract of `halve`. -/
def halve₇_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) («%result₈» : Int), arg0 = .int x₀ ∧ res = .int «%result₈» ∧ (isSInt32 «%result₈») ∧ («%result₈» ≤ 0)
      | _, _, _, _ => False }

/-- `let halve x = ...`, with its contract. -/
def halve₇_fn : RecFun where
  name := ⟨7, "halve"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letrec ⟨3, "%loop"⟩ ⟨4, "x"⟩ (.ite (.binop .gt (.var ⟨4, "x"⟩) (.int 0)) (.letin ⟨6, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .div (.var ⟨4, "x"⟩) (.int 2)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨3, "%loop"⟩) (.var ⟨6, "x"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨1, "x"⟩ (.var ⟨4, "x"⟩) (.var ⟨1, "x"⟩)))) (.app (.var ⟨3, "%loop"⟩) (.var ⟨0, "x"⟩)))
  ρ := []
  spec := halve₇_spec

/-- The result of `halve` is an integer. -/
theorem halve₇_gives : halve₇_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [halve₇_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `halve`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop3_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨3, "%loop"⟩ [⟨0, "x"⟩]

/-- `loop3_sspec` says what the contract of the loop says. -/
theorem loop3_link :
    (Vc.LocalSpec.store loop3_sspec).LocalLink loopContracts ⟨3, "%loop"⟩ [⟨0, "x"⟩] [.int] .int := by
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

/-- The proof obligation of `halve`. If the proof fails, write one by hand. -/
theorem halve₇_body : halve₇_fn.BodyOk loopContracts [halve₇_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun («%result₈_v» : Value) (μ' : Store) => ∃ («%result₈» : Int), «%result₈_v» = .int «%result₈» ∧ (isSInt32 «%result₈») ∧ («%result₈» ≤ 0))
    [(⟨7, "halve"⟩, none)] [.value] [.store loop3_sspec] [(⟨3, "%loop"⟩, ⟨1, [⟨0, "x"⟩], [.int], true, .int⟩)] true
    (.and (.forallStore .tt (.forallInt .tt (.imp (.appS 3 [(.tmp 0)] [(.int (.var ⟨0, "x"⟩)), (.int (.tmp 1))]) (.forallInt (.imp (.lt (.lit 0) (.tmp 1)) (.eq (.tmp 2) (.div (.tmp 1) (.lit 2)))) (.and (.imp (.lt (.lit 0) (.tmp 1)) (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647)))) (.forallInt (.imp (.lt (.lit 0) (.tmp 1)) (.eq (.tmp 3) (.tmp 2))) (.and (.imp (.lt (.lit 0) (.tmp 1)) (.appS 3 [(.tmp 0)] [(.int (.var ⟨0, "x"⟩)), (.int (.tmp 3))])) (.forallInt .tt (.forallStore (.imp (.lt (.lit 0) (.tmp 1)) (.appS 4 [(.tmp 0), (.tmp 5)] [(.int (.var ⟨0, "x"⟩)), (.int (.tmp 3)), (.int (.tmp 4))])) (.forallInt (.imp (.not (.lt (.lit 0) (.tmp 1))) (.eq (.tmp 6) (.tmp 1))) (.forallInt (.and (.imp (.lt (.lit 0) (.tmp 1)) (.eq (.tmp 7) (.tmp 4))) (.imp (.not (.lt (.lit 0) (.tmp 1))) (.eq (.tmp 7) (.tmp 6)))) (.forallStore (.and (.imp (.lt (.lit 0) (.tmp 1)) (.seq (.tmp 8) (.tmp 5))) (.imp (.not (.lt (.lit 0) (.tmp 1))) (.seq (.tmp 8) (.tmp 0)))) (.appS 4 [(.tmp 0), (.tmp 8)] [(.int (.var ⟨0, "x"⟩)), (.int (.tmp 1)), (.int (.tmp 7))]))))))))))))) (.and (.appS 3 [.init] [(.int (.var ⟨0, "x"⟩)), (.int (.var ⟨0, "x"⟩))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.var ⟨0, "x"⟩)), (.int (.var ⟨0, "x"⟩)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] [(.int (.tmp 0))])))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop3_link⟩, trivial⟩)
    (fun _ _ ⟨«%result₈», hres, h⟩ => .intro x₀ (.intro «%result₈» (⟨rfl, hres, h⟩)))
  kernel_show (((∀ t0 : Store, True → (∀ t1 : Int, True → ((loop3_sspec.pre (t0) [(Value.int x₀), (Value.int t1)]) → (∀ t2 : Int, (((0 : Int) < t1) → (t2 = (Int.tdiv t1 (2 : Int)))) → ((((0 : Int) < t1) → (((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int)))) ∧ (∀ t3 : Int, (((0 : Int) < t1) → (t3 = t2)) → ((((0 : Int) < t1) → (loop3_sspec.pre (t0) [(Value.int x₀), (Value.int t3)])) ∧ (∀ t4 : Int, True → (∀ t5 : Store, (((0 : Int) < t1) → (loop3_sspec.post (t0) (t5) [(Value.int x₀), (Value.int t3), (Value.int t4)])) → (∀ t6 : Int, ((¬ ((0 : Int) < t1)) → (t6 = t1)) → (∀ t7 : Int, ((((0 : Int) < t1) → (t7 = t4)) ∧ ((¬ ((0 : Int) < t1)) → (t7 = t6))) → (∀ t8 : Store, ((((0 : Int) < t1) → (t8 = t5)) ∧ ((¬ ((0 : Int) < t1)) → (t8 = t0))) → (loop3_sspec.post (t0) (t8) [(Value.int x₀), (Value.int t1), (Value.int t7)]))))))))))))) ∧ ((loop3_sspec.pre (μ) [(Value.int x₀), (Value.int x₀)]) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (loop3_sspec.post (μ) (t1) [(Value.int x₀), (Value.int x₀), (Value.int t0)]) → (∃ («%result₈» : Int), (Value.int t0) = .int «%result₈» ∧ (isSInt32 «%result₈») ∧ («%result₈» ≤ 0)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop3_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `halve` meets its contract: every call of `halve` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem halve₇_correct : halve₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [halve₇_fn]) (.cons .nil halve₇_body) (by simp)

/-- The contract of `grow`. -/
def grow₁₆_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₉ : Int), arg0 = .int x₉ ∧ (isSInt32 x₉)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₉ : Int) («%result₁₇» : Int), arg0 = .int x₉ ∧ res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ ((«%result₁₇» ≤ 0) ∨ («%result₁₇» ≥ 1000))
      | _, _, _, _ => False }

/-- `let grow x = ...`, with its contract. -/
def grow₁₆_fn : RecFun where
  name := ⟨16, "grow"⟩
  recursive := false
  x := ⟨9, "x"⟩
  body := (.letrec ⟨12, "%loop"⟩ ⟨13, "x"⟩ (.ite (.ite (.binop .gt (.var ⟨13, "x"⟩) (.int 0)) (.binop .lt (.var ⟨13, "x"⟩) (.int 1000)) (.bool false)) (.letin ⟨15, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨13, "x"⟩) (.int 2)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨15, "x"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨10, "x"⟩ (.var ⟨13, "x"⟩) (.var ⟨10, "x"⟩)))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨9, "x"⟩)))
  ρ := [(⟨7, "halve"⟩, halve₇_fn.clos)]
  spec := grow₁₆_spec

/-- The result of `grow` is an integer. -/
theorem grow₁₆_gives : grow₁₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [grow₁₆_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `grow`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop12_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨12, "%loop"⟩ [⟨9, "x"⟩]

/-- `loop12_sspec` says what the contract of the loop says. -/
theorem loop12_link :
    (Vc.LocalSpec.store loop12_sspec).LocalLink loopContracts ⟨12, "%loop"⟩ [⟨9, "x"⟩] [.int] .int := by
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

/-- The proof obligation of `grow`. If the proof fails, write one by hand. -/
theorem grow₁₆_body : grow₁₆_fn.BodyOk loopContracts [grow₁₆_fn, halve₇_fn] := by
  intro va μ ⟨x₉, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨9, "x"⟩] [] [] []
    (fun («%result₁₇_v» : Value) (μ' : Store) => ∃ («%result₁₇» : Int), «%result₁₇_v» = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ ((«%result₁₇» ≤ 0) ∨ («%result₁₇» ≥ 1000)))
    [(⟨16, "grow"⟩, none), (⟨7, "halve"⟩, none)] [.value, .value] [.store loop12_sspec] [(⟨12, "%loop"⟩, ⟨2, [⟨9, "x"⟩], [.int], true, .int⟩)] true
    (.and (.forallStore .tt (.forallInt .tt (.imp (.appS 5 [(.tmp 0)] [(.int (.var ⟨9, "x"⟩)), (.int (.tmp 1))]) (.forallInt (.imp (.and (.lt (.lit 0) (.tmp 1)) (.lt (.tmp 1) (.lit 1000))) (.eq (.tmp 2) (.mul (.tmp 1) (.lit 2)))) (.and (.imp (.and (.lt (.lit 0) (.tmp 1)) (.lt (.tmp 1) (.lit 1000))) (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647)))) (.forallInt (.imp (.and (.lt (.lit 0) (.tmp 1)) (.lt (.tmp 1) (.lit 1000))) (.eq (.tmp 3) (.tmp 2))) (.and (.imp (.and (.lt (.lit 0) (.tmp 1)) (.lt (.tmp 1) (.lit 1000))) (.appS 5 [(.tmp 0)] [(.int (.var ⟨9, "x"⟩)), (.int (.tmp 3))])) (.forallInt .tt (.forallStore (.imp (.and (.lt (.lit 0) (.tmp 1)) (.lt (.tmp 1) (.lit 1000))) (.appS 6 [(.tmp 0), (.tmp 5)] [(.int (.var ⟨9, "x"⟩)), (.int (.tmp 3)), (.int (.tmp 4))])) (.forallInt (.imp (.not (.and (.lt (.lit 0) (.tmp 1)) (.lt (.tmp 1) (.lit 1000)))) (.eq (.tmp 6) (.tmp 1))) (.forallInt (.and (.imp (.and (.lt (.lit 0) (.tmp 1)) (.lt (.tmp 1) (.lit 1000))) (.eq (.tmp 7) (.tmp 4))) (.imp (.not (.and (.lt (.lit 0) (.tmp 1)) (.lt (.tmp 1) (.lit 1000)))) (.eq (.tmp 7) (.tmp 6)))) (.forallStore (.and (.imp (.and (.lt (.lit 0) (.tmp 1)) (.lt (.tmp 1) (.lit 1000))) (.seq (.tmp 8) (.tmp 5))) (.imp (.not (.and (.lt (.lit 0) (.tmp 1)) (.lt (.tmp 1) (.lit 1000)))) (.seq (.tmp 8) (.tmp 0)))) (.appS 6 [(.tmp 0), (.tmp 8)] [(.int (.var ⟨9, "x"⟩)), (.int (.tmp 1)), (.int (.tmp 7))]))))))))))))) (.and (.appS 5 [.init] [(.int (.var ⟨9, "x"⟩)), (.int (.var ⟨9, "x"⟩))]) (.forallInt .tt (.forallStore (.appS 6 [.init, (.tmp 1)] [(.int (.var ⟨9, "x"⟩)), (.int (.var ⟨9, "x"⟩)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] [(.int (.tmp 0))])))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop12_link⟩, trivial⟩)
    (fun _ _ ⟨«%result₁₇», hres, h⟩ => .intro x₉ (.intro «%result₁₇» (⟨rfl, hres, h⟩)))
  kernel_show (((∀ t0 : Store, True → (∀ t1 : Int, True → ((loop12_sspec.pre (t0) [(Value.int x₉), (Value.int t1)]) → (∀ t2 : Int, ((((0 : Int) < t1) ∧ (t1 < (1000 : Int))) → (t2 = (t1 * (2 : Int)))) → (((((0 : Int) < t1) ∧ (t1 < (1000 : Int))) → (((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int)))) ∧ (∀ t3 : Int, ((((0 : Int) < t1) ∧ (t1 < (1000 : Int))) → (t3 = t2)) → (((((0 : Int) < t1) ∧ (t1 < (1000 : Int))) → (loop12_sspec.pre (t0) [(Value.int x₉), (Value.int t3)])) ∧ (∀ t4 : Int, True → (∀ t5 : Store, ((((0 : Int) < t1) ∧ (t1 < (1000 : Int))) → (loop12_sspec.post (t0) (t5) [(Value.int x₉), (Value.int t3), (Value.int t4)])) → (∀ t6 : Int, ((¬ (((0 : Int) < t1) ∧ (t1 < (1000 : Int)))) → (t6 = t1)) → (∀ t7 : Int, (((((0 : Int) < t1) ∧ (t1 < (1000 : Int))) → (t7 = t4)) ∧ ((¬ (((0 : Int) < t1) ∧ (t1 < (1000 : Int)))) → (t7 = t6))) → (∀ t8 : Store, (((((0 : Int) < t1) ∧ (t1 < (1000 : Int))) → (t8 = t5)) ∧ ((¬ (((0 : Int) < t1) ∧ (t1 < (1000 : Int)))) → (t8 = t0))) → (loop12_sspec.post (t0) (t8) [(Value.int x₉), (Value.int t1), (Value.int t7)]))))))))))))) ∧ ((loop12_sspec.pre (μ) [(Value.int x₉), (Value.int x₉)]) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (loop12_sspec.post (μ) (t1) [(Value.int x₉), (Value.int x₉), (Value.int t0)]) → (∃ («%result₁₇» : Int), (Value.int t0) = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ ((«%result₁₇» ≤ 0) ∨ («%result₁₇» ≥ 1000))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop12_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `grow` meets its contract: every call of `grow` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem grow₁₆_correct : grow₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [grow₁₆_fn, halve₇_fn]) (.cons (.cons .nil halve₇_body) grow₁₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (halve 37) in (grow 3))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [grow₁₆_fn, halve₇_fn] (.letin ⟨18, "_"⟩ (.app (.var ⟨7, "halve"⟩) (.int 37)) (.app (.var ⟨16, "grow"⟩) (.int 3))) (fun _ _ => True) [(⟨16, "grow"⟩, grow₁₆_fn.clos), (⟨7, "halve"⟩, halve₇_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨16, "grow"⟩, some 1), (⟨7, "halve"⟩, some 1)] [.int, .int] [] []
    (.and (.appS 3 [.init] [(.int (.lit 37))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.lit 37)), (.int (.tmp 0))]) (.forallInt (.eq (.tmp 2) (.tmp 0)) (.and (.appS 1 [(.tmp 1)] [(.int (.lit 3))]) (.forallInt .tt (.forallStore (.appS 2 [(.tmp 1), (.tmp 4)] [(.int (.lit 3)), (.int (.tmp 3))]) (.appS 0 [(.tmp 4)] []))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨grow₁₆_gives, halve₇_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((halve₇_spec.pre [(Value.int (37 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (halve₇_spec.post [(Value.int (37 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → ((grow₁₆_spec.pre [(Value.int (3 : Int))] (t1)) ∧ (∀ t3 : Int, True → (∀ t4 : Store, (grow₁₆_spec.post [(Value.int (3 : Int))] (t1) (Value.int t3) (t4)) → True)))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, grow₁₆_spec, halve₇_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (halve 37) in (grow 3))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨18, "_"⟩ (.app (.var ⟨7, "halve"⟩) (.int 37)) (.app (.var ⟨16, "grow"⟩) (.int 3))) (fun _ _ => True) [(⟨16, "grow"⟩, grow₁₆_fn.clos), (⟨7, "halve"⟩, halve₇_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [grow₁₆_fn, halve₇_fn]) (.cons (.cons .nil halve₇_body) grow₁₆_body) (top1_wp μ)
