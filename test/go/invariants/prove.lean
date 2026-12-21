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
  | 16 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₁₇ : Int) (i₁₈ : Int) (n₁₀ : Int), arg0 = .int s₁₇ ∧ arg1 = .int i₁₈ ∧ ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 s₁₇) ∧ (isSInt32 i₁₈) ∧ ((0 ≤ i₁₈) ∧ (i₁₈ ≤ n₁₀)) ∧ (s₁₇ = (2 * i₁₈))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₀ : Int) («%result₂₄» : Int), ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ res = .int «%result₂₄» ∧ (isSInt32 «%result₂₄») ∧ («%result₂₄» = (2 * n₁₀)) }
  | 31 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₃₂ : Int) (i₃₃ : Int) (n₂₅ : Int), arg0 = .int s₃₂ ∧ arg1 = .int i₃₃ ∧ ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100)) ∧ (isSInt32 s₃₂) ∧ (isSInt32 i₃₃) ∧ (((0 ≤ i₃₃) ∧ (i₃₃ ≤ n₂₅)) ∧ (s₃₂ = (10 * i₃₃)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₂₅ : Int) («%result₄₈» : Int), ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ res = .int «%result₄₈» ∧ (isSInt32 «%result₄₈») ∧ («%result₄₈» = (10 * n₂₅)) }
  | 40 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₄₁ : Int) (j₄₂ : Int) (n₂₅ : Int) (i₃₃ : Int), arg0 = .int s₄₁ ∧ arg1 = .int j₄₂ ∧ ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ ρ.lookup ⟨33, "i"⟩ = some (.int i₃₃) ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100)) ∧ (isSInt32 s₄₁) ∧ (isSInt32 j₄₂) ∧ (((((0 ≤ j₄₂) ∧ (j₄₂ ≤ 10)) ∧ (0 ≤ i₃₃)) ∧ (i₃₃ < n₂₅)) ∧ (s₄₁ = ((10 * i₃₃) + j₄₂)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₂₅ : Int) («%result₄₈» : Int), ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ res = .int «%result₄₈» ∧ (isSInt32 «%result₄₈») ∧ («%result₄₈» = (10 * n₂₅)) }
  | 57 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₅₈ : Int) (k₅₉ : Int), arg0 = .int s₅₈ ∧ arg1 = .int k₅₉ ∧ (isSInt32 s₅₈) ∧ (isSInt32 k₅₉) ∧ (((0 ≤ k₅₉) ∧ (k₅₉ ≤ 5)) ∧ (s₅₈ = (3 * k₅₉)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result : Int), res = .int result ∧ True }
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

/-- The contract of `twice`. -/
def twice₂₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₀ : Int), arg0 = .int n₁₀ ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₀ : Int) («%result₂₄» : Int), arg0 = .int n₁₀ ∧ res = .int «%result₂₄» ∧ (isSInt32 «%result₂₄») ∧ («%result₂₄» = (2 * n₁₀))
      | _, _, _, _ => False }

/-- `let twice n = ...`, with its contract. -/
def twice₂₃_fn : RecFun where
  name := ⟨23, "twice"⟩
  recursive := false
  x := ⟨10, "n"⟩
  body := (.letin ⟨11, "s"⟩ (.int 0) (.letin ⟨12, "i"⟩ (.int 0) (.letrec ⟨16, "%loop"⟩ ⟨17, "s"⟩ (.lam ⟨18, "i"⟩ (.ite (.binop .lt (.var ⟨18, "i"⟩) (.var ⟨10, "n"⟩)) (.letin ⟨20, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨17, "s"⟩) (.int 2)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨22, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨18, "i"⟩) (.int 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨20, "s"⟩)) (.var ⟨22, "i"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨13, "s"⟩ (.var ⟨17, "s"⟩) (.letin ⟨14, "i"⟩ (.var ⟨18, "i"⟩) (.var ⟨13, "s"⟩)))))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨11, "s"⟩)) (.var ⟨12, "i"⟩)))))
  ρ := [(⟨8, "count"⟩, count₈_fn.clos)]
  spec := twice₂₃_spec

/-- The result of `twice` is an integer. -/
theorem twice₂₃_gives : twice₂₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [twice₂₃_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `twice`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop16_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨16, "%loop"⟩ [⟨10, "n"⟩]

/-- `loop16_sspec` says what the contract of the loop says. -/
theorem loop16_link :
    (Vc.LocalSpec.store loop16_sspec).LocalLink loopContracts ⟨16, "%loop"⟩ [⟨10, "n"⟩] [.int, .int] .int := by
  refine Vc.StoreSpec.ofContract_link rfl (fun E os h => by
    match os, h with
    | [o0], ⟨ho0, _⟩ =>
      simp only [ho0, List.map, List.zip, List.zipWith, List.lookup, Var.mk_beq_mk]
      rfl
    | [], h | _ :: _ :: _, h =>
      exact absurd (Vc.Lookups.length h) (by simp)) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0, arg1] =>
      obtain ⟨_, _, _, harg0, harg1, _⟩ := h
      exact ⟨⟨_, harg0⟩, ⟨_, harg1⟩, trivial⟩
    | [] | [_] | _ :: _ :: _ :: _ => exact h.elim
  · intro _ vs μ v μ' h
    simp only [Vc.ResKind.Fits] at h ⊢
    grind

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₃_body : twice₂₃_fn.BodyOk loopContracts [twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₁₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨10, "n"⟩] [] [] []
    (fun («%result₂₄_v» : Value) (μ' : Store) => ∃ («%result₂₄» : Int), «%result₂₄_v» = .int «%result₂₄» ∧ (isSInt32 «%result₂₄») ∧ («%result₂₄» = (2 * n₁₀)))
    [(⟨23, "twice"⟩, none), (⟨8, "count"⟩, none)] [.value, .value] [.store loop16_sspec] [(⟨16, "%loop"⟩, ⟨2, [⟨10, "n"⟩], [.int, .int], true, .int⟩)] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.and (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 5 [(.tmp 2)] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))]) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨10, "n"⟩)) (.eq (.tmp 5) (.add (.tmp 3) (.lit 2)))) (.and (.imp (.lt (.tmp 4) (.var ⟨10, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 5)) (.le (.tmp 5) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨10, "n"⟩)) (.eq (.tmp 6) (.tmp 5))) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨10, "n"⟩)) (.eq (.tmp 7) (.add (.tmp 4) (.lit 1)))) (.and (.imp (.lt (.tmp 4) (.var ⟨10, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨10, "n"⟩)) (.eq (.tmp 8) (.tmp 7))) (.and (.imp (.lt (.tmp 4) (.var ⟨10, "n"⟩)) (.appS 5 [(.tmp 2)] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 8))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 4) (.var ⟨10, "n"⟩)) (.appS 6 [(.tmp 2), (.tmp 10)] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 8)), (.int (.tmp 9))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.var ⟨10, "n"⟩))) (.eq (.tmp 11) (.tmp 3))) (.forallInt (.imp (.not (.lt (.tmp 4) (.var ⟨10, "n"⟩))) (.eq (.tmp 12) (.tmp 4))) (.forallInt (.and (.imp (.lt (.tmp 4) (.var ⟨10, "n"⟩)) (.eq (.tmp 13) (.tmp 9))) (.imp (.not (.lt (.tmp 4) (.var ⟨10, "n"⟩))) (.eq (.tmp 13) (.tmp 11)))) (.forallStore (.and (.imp (.lt (.tmp 4) (.var ⟨10, "n"⟩)) (.seq (.tmp 14) (.tmp 10))) (.imp (.not (.lt (.tmp 4) (.var ⟨10, "n"⟩))) (.seq (.tmp 14) (.tmp 2)))) (.appS 6 [(.tmp 2), (.tmp 14)] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4)), (.int (.tmp 13))])))))))))))))))))) (.and (.appS 5 [.init] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))]) (.forallInt .tt (.forallStore (.appS 6 [.init, (.tmp 3)] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop16_link⟩, trivial⟩)
    (fun _ _ ⟨«%result₂₄», hres, h⟩ => .intro n₁₀ (.intro «%result₂₄» (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((∀ t2 : Store, True → (∀ t3 : Int, True → (∀ t4 : Int, True → ((loop16_sspec.pre (t2) [(Value.int n₁₀), (Value.int t3), (Value.int t4)]) → (∀ t5 : Int, ((t4 < n₁₀) → (t5 = (t3 + (2 : Int)))) → (((t4 < n₁₀) → (((-2147483648 : Int) ≤ t5) ∧ (t5 ≤ (2147483647 : Int)))) ∧ (∀ t6 : Int, ((t4 < n₁₀) → (t6 = t5)) → (∀ t7 : Int, ((t4 < n₁₀) → (t7 = (t4 + (1 : Int)))) → (((t4 < n₁₀) → (((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int)))) ∧ (∀ t8 : Int, ((t4 < n₁₀) → (t8 = t7)) → (((t4 < n₁₀) → (loop16_sspec.pre (t2) [(Value.int n₁₀), (Value.int t6), (Value.int t8)])) ∧ (∀ t9 : Int, True → (∀ t10 : Store, ((t4 < n₁₀) → (loop16_sspec.post (t2) (t10) [(Value.int n₁₀), (Value.int t6), (Value.int t8), (Value.int t9)])) → (∀ t11 : Int, ((¬ (t4 < n₁₀)) → (t11 = t3)) → (∀ t12 : Int, ((¬ (t4 < n₁₀)) → (t12 = t4)) → (∀ t13 : Int, (((t4 < n₁₀) → (t13 = t9)) ∧ ((¬ (t4 < n₁₀)) → (t13 = t11))) → (∀ t14 : Store, (((t4 < n₁₀) → (t14 = t10)) ∧ ((¬ (t4 < n₁₀)) → (t14 = t2))) → (loop16_sspec.post (t2) (t14) [(Value.int n₁₀), (Value.int t3), (Value.int t4), (Value.int t13)])))))))))))))))))) ∧ ((loop16_sspec.pre (μ) [(Value.int n₁₀), (Value.int t0), (Value.int t1)]) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (loop16_sspec.post (μ) (t3) [(Value.int n₁₀), (Value.int t0), (Value.int t1), (Value.int t2)]) → (∃ («%result₂₄» : Int), (Value.int t2) = .int «%result₂₄» ∧ (isSInt32 «%result₂₄») ∧ («%result₂₄» = (2 * n₁₀))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop16_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₃_correct : twice₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₃_fn, count₈_fn]) (.cons (.cons .nil count₈_body) twice₂₃_body) (by simp)

/-- The contract of `tens`. -/
def tens₄₇_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₂₅ : Int), arg0 = .int n₂₅ ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂₅ : Int) («%result₄₈» : Int), arg0 = .int n₂₅ ∧ res = .int «%result₄₈» ∧ (isSInt32 «%result₄₈») ∧ («%result₄₈» = (10 * n₂₅))
      | _, _, _, _ => False }

/-- `let tens n = ...`, with its contract. -/
def tens₄₇_fn : RecFun where
  name := ⟨47, "tens"⟩
  recursive := false
  x := ⟨25, "n"⟩
  body := (.letin ⟨26, "s"⟩ (.int 0) (.letin ⟨27, "i"⟩ (.int 0) (.letrec ⟨31, "%loop"⟩ ⟨32, "s"⟩ (.lam ⟨33, "i"⟩ (.ite (.binop .lt (.var ⟨33, "i"⟩) (.var ⟨25, "n"⟩)) (.letin ⟨34, "j"⟩ (.int 0) (.letrec ⟨40, "%loop"⟩ ⟨41, "s"⟩ (.lam ⟨42, "j"⟩ (.ite (.binop .lt (.var ⟨42, "j"⟩) (.int 10)) (.letin ⟨44, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨41, "s"⟩) (.int 1)) (.letin ⟨43, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨46, "j"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨42, "j"⟩) (.int 1)) (.letin ⟨45, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨40, "%loop"⟩) (.var ⟨44, "s"⟩)) (.var ⟨46, "j"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨35, "s"⟩ (.var ⟨41, "s"⟩) (.letin ⟨36, "j"⟩ (.var ⟨42, "j"⟩) (.letin ⟨38, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨33, "i"⟩) (.int 1)) (.letin ⟨37, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨31, "%loop"⟩) (.var ⟨35, "s"⟩)) (.var ⟨38, "i"⟩)))))))) (.app (.app (.var ⟨40, "%loop"⟩) (.var ⟨32, "s"⟩)) (.var ⟨34, "j"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨28, "s"⟩ (.var ⟨32, "s"⟩) (.letin ⟨29, "i"⟩ (.var ⟨33, "i"⟩) (.var ⟨28, "s"⟩)))))) (.app (.app (.var ⟨31, "%loop"⟩) (.var ⟨26, "s"⟩)) (.var ⟨27, "i"⟩)))))
  ρ := [(⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := tens₄₇_spec

/-- The result of `tens` is an integer. -/
theorem tens₄₇_gives : tens₄₇_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [tens₄₇_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `tens`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop31_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨31, "%loop"⟩ [⟨25, "n"⟩]

/-- `loop31_sspec` says what the contract of the loop says. -/
theorem loop31_link :
    (Vc.LocalSpec.store loop31_sspec).LocalLink loopContracts ⟨31, "%loop"⟩ [⟨25, "n"⟩] [.int, .int] .int := by
  refine Vc.StoreSpec.ofContract_link rfl (fun E os h => by
    match os, h with
    | [o0], ⟨ho0, _⟩ =>
      simp only [ho0, List.map, List.zip, List.zipWith, List.lookup, Var.mk_beq_mk]
      rfl
    | [], h | _ :: _ :: _, h =>
      exact absurd (Vc.Lookups.length h) (by simp)) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0, arg1] =>
      obtain ⟨_, _, _, harg0, harg1, _⟩ := h
      exact ⟨⟨_, harg0⟩, ⟨_, harg1⟩, trivial⟩
    | [] | [_] | _ :: _ :: _ :: _ => exact h.elim
  · intro _ vs μ v μ' h
    simp only [Vc.ResKind.Fits] at h ⊢
    grind

/-- The contract on the store of a loop of `tens`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop40_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨40, "%loop"⟩ [⟨25, "n"⟩, ⟨33, "i"⟩]

/-- `loop40_sspec` says what the contract of the loop says. -/
theorem loop40_link :
    (Vc.LocalSpec.store loop40_sspec).LocalLink loopContracts ⟨40, "%loop"⟩ [⟨25, "n"⟩, ⟨33, "i"⟩] [.int, .int] .int := by
  refine Vc.StoreSpec.ofContract_link rfl (fun E os h => by
    match os, h with
    | [o0, o1], ⟨ho0, ho1, _⟩ =>
      simp only [ho0, ho1, List.map, List.zip, List.zipWith, List.lookup, Var.mk_beq_mk]
      rfl
    | [], h | [_], h | _ :: _ :: _ :: _, h =>
      exact absurd (Vc.Lookups.length h) (by simp)) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0, arg1] =>
      obtain ⟨_, _, _, _, harg0, harg1, _⟩ := h
      exact ⟨⟨_, harg0⟩, ⟨_, harg1⟩, trivial⟩
    | [] | [_] | _ :: _ :: _ :: _ => exact h.elim
  · intro _ vs μ v μ' h
    simp only [Vc.ResKind.Fits] at h ⊢
    grind

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₄₇_body : tens₄₇_fn.BodyOk loopContracts [tens₄₇_fn, twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₂₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨25, "n"⟩] [] [] []
    (fun («%result₄₈_v» : Value) (μ' : Store) => ∃ («%result₄₈» : Int), «%result₄₈_v» = .int «%result₄₈» ∧ (isSInt32 «%result₄₈») ∧ («%result₄₈» = (10 * n₂₅)))
    [(⟨47, "tens"⟩, none), (⟨23, "twice"⟩, none), (⟨8, "count"⟩, none)] [.value, .value, .value] [.store loop31_sspec, .store loop40_sspec] [(⟨31, "%loop"⟩, ⟨3, [⟨25, "n"⟩], [.int, .int], true, .int⟩), (⟨40, "%loop"⟩, ⟨4, [⟨25, "n"⟩, ⟨33, "i"⟩], [.int, .int], true, .int⟩)] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.and (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 7 [(.tmp 2)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))]) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨25, "n"⟩)) (.eq (.tmp 5) (.lit 0))) (.and (.imp (.lt (.tmp 4) (.var ⟨25, "n"⟩)) (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 9 [(.tmp 6)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 7)), (.int (.tmp 8))]) (.forallInt (.imp (.lt (.tmp 8) (.lit 10)) (.eq (.tmp 9) (.add (.tmp 7) (.lit 1)))) (.and (.imp (.lt (.tmp 8) (.lit 10)) (.and (.le (.lit (-2147483648)) (.tmp 9)) (.le (.tmp 9) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 8) (.lit 10)) (.eq (.tmp 10) (.tmp 9))) (.forallInt (.imp (.lt (.tmp 8) (.lit 10)) (.eq (.tmp 11) (.add (.tmp 8) (.lit 1)))) (.and (.imp (.lt (.tmp 8) (.lit 10)) (.and (.le (.lit (-2147483648)) (.tmp 11)) (.le (.tmp 11) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 8) (.lit 10)) (.eq (.tmp 12) (.tmp 11))) (.and (.imp (.lt (.tmp 8) (.lit 10)) (.appS 9 [(.tmp 6)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 10)), (.int (.tmp 12))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 8) (.lit 10)) (.appS 10 [(.tmp 6), (.tmp 14)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 10)), (.int (.tmp 12)), (.int (.tmp 13))])) (.forallInt (.imp (.not (.lt (.tmp 8) (.lit 10))) (.eq (.tmp 15) (.tmp 7))) (.forallInt (.imp (.not (.lt (.tmp 8) (.lit 10))) (.eq (.tmp 16) (.tmp 8))) (.forallInt (.imp (.not (.lt (.tmp 8) (.lit 10))) (.eq (.tmp 17) (.add (.tmp 4) (.lit 1)))) (.and (.imp (.not (.lt (.tmp 8) (.lit 10))) (.and (.le (.lit (-2147483648)) (.tmp 17)) (.le (.tmp 17) (.lit 2147483647)))) (.forallInt (.imp (.not (.lt (.tmp 8) (.lit 10))) (.eq (.tmp 18) (.tmp 17))) (.and (.imp (.not (.lt (.tmp 8) (.lit 10))) (.appS 7 [(.tmp 6)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 15)), (.int (.tmp 18))])) (.forallInt .tt (.forallStore (.imp (.not (.lt (.tmp 8) (.lit 10))) (.appS 8 [(.tmp 6), (.tmp 20)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 15)), (.int (.tmp 18)), (.int (.tmp 19))])) (.forallInt (.and (.imp (.lt (.tmp 8) (.lit 10)) (.eq (.tmp 21) (.tmp 13))) (.imp (.not (.lt (.tmp 8) (.lit 10))) (.eq (.tmp 21) (.tmp 19)))) (.forallStore (.and (.imp (.lt (.tmp 8) (.lit 10)) (.seq (.tmp 22) (.tmp 14))) (.imp (.not (.lt (.tmp 8) (.lit 10))) (.seq (.tmp 22) (.tmp 20)))) (.appS 10 [(.tmp 6), (.tmp 22)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 21))]))))))))))))))))))))))))) (.and (.imp (.lt (.tmp 4) (.var ⟨25, "n"⟩)) (.appS 9 [(.tmp 2)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 3)), (.int (.tmp 5))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 4) (.var ⟨25, "n"⟩)) (.appS 10 [(.tmp 2), (.tmp 7)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 3)), (.int (.tmp 5)), (.int (.tmp 6))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.var ⟨25, "n"⟩))) (.eq (.tmp 8) (.tmp 3))) (.forallInt (.imp (.not (.lt (.tmp 4) (.var ⟨25, "n"⟩))) (.eq (.tmp 9) (.tmp 4))) (.forallInt (.and (.imp (.lt (.tmp 4) (.var ⟨25, "n"⟩)) (.eq (.tmp 10) (.tmp 6))) (.imp (.not (.lt (.tmp 4) (.var ⟨25, "n"⟩))) (.eq (.tmp 10) (.tmp 8)))) (.forallStore (.and (.imp (.lt (.tmp 4) (.var ⟨25, "n"⟩)) (.seq (.tmp 11) (.tmp 7))) (.imp (.not (.lt (.tmp 4) (.var ⟨25, "n"⟩))) (.seq (.tmp 11) (.tmp 2)))) (.appS 8 [(.tmp 2), (.tmp 11)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4)), (.int (.tmp 10))])))))))))))))) (.and (.appS 7 [.init] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))]) (.forallInt .tt (.forallStore (.appS 8 [.init, (.tmp 3)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop31_link⟩, ⟨by decide, _, rfl, rfl, loop40_link⟩, trivial⟩)
    (fun _ _ ⟨«%result₄₈», hres, h⟩ => .intro n₂₅ (.intro «%result₄₈» (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((∀ t2 : Store, True → (∀ t3 : Int, True → (∀ t4 : Int, True → ((loop31_sspec.pre (t2) [(Value.int n₂₅), (Value.int t3), (Value.int t4)]) → (∀ t5 : Int, ((t4 < n₂₅) → (t5 = (0 : Int))) → (((t4 < n₂₅) → (∀ t6 : Store, True → (∀ t7 : Int, True → (∀ t8 : Int, True → ((loop40_sspec.pre (t6) [(Value.int n₂₅), (Value.int t4), (Value.int t7), (Value.int t8)]) → (∀ t9 : Int, ((t8 < (10 : Int)) → (t9 = (t7 + (1 : Int)))) → (((t8 < (10 : Int)) → (((-2147483648 : Int) ≤ t9) ∧ (t9 ≤ (2147483647 : Int)))) ∧ (∀ t10 : Int, ((t8 < (10 : Int)) → (t10 = t9)) → (∀ t11 : Int, ((t8 < (10 : Int)) → (t11 = (t8 + (1 : Int)))) → (((t8 < (10 : Int)) → (((-2147483648 : Int) ≤ t11) ∧ (t11 ≤ (2147483647 : Int)))) ∧ (∀ t12 : Int, ((t8 < (10 : Int)) → (t12 = t11)) → (((t8 < (10 : Int)) → (loop40_sspec.pre (t6) [(Value.int n₂₅), (Value.int t4), (Value.int t10), (Value.int t12)])) ∧ (∀ t13 : Int, True → (∀ t14 : Store, ((t8 < (10 : Int)) → (loop40_sspec.post (t6) (t14) [(Value.int n₂₅), (Value.int t4), (Value.int t10), (Value.int t12), (Value.int t13)])) → (∀ t15 : Int, ((¬ (t8 < (10 : Int))) → (t15 = t7)) → (∀ t16 : Int, ((¬ (t8 < (10 : Int))) → (t16 = t8)) → (∀ t17 : Int, ((¬ (t8 < (10 : Int))) → (t17 = (t4 + (1 : Int)))) → (((¬ (t8 < (10 : Int))) → (((-2147483648 : Int) ≤ t17) ∧ (t17 ≤ (2147483647 : Int)))) ∧ (∀ t18 : Int, ((¬ (t8 < (10 : Int))) → (t18 = t17)) → (((¬ (t8 < (10 : Int))) → (loop31_sspec.pre (t6) [(Value.int n₂₅), (Value.int t15), (Value.int t18)])) ∧ (∀ t19 : Int, True → (∀ t20 : Store, ((¬ (t8 < (10 : Int))) → (loop31_sspec.post (t6) (t20) [(Value.int n₂₅), (Value.int t15), (Value.int t18), (Value.int t19)])) → (∀ t21 : Int, (((t8 < (10 : Int)) → (t21 = t13)) ∧ ((¬ (t8 < (10 : Int))) → (t21 = t19))) → (∀ t22 : Store, (((t8 < (10 : Int)) → (t22 = t14)) ∧ ((¬ (t8 < (10 : Int))) → (t22 = t20))) → (loop40_sspec.post (t6) (t22) [(Value.int n₂₅), (Value.int t4), (Value.int t7), (Value.int t8), (Value.int t21)]))))))))))))))))))))))))) ∧ (((t4 < n₂₅) → (loop40_sspec.pre (t2) [(Value.int n₂₅), (Value.int t4), (Value.int t3), (Value.int t5)])) ∧ (∀ t6 : Int, True → (∀ t7 : Store, ((t4 < n₂₅) → (loop40_sspec.post (t2) (t7) [(Value.int n₂₅), (Value.int t4), (Value.int t3), (Value.int t5), (Value.int t6)])) → (∀ t8 : Int, ((¬ (t4 < n₂₅)) → (t8 = t3)) → (∀ t9 : Int, ((¬ (t4 < n₂₅)) → (t9 = t4)) → (∀ t10 : Int, (((t4 < n₂₅) → (t10 = t6)) ∧ ((¬ (t4 < n₂₅)) → (t10 = t8))) → (∀ t11 : Store, (((t4 < n₂₅) → (t11 = t7)) ∧ ((¬ (t4 < n₂₅)) → (t11 = t2))) → (loop31_sspec.post (t2) (t11) [(Value.int n₂₅), (Value.int t3), (Value.int t4), (Value.int t10)])))))))))))))) ∧ ((loop31_sspec.pre (μ) [(Value.int n₂₅), (Value.int t0), (Value.int t1)]) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (loop31_sspec.post (μ) (t3) [(Value.int n₂₅), (Value.int t0), (Value.int t1), (Value.int t2)]) → (∃ («%result₄₈» : Int), (Value.int t2) = .int «%result₄₈» ∧ (isSInt32 «%result₄₈») ∧ («%result₄₈» = (10 * n₂₅))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop31_sspec, loop40_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₄₇_correct : tens₄₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₄₇_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) tens₄₇_body) (by simp)

/-- The contract on the store of a loop of a top-level expression, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop57_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨57, "%loop"⟩ []

/-- `loop57_sspec` says what the contract of the loop says. -/
theorem loop57_link :
    (Vc.LocalSpec.store loop57_sspec).LocalLink loopContracts ⟨57, "%loop"⟩ [] [.int, .int] .int := by
  refine Vc.StoreSpec.ofContract_link rfl (fun _ _ _ => rfl) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0, arg1] =>
      obtain ⟨_, _, harg0, harg1, _⟩ := h
      exact ⟨⟨_, harg0⟩, ⟨_, harg1⟩, trivial⟩
    | [] | [_] | _ :: _ :: _ :: _ => exact h.elim
  · intro _ vs μ v μ' h
    simp only [Vc.ResKind.Fits] at h ⊢
    grind


/-- The proof obligation of the top-level expression `(let s = 0 in (let k = 0 in (let rec %loop s = (fun k -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop s) k))) else (let %call = () in (let s = s in (let k = k in (let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop s) k))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [tens₄₇_fn, twice₂₃_fn, count₈_fn] (.letin ⟨49, "s"⟩ (.int 0) (.letin ⟨50, "k"⟩ (.int 0) (.letrec ⟨57, "%loop"⟩ ⟨58, "s"⟩ (.lam ⟨59, "k"⟩ (.ite (.binop .lt (.var ⟨59, "k"⟩) (.int 5)) (.letin ⟨61, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨58, "s"⟩) (.int 3)) (.letin ⟨60, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨63, "k"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨59, "k"⟩) (.int 1)) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨57, "%loop"⟩) (.var ⟨61, "s"⟩)) (.var ⟨63, "k"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨51, "s"⟩ (.var ⟨58, "s"⟩) (.letin ⟨52, "k"⟩ (.var ⟨59, "k"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨23, "twice"⟩) (.int 4))) (.letin ⟨53, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨47, "tens"⟩) (.int 2))) (.letin ⟨54, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨51, "s"⟩)) (.letin ⟨55, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (.app (.app (.var ⟨57, "%loop"⟩) (.var ⟨49, "s"⟩)) (.var ⟨50, "k"⟩))))) (fun _ _ => True) [(⟨47, "tens"⟩, tens₄₇_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨47, "tens"⟩, some 1), (⟨23, "twice"⟩, some 1), (⟨8, "count"⟩, some 1)] [.int, .int, .int] [.store loop57_sspec] [(⟨57, "%loop"⟩, ⟨3, [], [.int, .int], true, .int⟩)]
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.and (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 7 [(.tmp 2)] [(.int (.tmp 3)), (.int (.tmp 4))]) (.forallInt (.imp (.lt (.tmp 4) (.lit 5)) (.eq (.tmp 5) (.add (.tmp 3) (.lit 3)))) (.and (.imp (.lt (.tmp 4) (.lit 5)) (.and (.le (.lit (-2147483648)) (.tmp 5)) (.le (.tmp 5) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 4) (.lit 5)) (.eq (.tmp 6) (.tmp 5))) (.forallInt (.imp (.lt (.tmp 4) (.lit 5)) (.eq (.tmp 7) (.add (.tmp 4) (.lit 1)))) (.and (.imp (.lt (.tmp 4) (.lit 5)) (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 4) (.lit 5)) (.eq (.tmp 8) (.tmp 7))) (.and (.imp (.lt (.tmp 4) (.lit 5)) (.appS 7 [(.tmp 2)] [(.int (.tmp 6)), (.int (.tmp 8))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 4) (.lit 5)) (.appS 8 [(.tmp 2), (.tmp 10)] [(.int (.tmp 6)), (.int (.tmp 8)), (.int (.tmp 9))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.eq (.tmp 11) (.tmp 3))) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.eq (.tmp 12) (.tmp 4))) (.and (.imp (.not (.lt (.tmp 4) (.lit 5))) (.appS 5 [(.tmp 2)] [(.int (.lit 3))])) (.forallInt .tt (.forallStore (.imp (.not (.lt (.tmp 4) (.lit 5))) (.appS 6 [(.tmp 2), (.tmp 14)] [(.int (.lit 3)), (.int (.tmp 13))])) (.and (.imp (.not (.lt (.tmp 4) (.lit 5))) (.appS 3 [(.tmp 14)] [(.int (.lit 4))])) (.forallInt .tt (.forallStore (.imp (.not (.lt (.tmp 4) (.lit 5))) (.appS 4 [(.tmp 14), (.tmp 16)] [(.int (.lit 4)), (.int (.tmp 15))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.eq (.tmp 17) (.add (.tmp 13) (.tmp 15)))) (.and (.imp (.not (.lt (.tmp 4) (.lit 5))) (.and (.le (.lit (-2147483648)) (.tmp 17)) (.le (.tmp 17) (.lit 2147483647)))) (.and (.imp (.not (.lt (.tmp 4) (.lit 5))) (.appS 1 [(.tmp 16)] [(.int (.lit 2))])) (.forallInt .tt (.forallStore (.imp (.not (.lt (.tmp 4) (.lit 5))) (.appS 2 [(.tmp 16), (.tmp 19)] [(.int (.lit 2)), (.int (.tmp 18))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.eq (.tmp 20) (.add (.tmp 17) (.tmp 18)))) (.and (.imp (.not (.lt (.tmp 4) (.lit 5))) (.and (.le (.lit (-2147483648)) (.tmp 20)) (.le (.tmp 20) (.lit 2147483647)))) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.eq (.tmp 21) (.add (.tmp 20) (.tmp 11)))) (.and (.imp (.not (.lt (.tmp 4) (.lit 5))) (.and (.le (.lit (-2147483648)) (.tmp 21)) (.le (.tmp 21) (.lit 2147483647)))) (.forallInt (.and (.imp (.lt (.tmp 4) (.lit 5)) (.eq (.tmp 22) (.tmp 9))) (.imp (.not (.lt (.tmp 4) (.lit 5))) (.eq (.tmp 22) (.tmp 21)))) (.forallStore (.and (.imp (.lt (.tmp 4) (.lit 5)) (.seq (.tmp 23) (.tmp 10))) (.imp (.not (.lt (.tmp 4) (.lit 5))) (.seq (.tmp 23) (.tmp 19)))) (.appS 8 [(.tmp 2), (.tmp 23)] [(.int (.tmp 3)), (.int (.tmp 4)), (.int (.tmp 22))]))))))))))))))))))))))))))))))))) (.and (.appS 7 [.init] [(.int (.tmp 0)), (.int (.tmp 1))]) (.forallInt .tt (.forallStore (.appS 8 [.init, (.tmp 3)] [(.int (.tmp 0)), (.int (.tmp 1)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨tens₄₇_gives, twice₂₃_gives, count₈_gives, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop57_link⟩, trivial⟩) (fun _ _ _ => trivial)
  kernel_show (∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((∀ t2 : Store, True → (∀ t3 : Int, True → (∀ t4 : Int, True → ((loop57_sspec.pre (t2) [(Value.int t3), (Value.int t4)]) → (∀ t5 : Int, ((t4 < (5 : Int)) → (t5 = (t3 + (3 : Int)))) → (((t4 < (5 : Int)) → (((-2147483648 : Int) ≤ t5) ∧ (t5 ≤ (2147483647 : Int)))) ∧ (∀ t6 : Int, ((t4 < (5 : Int)) → (t6 = t5)) → (∀ t7 : Int, ((t4 < (5 : Int)) → (t7 = (t4 + (1 : Int)))) → (((t4 < (5 : Int)) → (((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int)))) ∧ (∀ t8 : Int, ((t4 < (5 : Int)) → (t8 = t7)) → (((t4 < (5 : Int)) → (loop57_sspec.pre (t2) [(Value.int t6), (Value.int t8)])) ∧ (∀ t9 : Int, True → (∀ t10 : Store, ((t4 < (5 : Int)) → (loop57_sspec.post (t2) (t10) [(Value.int t6), (Value.int t8), (Value.int t9)])) → (∀ t11 : Int, ((¬ (t4 < (5 : Int))) → (t11 = t3)) → (∀ t12 : Int, ((¬ (t4 < (5 : Int))) → (t12 = t4)) → (((¬ (t4 < (5 : Int))) → (count₈_spec.pre [(Value.int (3 : Int))] (t2))) ∧ (∀ t13 : Int, True → (∀ t14 : Store, ((¬ (t4 < (5 : Int))) → (count₈_spec.post [(Value.int (3 : Int))] (t2) (Value.int t13) (t14))) → (((¬ (t4 < (5 : Int))) → (twice₂₃_spec.pre [(Value.int (4 : Int))] (t14))) ∧ (∀ t15 : Int, True → (∀ t16 : Store, ((¬ (t4 < (5 : Int))) → (twice₂₃_spec.post [(Value.int (4 : Int))] (t14) (Value.int t15) (t16))) → (∀ t17 : Int, ((¬ (t4 < (5 : Int))) → (t17 = (t13 + t15))) → (((¬ (t4 < (5 : Int))) → (((-2147483648 : Int) ≤ t17) ∧ (t17 ≤ (2147483647 : Int)))) ∧ (((¬ (t4 < (5 : Int))) → (tens₄₇_spec.pre [(Value.int (2 : Int))] (t16))) ∧ (∀ t18 : Int, True → (∀ t19 : Store, ((¬ (t4 < (5 : Int))) → (tens₄₇_spec.post [(Value.int (2 : Int))] (t16) (Value.int t18) (t19))) → (∀ t20 : Int, ((¬ (t4 < (5 : Int))) → (t20 = (t17 + t18))) → (((¬ (t4 < (5 : Int))) → (((-2147483648 : Int) ≤ t20) ∧ (t20 ≤ (2147483647 : Int)))) ∧ (∀ t21 : Int, ((¬ (t4 < (5 : Int))) → (t21 = (t20 + t11))) → (((¬ (t4 < (5 : Int))) → (((-2147483648 : Int) ≤ t21) ∧ (t21 ≤ (2147483647 : Int)))) ∧ (∀ t22 : Int, (((t4 < (5 : Int)) → (t22 = t9)) ∧ ((¬ (t4 < (5 : Int))) → (t22 = t21))) → (∀ t23 : Store, (((t4 < (5 : Int)) → (t23 = t10)) ∧ ((¬ (t4 < (5 : Int))) → (t23 = t19))) → (loop57_sspec.post (t2) (t23) [(Value.int t3), (Value.int t4), (Value.int t22)]))))))))))))))))))))))))))))))))) ∧ ((loop57_sspec.pre (μ) [(Value.int t0), (Value.int t1)]) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (loop57_sspec.post (μ) (t3) [(Value.int t0), (Value.int t1), (Value.int t2)]) → True))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop57_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, tens₄₇_spec, twice₂₃_spec, count₈_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let s = 0 in (let k = 0 in (let rec %loop s = (fun k -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop s) k))) else (let %call = () in (let s = s in (let k = k in (let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop s) k))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨49, "s"⟩ (.int 0) (.letin ⟨50, "k"⟩ (.int 0) (.letrec ⟨57, "%loop"⟩ ⟨58, "s"⟩ (.lam ⟨59, "k"⟩ (.ite (.binop .lt (.var ⟨59, "k"⟩) (.int 5)) (.letin ⟨61, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨58, "s"⟩) (.int 3)) (.letin ⟨60, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨63, "k"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨59, "k"⟩) (.int 1)) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨57, "%loop"⟩) (.var ⟨61, "s"⟩)) (.var ⟨63, "k"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨51, "s"⟩ (.var ⟨58, "s"⟩) (.letin ⟨52, "k"⟩ (.var ⟨59, "k"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨23, "twice"⟩) (.int 4))) (.letin ⟨53, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨47, "tens"⟩) (.int 2))) (.letin ⟨54, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨51, "s"⟩)) (.letin ⟨55, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (.app (.app (.var ⟨57, "%loop"⟩) (.var ⟨49, "s"⟩)) (.var ⟨50, "k"⟩))))) (fun _ _ => True) [(⟨47, "tens"⟩, tens₄₇_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [tens₄₇_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) tens₄₇_body) (top1_wp μ)
