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
        | [arg0, arg1], _ => ∃ (i₁₇ : Int) (s₁₈ : Int) (n₁₀ : Int), arg0 = .int i₁₇ ∧ arg1 = .int s₁₈ ∧ ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 i₁₇) ∧ (isSInt32 s₁₈) ∧ ((0 ≤ i₁₇) ∧ (i₁₇ ≤ n₁₀)) ∧ (s₁₈ = (2 * i₁₇))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₀ : Int) («%result₂₂» : Int), ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ res = .int «%result₂₂» ∧ (isSInt32 «%result₂₂») ∧ («%result₂₂» = (2 * n₁₀)) }
  | 26 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (n₂₇ : Int) (n₂₃ : Int), arg0 = .int n₂₇ ∧ ρ.lookup ⟨23, "n"⟩ = some (.int n₂₃) ∧ (isSInt32 n₂₃) ∧ ((0 ≤ n₂₃) ∧ (n₂₃ ≤ 1000)) ∧ (isSInt32 n₂₇) ∧ ((0 ≤ n₂₇) ∧ (n₂₇ ≤ 1000))
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₃₁» : Int), res = .int «%result₃₁» ∧ (isSInt32 «%result₃₁») ∧ («%result₃₁» = 0) }
  | 38 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₃₉ : Int) (s₄₀ : Int) (n₃₂ : Int), arg0 = .int i₃₉ ∧ arg1 = .int s₄₀ ∧ ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 i₃₉) ∧ (isSInt32 s₄₀) ∧ (((0 ≤ i₃₉) ∧ (i₃₉ ≤ n₃₂)) ∧ (s₄₀ = (10 * i₃₉)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₂ : Int) («%result₄₉» : Int), ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ res = .int «%result₄₉» ∧ (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂)) }
  | 43 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (j₄₄ : Int) (s₄₅ : Int) (n₃₂ : Int) (i₃₉ : Int), arg0 = .int j₄₄ ∧ arg1 = .int s₄₅ ∧ ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ ρ.lookup ⟨39, "i"⟩ = some (.int i₃₉) ∧ (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 j₄₄) ∧ (isSInt32 s₄₅) ∧ (((((0 ≤ j₄₄) ∧ (j₄₄ ≤ 10)) ∧ (0 ≤ i₃₉)) ∧ (i₃₉ < n₃₂)) ∧ (s₄₅ = ((10 * i₃₉) + j₄₄)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₂ : Int) («%result₄₉» : Int), ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ res = .int «%result₄₉» ∧ (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂)) }
  | 54 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₅₅ : Int) (n₅₀ : Int), arg0 = .int i₅₅ ∧ ρ.lookup ⟨50, "n"⟩ = some (.int n₅₀) ∧ (isSInt32 n₅₀) ∧ (isSInt32 i₅₅) ∧ ((0 ≤ i₅₅) ∧ (i₅₅ ≤ 100))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result : Int), res = .int result ∧ (isSInt32 result) }
  | 69 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (k₇₀ : Int) (s₇₁ : Int), arg0 = .int k₇₀ ∧ arg1 = .int s₇₁ ∧ (isSInt32 k₇₀) ∧ (isSInt32 s₇₁) ∧ (((0 ≤ k₇₀) ∧ (k₇₀ ≤ 5)) ∧ (s₇₁ = (3 * k₇₀)))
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
def twice₂₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₀ : Int), arg0 = .int n₁₀ ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₀ : Int) («%result₂₂» : Int), arg0 = .int n₁₀ ∧ res = .int «%result₂₂» ∧ (isSInt32 «%result₂₂») ∧ («%result₂₂» = (2 * n₁₀))
      | _, _, _, _ => False }

/-- `let twice n = ...`, with its contract. -/
def twice₂₁_fn : RecFun where
  name := ⟨21, "twice"⟩
  recursive := false
  x := ⟨10, "n"⟩
  body := (.letin ⟨11, "s"⟩ (.int 0) (.letin ⟨14, "%start"⟩ (.int 0) (.letin ⟨15, "%end"⟩ (.var ⟨10, "n"⟩) (.letrec ⟨16, "%loop"⟩ ⟨17, "i"⟩ (.lam ⟨18, "s"⟩ (.ite (.binop .lt (.var ⟨17, "i"⟩) (.var ⟨15, "%end"⟩)) (.letin ⟨20, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨18, "s"⟩) (.int 2)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨16, "%loop"⟩) (.binop .add (.var ⟨17, "i"⟩) (.int 1))) (.var ⟨20, "s"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨12, "s"⟩ (.var ⟨18, "s"⟩) (.var ⟨12, "s"⟩))))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨14, "%start"⟩)) (.var ⟨11, "s"⟩))))))
  ρ := [(⟨8, "count"⟩, count₈_fn.clos)]
  spec := twice₂₁_spec

/-- The result of `twice` is an integer. -/
theorem twice₂₁_gives : twice₂₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [twice₂₁_spec] at h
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
theorem twice₂₁_body : twice₂₁_fn.BodyOk loopContracts [twice₂₁_fn, count₈_fn] := by
  intro va μ ⟨n₁₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨10, "n"⟩] [] [] []
    (fun («%result₂₂_v» : Value) (μ' : Store) => ∃ («%result₂₂» : Int), «%result₂₂_v» = .int «%result₂₂» ∧ (isSInt32 «%result₂₂») ∧ («%result₂₂» = (2 * n₁₀)))
    [(⟨21, "twice"⟩, none), (⟨8, "count"⟩, none)] [.value, .value] [.store loop16_sspec] [(⟨16, "%loop"⟩, ⟨2, [⟨10, "n"⟩], [.int, .int], true, .int⟩)] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.forallInt (.eq (.tmp 2) (.var ⟨10, "n"⟩)) (.and (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 5 [(.tmp 3)] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 5))]) (.forallInt (.imp (.lt (.tmp 4) (.tmp 2)) (.eq (.tmp 6) (.add (.tmp 5) (.lit 2)))) (.and (.imp (.lt (.tmp 4) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 6)) (.le (.tmp 6) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 4) (.tmp 2)) (.eq (.tmp 7) (.tmp 6))) (.and (.imp (.lt (.tmp 4) (.tmp 2)) (.appS 5 [(.tmp 3)] [(.int (.var ⟨10, "n"⟩)), (.int (.add (.tmp 4) (.lit 1))), (.int (.tmp 7))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 4) (.tmp 2)) (.appS 6 [(.tmp 3), (.tmp 9)] [(.int (.var ⟨10, "n"⟩)), (.int (.add (.tmp 4) (.lit 1))), (.int (.tmp 7)), (.int (.tmp 8))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.tmp 2))) (.eq (.tmp 10) (.tmp 5))) (.forallInt (.and (.imp (.lt (.tmp 4) (.tmp 2)) (.eq (.tmp 11) (.tmp 8))) (.imp (.not (.lt (.tmp 4) (.tmp 2))) (.eq (.tmp 11) (.tmp 10)))) (.forallStore (.and (.imp (.lt (.tmp 4) (.tmp 2)) (.seq (.tmp 12) (.tmp 9))) (.imp (.not (.lt (.tmp 4) (.tmp 2))) (.seq (.tmp 12) (.tmp 3)))) (.appS 6 [(.tmp 3), (.tmp 12)] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 5)), (.int (.tmp 11))])))))))))))))) (.and (.appS 5 [.init] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 6 [.init, (.tmp 4)] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0)), (.int (.tmp 3))]) (.appS 0 [(.tmp 4)] [(.int (.tmp 3))]))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop16_link⟩, trivial⟩)
    (fun _ _ ⟨«%result₂₂», hres, h⟩ => .intro n₁₀ (.intro «%result₂₂» (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → (∀ t2 : Int, (t2 = n₁₀) → ((∀ t3 : Store, True → (∀ t4 : Int, True → (∀ t5 : Int, True → ((loop16_sspec.pre (t3) [(Value.int n₁₀), (Value.int t4), (Value.int t5)]) → (∀ t6 : Int, ((t4 < t2) → (t6 = (t5 + (2 : Int)))) → (((t4 < t2) → (((-2147483648 : Int) ≤ t6) ∧ (t6 ≤ (2147483647 : Int)))) ∧ (∀ t7 : Int, ((t4 < t2) → (t7 = t6)) → (((t4 < t2) → (loop16_sspec.pre (t3) [(Value.int n₁₀), (Value.int (t4 + (1 : Int))), (Value.int t7)])) ∧ (∀ t8 : Int, True → (∀ t9 : Store, ((t4 < t2) → (loop16_sspec.post (t3) (t9) [(Value.int n₁₀), (Value.int (t4 + (1 : Int))), (Value.int t7), (Value.int t8)])) → (∀ t10 : Int, ((¬ (t4 < t2)) → (t10 = t5)) → (∀ t11 : Int, (((t4 < t2) → (t11 = t8)) ∧ ((¬ (t4 < t2)) → (t11 = t10))) → (∀ t12 : Store, (((t4 < t2) → (t12 = t9)) ∧ ((¬ (t4 < t2)) → (t12 = t3))) → (loop16_sspec.post (t3) (t12) [(Value.int n₁₀), (Value.int t4), (Value.int t5), (Value.int t11)])))))))))))))) ∧ ((loop16_sspec.pre (μ) [(Value.int n₁₀), (Value.int t1), (Value.int t0)]) ∧ (∀ t3 : Int, True → (∀ t4 : Store, (loop16_sspec.post (μ) (t4) [(Value.int n₁₀), (Value.int t1), (Value.int t0), (Value.int t3)]) → (∃ («%result₂₂» : Int), (Value.int t3) = .int «%result₂₂» ∧ (isSInt32 «%result₂₂») ∧ («%result₂₂» = (2 * n₁₀)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop16_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₁_correct : twice₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₁_fn, count₈_fn]) (.cons (.cons .nil count₈_body) twice₂₁_body) (by simp)

/-- The contract of `down`. -/
def down₃₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₂₃ : Int), arg0 = .int n₂₃ ∧ (isSInt32 n₂₃) ∧ ((0 ≤ n₂₃) ∧ (n₂₃ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂₃ : Int) («%result₃₁» : Int), arg0 = .int n₂₃ ∧ res = .int «%result₃₁» ∧ (isSInt32 «%result₃₁») ∧ («%result₃₁» = 0)
      | _, _, _, _ => False }

/-- `let down n = ...`, with its contract. -/
def down₃₀_fn : RecFun where
  name := ⟨30, "down"⟩
  recursive := false
  x := ⟨23, "n"⟩
  body := (.letrec ⟨26, "%loop"⟩ ⟨27, "n"⟩ (.ite (.binop .gt (.var ⟨27, "n"⟩) (.int 0)) (.letin ⟨29, "n"⟩ (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨27, "n"⟩) (.int 1)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨26, "%loop"⟩) (.var ⟨29, "n"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨24, "n"⟩ (.var ⟨27, "n"⟩) (.var ⟨24, "n"⟩)))) (.app (.var ⟨26, "%loop"⟩) (.var ⟨23, "n"⟩)))
  ρ := [(⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := down₃₀_spec

/-- The result of `down` is an integer. -/
theorem down₃₀_gives : down₃₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [down₃₀_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `down`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop26_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨26, "%loop"⟩ [⟨23, "n"⟩]

/-- `loop26_sspec` says what the contract of the loop says. -/
theorem loop26_link :
    (Vc.LocalSpec.store loop26_sspec).LocalLink loopContracts ⟨26, "%loop"⟩ [⟨23, "n"⟩] [.int] .int := by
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

/-- The proof obligation of `down`. If the proof fails, write one by hand. -/
theorem down₃₀_body : down₃₀_fn.BodyOk loopContracts [down₃₀_fn, twice₂₁_fn, count₈_fn] := by
  intro va μ ⟨n₂₃, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨23, "n"⟩] [] [] []
    (fun («%result₃₁_v» : Value) (μ' : Store) => ∃ («%result₃₁» : Int), «%result₃₁_v» = .int «%result₃₁» ∧ (isSInt32 «%result₃₁») ∧ («%result₃₁» = 0))
    [(⟨30, "down"⟩, none), (⟨21, "twice"⟩, none), (⟨8, "count"⟩, none)] [.value, .value, .value] [.store loop26_sspec] [(⟨26, "%loop"⟩, ⟨3, [⟨23, "n"⟩], [.int], true, .int⟩)] true
    (.and (.forallStore .tt (.forallInt .tt (.imp (.appS 7 [(.tmp 0)] [(.int (.var ⟨23, "n"⟩)), (.int (.tmp 1))]) (.forallInt (.imp (.lt (.lit 0) (.tmp 1)) (.eq (.tmp 2) (.sub (.tmp 1) (.lit 1)))) (.and (.imp (.lt (.lit 0) (.tmp 1)) (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647)))) (.forallInt (.imp (.lt (.lit 0) (.tmp 1)) (.eq (.tmp 3) (.tmp 2))) (.and (.imp (.lt (.lit 0) (.tmp 1)) (.appS 7 [(.tmp 0)] [(.int (.var ⟨23, "n"⟩)), (.int (.tmp 3))])) (.forallInt .tt (.forallStore (.imp (.lt (.lit 0) (.tmp 1)) (.appS 8 [(.tmp 0), (.tmp 5)] [(.int (.var ⟨23, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))])) (.forallInt (.imp (.not (.lt (.lit 0) (.tmp 1))) (.eq (.tmp 6) (.tmp 1))) (.forallInt (.and (.imp (.lt (.lit 0) (.tmp 1)) (.eq (.tmp 7) (.tmp 4))) (.imp (.not (.lt (.lit 0) (.tmp 1))) (.eq (.tmp 7) (.tmp 6)))) (.forallStore (.and (.imp (.lt (.lit 0) (.tmp 1)) (.seq (.tmp 8) (.tmp 5))) (.imp (.not (.lt (.lit 0) (.tmp 1))) (.seq (.tmp 8) (.tmp 0)))) (.appS 8 [(.tmp 0), (.tmp 8)] [(.int (.var ⟨23, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 7))]))))))))))))) (.and (.appS 7 [.init] [(.int (.var ⟨23, "n"⟩)), (.int (.var ⟨23, "n"⟩))]) (.forallInt .tt (.forallStore (.appS 8 [.init, (.tmp 1)] [(.int (.var ⟨23, "n"⟩)), (.int (.var ⟨23, "n"⟩)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] [(.int (.tmp 0))])))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop26_link⟩, trivial⟩)
    (fun _ _ ⟨«%result₃₁», hres, h⟩ => .intro n₂₃ (.intro «%result₃₁» (⟨rfl, hres, h⟩)))
  kernel_show (((∀ t0 : Store, True → (∀ t1 : Int, True → ((loop26_sspec.pre (t0) [(Value.int n₂₃), (Value.int t1)]) → (∀ t2 : Int, (((0 : Int) < t1) → (t2 = (t1 - (1 : Int)))) → ((((0 : Int) < t1) → (((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int)))) ∧ (∀ t3 : Int, (((0 : Int) < t1) → (t3 = t2)) → ((((0 : Int) < t1) → (loop26_sspec.pre (t0) [(Value.int n₂₃), (Value.int t3)])) ∧ (∀ t4 : Int, True → (∀ t5 : Store, (((0 : Int) < t1) → (loop26_sspec.post (t0) (t5) [(Value.int n₂₃), (Value.int t3), (Value.int t4)])) → (∀ t6 : Int, ((¬ ((0 : Int) < t1)) → (t6 = t1)) → (∀ t7 : Int, ((((0 : Int) < t1) → (t7 = t4)) ∧ ((¬ ((0 : Int) < t1)) → (t7 = t6))) → (∀ t8 : Store, ((((0 : Int) < t1) → (t8 = t5)) ∧ ((¬ ((0 : Int) < t1)) → (t8 = t0))) → (loop26_sspec.post (t0) (t8) [(Value.int n₂₃), (Value.int t1), (Value.int t7)]))))))))))))) ∧ ((loop26_sspec.pre (μ) [(Value.int n₂₃), (Value.int n₂₃)]) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (loop26_sspec.post (μ) (t1) [(Value.int n₂₃), (Value.int n₂₃), (Value.int t0)]) → (∃ («%result₃₁» : Int), (Value.int t0) = .int «%result₃₁» ∧ (isSInt32 «%result₃₁») ∧ («%result₃₁» = 0)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop26_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `down` meets its contract: every call of `down` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem down₃₀_correct : down₃₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [down₃₀_fn, twice₂₁_fn, count₈_fn]) (.cons (.cons (.cons .nil count₈_body) twice₂₁_body) down₃₀_body) (by simp)

/-- The contract of `tens`. -/
def tens₄₈_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₂ : Int), arg0 = .int n₃₂ ∧ (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₂ : Int) («%result₄₉» : Int), arg0 = .int n₃₂ ∧ res = .int «%result₄₉» ∧ (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂))
      | _, _, _, _ => False }

/-- `let tens n = ...`, with its contract. -/
def tens₄₈_fn : RecFun where
  name := ⟨48, "tens"⟩
  recursive := false
  x := ⟨32, "n"⟩
  body := (.letin ⟨33, "s"⟩ (.int 0) (.letin ⟨36, "%start"⟩ (.int 0) (.letin ⟨37, "%end"⟩ (.var ⟨32, "n"⟩) (.letrec ⟨38, "%loop"⟩ ⟨39, "i"⟩ (.lam ⟨40, "s"⟩ (.ite (.binop .lt (.var ⟨39, "i"⟩) (.var ⟨37, "%end"⟩)) (.letin ⟨41, "%start"⟩ (.int 0) (.letin ⟨42, "%end"⟩ (.int 10) (.letrec ⟨43, "%loop"⟩ ⟨44, "j"⟩ (.lam ⟨45, "s"⟩ (.ite (.binop .lt (.var ⟨44, "j"⟩) (.var ⟨42, "%end"⟩)) (.letin ⟨47, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨45, "s"⟩) (.int 1)) (.letin ⟨46, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨43, "%loop"⟩) (.binop .add (.var ⟨44, "j"⟩) (.int 1))) (.var ⟨47, "s"⟩))) (.app (.app (.var ⟨38, "%loop"⟩) (.binop .add (.var ⟨39, "i"⟩) (.int 1))) (.var ⟨45, "s"⟩)))) (.app (.app (.var ⟨43, "%loop"⟩) (.var ⟨41, "%start"⟩)) (.var ⟨40, "s"⟩))))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨34, "s"⟩ (.var ⟨40, "s"⟩) (.var ⟨34, "s"⟩))))) (.app (.app (.var ⟨38, "%loop"⟩) (.var ⟨36, "%start"⟩)) (.var ⟨33, "s"⟩))))))
  ρ := [(⟨30, "down"⟩, down₃₀_fn.clos), (⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := tens₄₈_spec

/-- The result of `tens` is an integer. -/
theorem tens₄₈_gives : tens₄₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [tens₄₈_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `tens`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop38_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨38, "%loop"⟩ [⟨32, "n"⟩]

/-- `loop38_sspec` says what the contract of the loop says. -/
theorem loop38_link :
    (Vc.LocalSpec.store loop38_sspec).LocalLink loopContracts ⟨38, "%loop"⟩ [⟨32, "n"⟩] [.int, .int] .int := by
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
def loop43_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨43, "%loop"⟩ [⟨32, "n"⟩, ⟨39, "i"⟩]

/-- `loop43_sspec` says what the contract of the loop says. -/
theorem loop43_link :
    (Vc.LocalSpec.store loop43_sspec).LocalLink loopContracts ⟨43, "%loop"⟩ [⟨32, "n"⟩, ⟨39, "i"⟩] [.int, .int] .int := by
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
theorem tens₄₈_body : tens₄₈_fn.BodyOk loopContracts [tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn] := by
  intro va μ ⟨n₃₂, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨32, "n"⟩] [] [] []
    (fun («%result₄₉_v» : Value) (μ' : Store) => ∃ («%result₄₉» : Int), «%result₄₉_v» = .int «%result₄₉» ∧ (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂)))
    [(⟨48, "tens"⟩, none), (⟨30, "down"⟩, none), (⟨21, "twice"⟩, none), (⟨8, "count"⟩, none)] [.value, .value, .value, .value] [.store loop38_sspec, .store loop43_sspec] [(⟨38, "%loop"⟩, ⟨4, [⟨32, "n"⟩], [.int, .int], true, .int⟩), (⟨43, "%loop"⟩, ⟨5, [⟨32, "n"⟩, ⟨39, "i"⟩], [.int, .int], true, .int⟩)] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.forallInt (.eq (.tmp 2) (.var ⟨32, "n"⟩)) (.and (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 9 [(.tmp 3)] [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 5))]) (.forallInt (.imp (.lt (.tmp 4) (.tmp 2)) (.eq (.tmp 6) (.lit 0))) (.forallInt (.imp (.lt (.tmp 4) (.tmp 2)) (.eq (.tmp 7) (.lit 10))) (.and (.imp (.lt (.tmp 4) (.tmp 2)) (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 11 [(.tmp 8)] [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 9)), (.int (.tmp 10))]) (.forallInt (.imp (.lt (.tmp 9) (.tmp 7)) (.eq (.tmp 11) (.add (.tmp 10) (.lit 1)))) (.and (.imp (.lt (.tmp 9) (.tmp 7)) (.and (.le (.lit (-2147483648)) (.tmp 11)) (.le (.tmp 11) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 9) (.tmp 7)) (.eq (.tmp 12) (.tmp 11))) (.and (.imp (.lt (.tmp 9) (.tmp 7)) (.appS 11 [(.tmp 8)] [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 4)), (.int (.add (.tmp 9) (.lit 1))), (.int (.tmp 12))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 9) (.tmp 7)) (.appS 12 [(.tmp 8), (.tmp 14)] [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 4)), (.int (.add (.tmp 9) (.lit 1))), (.int (.tmp 12)), (.int (.tmp 13))])) (.and (.imp (.not (.lt (.tmp 9) (.tmp 7))) (.appS 9 [(.tmp 8)] [(.int (.var ⟨32, "n"⟩)), (.int (.add (.tmp 4) (.lit 1))), (.int (.tmp 10))])) (.forallInt .tt (.forallStore (.imp (.not (.lt (.tmp 9) (.tmp 7))) (.appS 10 [(.tmp 8), (.tmp 16)] [(.int (.var ⟨32, "n"⟩)), (.int (.add (.tmp 4) (.lit 1))), (.int (.tmp 10)), (.int (.tmp 15))])) (.forallInt (.and (.imp (.lt (.tmp 9) (.tmp 7)) (.eq (.tmp 17) (.tmp 13))) (.imp (.not (.lt (.tmp 9) (.tmp 7))) (.eq (.tmp 17) (.tmp 15)))) (.forallStore (.and (.imp (.lt (.tmp 9) (.tmp 7)) (.seq (.tmp 18) (.tmp 14))) (.imp (.not (.lt (.tmp 9) (.tmp 7))) (.seq (.tmp 18) (.tmp 16)))) (.appS 12 [(.tmp 8), (.tmp 18)] [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 9)), (.int (.tmp 10)), (.int (.tmp 17))]))))))))))))))))) (.and (.imp (.lt (.tmp 4) (.tmp 2)) (.appS 11 [(.tmp 3)] [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 6)), (.int (.tmp 5))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 4) (.tmp 2)) (.appS 12 [(.tmp 3), (.tmp 9)] [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 6)), (.int (.tmp 5)), (.int (.tmp 8))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.tmp 2))) (.eq (.tmp 10) (.tmp 5))) (.forallInt (.and (.imp (.lt (.tmp 4) (.tmp 2)) (.eq (.tmp 11) (.tmp 8))) (.imp (.not (.lt (.tmp 4) (.tmp 2))) (.eq (.tmp 11) (.tmp 10)))) (.forallStore (.and (.imp (.lt (.tmp 4) (.tmp 2)) (.seq (.tmp 12) (.tmp 9))) (.imp (.not (.lt (.tmp 4) (.tmp 2))) (.seq (.tmp 12) (.tmp 3)))) (.appS 10 [(.tmp 3), (.tmp 12)] [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 5)), (.int (.tmp 11))])))))))))))))) (.and (.appS 9 [.init] [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 10 [.init, (.tmp 4)] [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0)), (.int (.tmp 3))]) (.appS 0 [(.tmp 4)] [(.int (.tmp 3))]))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop38_link⟩, ⟨by decide, _, rfl, rfl, loop43_link⟩, trivial⟩)
    (fun _ _ ⟨«%result₄₉», hres, h⟩ => .intro n₃₂ (.intro «%result₄₉» (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → (∀ t2 : Int, (t2 = n₃₂) → ((∀ t3 : Store, True → (∀ t4 : Int, True → (∀ t5 : Int, True → ((loop38_sspec.pre (t3) [(Value.int n₃₂), (Value.int t4), (Value.int t5)]) → (∀ t6 : Int, ((t4 < t2) → (t6 = (0 : Int))) → (∀ t7 : Int, ((t4 < t2) → (t7 = (10 : Int))) → (((t4 < t2) → (∀ t8 : Store, True → (∀ t9 : Int, True → (∀ t10 : Int, True → ((loop43_sspec.pre (t8) [(Value.int n₃₂), (Value.int t4), (Value.int t9), (Value.int t10)]) → (∀ t11 : Int, ((t9 < t7) → (t11 = (t10 + (1 : Int)))) → (((t9 < t7) → (((-2147483648 : Int) ≤ t11) ∧ (t11 ≤ (2147483647 : Int)))) ∧ (∀ t12 : Int, ((t9 < t7) → (t12 = t11)) → (((t9 < t7) → (loop43_sspec.pre (t8) [(Value.int n₃₂), (Value.int t4), (Value.int (t9 + (1 : Int))), (Value.int t12)])) ∧ (∀ t13 : Int, True → (∀ t14 : Store, ((t9 < t7) → (loop43_sspec.post (t8) (t14) [(Value.int n₃₂), (Value.int t4), (Value.int (t9 + (1 : Int))), (Value.int t12), (Value.int t13)])) → (((¬ (t9 < t7)) → (loop38_sspec.pre (t8) [(Value.int n₃₂), (Value.int (t4 + (1 : Int))), (Value.int t10)])) ∧ (∀ t15 : Int, True → (∀ t16 : Store, ((¬ (t9 < t7)) → (loop38_sspec.post (t8) (t16) [(Value.int n₃₂), (Value.int (t4 + (1 : Int))), (Value.int t10), (Value.int t15)])) → (∀ t17 : Int, (((t9 < t7) → (t17 = t13)) ∧ ((¬ (t9 < t7)) → (t17 = t15))) → (∀ t18 : Store, (((t9 < t7) → (t18 = t14)) ∧ ((¬ (t9 < t7)) → (t18 = t16))) → (loop43_sspec.post (t8) (t18) [(Value.int n₃₂), (Value.int t4), (Value.int t9), (Value.int t10), (Value.int t17)]))))))))))))))))) ∧ (((t4 < t2) → (loop43_sspec.pre (t3) [(Value.int n₃₂), (Value.int t4), (Value.int t6), (Value.int t5)])) ∧ (∀ t8 : Int, True → (∀ t9 : Store, ((t4 < t2) → (loop43_sspec.post (t3) (t9) [(Value.int n₃₂), (Value.int t4), (Value.int t6), (Value.int t5), (Value.int t8)])) → (∀ t10 : Int, ((¬ (t4 < t2)) → (t10 = t5)) → (∀ t11 : Int, (((t4 < t2) → (t11 = t8)) ∧ ((¬ (t4 < t2)) → (t11 = t10))) → (∀ t12 : Store, (((t4 < t2) → (t12 = t9)) ∧ ((¬ (t4 < t2)) → (t12 = t3))) → (loop38_sspec.post (t3) (t12) [(Value.int n₃₂), (Value.int t4), (Value.int t5), (Value.int t11)])))))))))))))) ∧ ((loop38_sspec.pre (μ) [(Value.int n₃₂), (Value.int t1), (Value.int t0)]) ∧ (∀ t3 : Int, True → (∀ t4 : Store, (loop38_sspec.post (μ) (t4) [(Value.int n₃₂), (Value.int t1), (Value.int t0), (Value.int t3)]) → (∃ («%result₄₉» : Int), (Value.int t3) = .int «%result₄₉» ∧ (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop38_sspec, loop43_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₄₈_correct : tens₄₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn]) (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₁_body) down₃₀_body) tens₄₈_body) (by simp)

/-- The contract of `steps`. -/
def steps₅₈_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₅₀ : Int), arg0 = .int n₅₀ ∧ (isSInt32 n₅₀)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅₀ : Int) (result : Int), arg0 = .int n₅₀ ∧ res = .int result ∧ (isSInt32 result)
      | _, _, _, _ => False }

/-- `let steps n = ...`, without a contract: it gets the empty contract. Its proof
    says that `steps` doesn't fail on integers. -/
def steps₅₈_fn : RecFun where
  name := ⟨58, "steps"⟩
  recursive := false
  x := ⟨50, "n"⟩
  body := (.letin ⟨51, "i"⟩ (.int 0) (.letrec ⟨54, "%loop"⟩ ⟨55, "i"⟩ (.ite (.ite (.binop .lt (.var ⟨55, "i"⟩) (.var ⟨50, "n"⟩)) (.binop .lt (.var ⟨55, "i"⟩) (.int 100)) (.bool false)) (.letin ⟨57, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨55, "i"⟩) (.int 1)) (.letin ⟨56, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨54, "%loop"⟩) (.var ⟨57, "i"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨52, "i"⟩ (.var ⟨55, "i"⟩) (.var ⟨52, "i"⟩)))) (.app (.var ⟨54, "%loop"⟩) (.var ⟨51, "i"⟩))))
  ρ := [(⟨48, "tens"⟩, tens₄₈_fn.clos), (⟨30, "down"⟩, down₃₀_fn.clos), (⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := steps₅₈_spec

/-- The result of `steps` is an integer. -/
theorem steps₅₈_gives : steps₅₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [steps₅₈_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `steps`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop54_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨54, "%loop"⟩ [⟨50, "n"⟩]

/-- `loop54_sspec` says what the contract of the loop says. -/
theorem loop54_link :
    (Vc.LocalSpec.store loop54_sspec).LocalLink loopContracts ⟨54, "%loop"⟩ [⟨50, "n"⟩] [.int] .int := by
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

/-- The proof obligation of `steps`. If the proof fails, write one by hand. -/
theorem steps₅₈_body : steps₅₈_fn.BodyOk loopContracts [steps₅₈_fn, tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn] := by
  intro va μ ⟨n₅₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨50, "n"⟩] [] [] []
    (fun (result_v : Value) (μ' : Store) => ∃ (result : Int), result_v = .int result ∧ (isSInt32 result))
    [(⟨58, "steps"⟩, none), (⟨48, "tens"⟩, none), (⟨30, "down"⟩, none), (⟨21, "twice"⟩, none), (⟨8, "count"⟩, none)] [.value, .value, .value, .value, .value] [.store loop54_sspec] [(⟨54, "%loop"⟩, ⟨5, [⟨50, "n"⟩], [.int], true, .int⟩)] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.and (.forallStore .tt (.forallInt .tt (.imp (.appS 11 [(.tmp 1)] [(.int (.var ⟨50, "n"⟩)), (.int (.tmp 2))]) (.forallInt (.imp (.and (.lt (.tmp 2) (.var ⟨50, "n"⟩)) (.lt (.tmp 2) (.lit 100))) (.eq (.tmp 3) (.add (.tmp 2) (.lit 1)))) (.and (.imp (.and (.lt (.tmp 2) (.var ⟨50, "n"⟩)) (.lt (.tmp 2) (.lit 100))) (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647)))) (.forallInt (.imp (.and (.lt (.tmp 2) (.var ⟨50, "n"⟩)) (.lt (.tmp 2) (.lit 100))) (.eq (.tmp 4) (.tmp 3))) (.and (.imp (.and (.lt (.tmp 2) (.var ⟨50, "n"⟩)) (.lt (.tmp 2) (.lit 100))) (.appS 11 [(.tmp 1)] [(.int (.var ⟨50, "n"⟩)), (.int (.tmp 4))])) (.forallInt .tt (.forallStore (.imp (.and (.lt (.tmp 2) (.var ⟨50, "n"⟩)) (.lt (.tmp 2) (.lit 100))) (.appS 12 [(.tmp 1), (.tmp 6)] [(.int (.var ⟨50, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 5))])) (.forallInt (.imp (.not (.and (.lt (.tmp 2) (.var ⟨50, "n"⟩)) (.lt (.tmp 2) (.lit 100)))) (.eq (.tmp 7) (.tmp 2))) (.forallInt (.and (.imp (.and (.lt (.tmp 2) (.var ⟨50, "n"⟩)) (.lt (.tmp 2) (.lit 100))) (.eq (.tmp 8) (.tmp 5))) (.imp (.not (.and (.lt (.tmp 2) (.var ⟨50, "n"⟩)) (.lt (.tmp 2) (.lit 100)))) (.eq (.tmp 8) (.tmp 7)))) (.forallStore (.and (.imp (.and (.lt (.tmp 2) (.var ⟨50, "n"⟩)) (.lt (.tmp 2) (.lit 100))) (.seq (.tmp 9) (.tmp 6))) (.imp (.not (.and (.lt (.tmp 2) (.var ⟨50, "n"⟩)) (.lt (.tmp 2) (.lit 100)))) (.seq (.tmp 9) (.tmp 1)))) (.appS 12 [(.tmp 1), (.tmp 9)] [(.int (.var ⟨50, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 8))]))))))))))))) (.and (.appS 11 [.init] [(.int (.var ⟨50, "n"⟩)), (.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 12 [.init, (.tmp 2)] [(.int (.var ⟨50, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))]) (.appS 0 [(.tmp 2)] [(.int (.tmp 1))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop54_link⟩, trivial⟩)
    (fun _ _ ⟨result, hres, h⟩ => .intro n₅₀ (.intro result (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → ((∀ t1 : Store, True → (∀ t2 : Int, True → ((loop54_sspec.pre (t1) [(Value.int n₅₀), (Value.int t2)]) → (∀ t3 : Int, (((t2 < n₅₀) ∧ (t2 < (100 : Int))) → (t3 = (t2 + (1 : Int)))) → ((((t2 < n₅₀) ∧ (t2 < (100 : Int))) → (((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int)))) ∧ (∀ t4 : Int, (((t2 < n₅₀) ∧ (t2 < (100 : Int))) → (t4 = t3)) → ((((t2 < n₅₀) ∧ (t2 < (100 : Int))) → (loop54_sspec.pre (t1) [(Value.int n₅₀), (Value.int t4)])) ∧ (∀ t5 : Int, True → (∀ t6 : Store, (((t2 < n₅₀) ∧ (t2 < (100 : Int))) → (loop54_sspec.post (t1) (t6) [(Value.int n₅₀), (Value.int t4), (Value.int t5)])) → (∀ t7 : Int, ((¬ ((t2 < n₅₀) ∧ (t2 < (100 : Int)))) → (t7 = t2)) → (∀ t8 : Int, ((((t2 < n₅₀) ∧ (t2 < (100 : Int))) → (t8 = t5)) ∧ ((¬ ((t2 < n₅₀) ∧ (t2 < (100 : Int)))) → (t8 = t7))) → (∀ t9 : Store, ((((t2 < n₅₀) ∧ (t2 < (100 : Int))) → (t9 = t6)) ∧ ((¬ ((t2 < n₅₀) ∧ (t2 < (100 : Int)))) → (t9 = t1))) → (loop54_sspec.post (t1) (t9) [(Value.int n₅₀), (Value.int t2), (Value.int t8)]))))))))))))) ∧ ((loop54_sspec.pre (μ) [(Value.int n₅₀), (Value.int t0)]) ∧ (∀ t1 : Int, True → (∀ t2 : Store, (loop54_sspec.post (μ) (t2) [(Value.int n₅₀), (Value.int t0), (Value.int t1)]) → (∃ (result : Int), (Value.int t1) = .int result ∧ (isSInt32 result))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop54_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `steps` meets its contract: every call of `steps` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem steps₅₈_correct : steps₅₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [steps₅₈_fn, tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₁_body) down₃₀_body) tens₄₈_body) steps₅₈_body) (by simp)

/-- The contract on the store of a loop of a top-level expression, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop69_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨69, "%loop"⟩ []

/-- `loop69_sspec` says what the contract of the loop says. -/
theorem loop69_link :
    (Vc.LocalSpec.store loop69_sspec).LocalLink loopContracts ⟨69, "%loop"⟩ [] [.int, .int] .int := by
  refine Vc.StoreSpec.ofContract_link rfl (fun _ _ _ => rfl) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0, arg1] =>
      obtain ⟨_, _, harg0, harg1, _⟩ := h
      exact ⟨⟨_, harg0⟩, ⟨_, harg1⟩, trivial⟩
    | [] | [_] | _ :: _ :: _ :: _ => exact h.elim
  · intro _ vs μ v μ' h
    simp only [Vc.ResKind.Fits] at h ⊢
    grind


/-- The proof obligation of the top-level expression `(let _ = (steps 7) in (let s = 0 in (let %start = 0 in (let %end = 5 in (let rec %loop k = (fun s -> (if (k < %end) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop (k + 1)) s)) else (let %call = () in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))) in ((%loop %start) s))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [steps₅₈_fn, tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn] (.letin ⟨59, "_"⟩ (.app (.var ⟨58, "steps"⟩) (.int 7)) (.letin ⟨60, "s"⟩ (.int 0) (.letin ⟨67, "%start"⟩ (.int 0) (.letin ⟨68, "%end"⟩ (.int 5) (.letrec ⟨69, "%loop"⟩ ⟨70, "k"⟩ (.lam ⟨71, "s"⟩ (.ite (.binop .lt (.var ⟨70, "k"⟩) (.var ⟨68, "%end"⟩)) (.letin ⟨73, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨71, "s"⟩) (.int 3)) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨69, "%loop"⟩) (.binop .add (.var ⟨70, "k"⟩) (.int 1))) (.var ⟨73, "s"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨61, "s"⟩ (.var ⟨71, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨21, "twice"⟩) (.int 4))) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨30, "down"⟩) (.int 5))) (.letin ⟨63, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨48, "tens"⟩) (.int 2))) (.letin ⟨64, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨61, "s"⟩)) (.letin ⟨65, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))) (.app (.app (.var ⟨69, "%loop"⟩) (.var ⟨67, "%start"⟩)) (.var ⟨60, "s"⟩))))))) (fun _ _ => True) [(⟨58, "steps"⟩, steps₅₈_fn.clos), (⟨48, "tens"⟩, tens₄₈_fn.clos), (⟨30, "down"⟩, down₃₀_fn.clos), (⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨58, "steps"⟩, some 1), (⟨48, "tens"⟩, some 1), (⟨30, "down"⟩, some 1), (⟨21, "twice"⟩, some 1), (⟨8, "count"⟩, some 1)] [.int, .int, .int, .int, .int] [.store loop69_sspec] [(⟨69, "%loop"⟩, ⟨5, [], [.int, .int], true, .int⟩)]
    (.and (.appS 1 [.init] [(.int (.lit 7))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 7)), (.int (.tmp 0))]) (.forallInt (.eq (.tmp 2) (.tmp 0)) (.forallInt (.eq (.tmp 3) (.lit 0)) (.forallInt (.eq (.tmp 4) (.lit 0)) (.forallInt (.eq (.tmp 5) (.lit 5)) (.and (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 11 [(.tmp 6)] [(.int (.tmp 7)), (.int (.tmp 8))]) (.forallInt (.imp (.lt (.tmp 7) (.tmp 5)) (.eq (.tmp 9) (.add (.tmp 8) (.lit 3)))) (.and (.imp (.lt (.tmp 7) (.tmp 5)) (.and (.le (.lit (-2147483648)) (.tmp 9)) (.le (.tmp 9) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 7) (.tmp 5)) (.eq (.tmp 10) (.tmp 9))) (.and (.imp (.lt (.tmp 7) (.tmp 5)) (.appS 11 [(.tmp 6)] [(.int (.add (.tmp 7) (.lit 1))), (.int (.tmp 10))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 7) (.tmp 5)) (.appS 12 [(.tmp 6), (.tmp 12)] [(.int (.add (.tmp 7) (.lit 1))), (.int (.tmp 10)), (.int (.tmp 11))])) (.forallInt (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.eq (.tmp 13) (.tmp 8))) (.and (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.appS 9 [(.tmp 6)] [(.int (.lit 3))])) (.forallInt .tt (.forallStore (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.appS 10 [(.tmp 6), (.tmp 15)] [(.int (.lit 3)), (.int (.tmp 14))])) (.and (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.appS 7 [(.tmp 15)] [(.int (.lit 4))])) (.forallInt .tt (.forallStore (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.appS 8 [(.tmp 15), (.tmp 17)] [(.int (.lit 4)), (.int (.tmp 16))])) (.forallInt (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.eq (.tmp 18) (.add (.tmp 14) (.tmp 16)))) (.and (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.and (.le (.lit (-2147483648)) (.tmp 18)) (.le (.tmp 18) (.lit 2147483647)))) (.and (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.appS 5 [(.tmp 17)] [(.int (.lit 5))])) (.forallInt .tt (.forallStore (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.appS 6 [(.tmp 17), (.tmp 20)] [(.int (.lit 5)), (.int (.tmp 19))])) (.forallInt (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.eq (.tmp 21) (.add (.tmp 18) (.tmp 19)))) (.and (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.and (.le (.lit (-2147483648)) (.tmp 21)) (.le (.tmp 21) (.lit 2147483647)))) (.and (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.appS 3 [(.tmp 20)] [(.int (.lit 2))])) (.forallInt .tt (.forallStore (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.appS 4 [(.tmp 20), (.tmp 23)] [(.int (.lit 2)), (.int (.tmp 22))])) (.forallInt (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.eq (.tmp 24) (.add (.tmp 21) (.tmp 22)))) (.and (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.and (.le (.lit (-2147483648)) (.tmp 24)) (.le (.tmp 24) (.lit 2147483647)))) (.forallInt (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.eq (.tmp 25) (.add (.tmp 24) (.tmp 13)))) (.and (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.and (.le (.lit (-2147483648)) (.tmp 25)) (.le (.tmp 25) (.lit 2147483647)))) (.forallInt (.and (.imp (.lt (.tmp 7) (.tmp 5)) (.eq (.tmp 26) (.tmp 11))) (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.eq (.tmp 26) (.tmp 25)))) (.forallStore (.and (.imp (.lt (.tmp 7) (.tmp 5)) (.seq (.tmp 27) (.tmp 12))) (.imp (.not (.lt (.tmp 7) (.tmp 5))) (.seq (.tmp 27) (.tmp 23)))) (.appS 12 [(.tmp 6), (.tmp 27)] [(.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 26))])))))))))))))))))))))))))))))))))) (.and (.appS 11 [(.tmp 1)] [(.int (.tmp 4)), (.int (.tmp 3))]) (.forallInt .tt (.forallStore (.appS 12 [(.tmp 1), (.tmp 7)] [(.int (.tmp 4)), (.int (.tmp 3)), (.int (.tmp 6))]) (.appS 0 [(.tmp 7)] []))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨steps₅₈_gives, tens₄₈_gives, down₃₀_gives, twice₂₁_gives, count₈_gives, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop69_link⟩, trivial⟩) (fun _ _ _ => trivial)
  kernel_show ((steps₅₈_spec.pre [(Value.int (7 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (steps₅₈_spec.post [(Value.int (7 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → (∀ t3 : Int, (t3 = (0 : Int)) → (∀ t4 : Int, (t4 = (0 : Int)) → (∀ t5 : Int, (t5 = (5 : Int)) → ((∀ t6 : Store, True → (∀ t7 : Int, True → (∀ t8 : Int, True → ((loop69_sspec.pre (t6) [(Value.int t7), (Value.int t8)]) → (∀ t9 : Int, ((t7 < t5) → (t9 = (t8 + (3 : Int)))) → (((t7 < t5) → (((-2147483648 : Int) ≤ t9) ∧ (t9 ≤ (2147483647 : Int)))) ∧ (∀ t10 : Int, ((t7 < t5) → (t10 = t9)) → (((t7 < t5) → (loop69_sspec.pre (t6) [(Value.int (t7 + (1 : Int))), (Value.int t10)])) ∧ (∀ t11 : Int, True → (∀ t12 : Store, ((t7 < t5) → (loop69_sspec.post (t6) (t12) [(Value.int (t7 + (1 : Int))), (Value.int t10), (Value.int t11)])) → (∀ t13 : Int, ((¬ (t7 < t5)) → (t13 = t8)) → (((¬ (t7 < t5)) → (count₈_spec.pre [(Value.int (3 : Int))] (t6))) ∧ (∀ t14 : Int, True → (∀ t15 : Store, ((¬ (t7 < t5)) → (count₈_spec.post [(Value.int (3 : Int))] (t6) (Value.int t14) (t15))) → (((¬ (t7 < t5)) → (twice₂₁_spec.pre [(Value.int (4 : Int))] (t15))) ∧ (∀ t16 : Int, True → (∀ t17 : Store, ((¬ (t7 < t5)) → (twice₂₁_spec.post [(Value.int (4 : Int))] (t15) (Value.int t16) (t17))) → (∀ t18 : Int, ((¬ (t7 < t5)) → (t18 = (t14 + t16))) → (((¬ (t7 < t5)) → (((-2147483648 : Int) ≤ t18) ∧ (t18 ≤ (2147483647 : Int)))) ∧ (((¬ (t7 < t5)) → (down₃₀_spec.pre [(Value.int (5 : Int))] (t17))) ∧ (∀ t19 : Int, True → (∀ t20 : Store, ((¬ (t7 < t5)) → (down₃₀_spec.post [(Value.int (5 : Int))] (t17) (Value.int t19) (t20))) → (∀ t21 : Int, ((¬ (t7 < t5)) → (t21 = (t18 + t19))) → (((¬ (t7 < t5)) → (((-2147483648 : Int) ≤ t21) ∧ (t21 ≤ (2147483647 : Int)))) ∧ (((¬ (t7 < t5)) → (tens₄₈_spec.pre [(Value.int (2 : Int))] (t20))) ∧ (∀ t22 : Int, True → (∀ t23 : Store, ((¬ (t7 < t5)) → (tens₄₈_spec.post [(Value.int (2 : Int))] (t20) (Value.int t22) (t23))) → (∀ t24 : Int, ((¬ (t7 < t5)) → (t24 = (t21 + t22))) → (((¬ (t7 < t5)) → (((-2147483648 : Int) ≤ t24) ∧ (t24 ≤ (2147483647 : Int)))) ∧ (∀ t25 : Int, ((¬ (t7 < t5)) → (t25 = (t24 + t13))) → (((¬ (t7 < t5)) → (((-2147483648 : Int) ≤ t25) ∧ (t25 ≤ (2147483647 : Int)))) ∧ (∀ t26 : Int, (((t7 < t5) → (t26 = t11)) ∧ ((¬ (t7 < t5)) → (t26 = t25))) → (∀ t27 : Store, (((t7 < t5) → (t27 = t12)) ∧ ((¬ (t7 < t5)) → (t27 = t23))) → (loop69_sspec.post (t6) (t27) [(Value.int t7), (Value.int t8), (Value.int t26)])))))))))))))))))))))))))))))))))) ∧ ((loop69_sspec.pre (t1) [(Value.int t4), (Value.int t3)]) ∧ (∀ t6 : Int, True → (∀ t7 : Store, (loop69_sspec.post (t1) (t7) [(Value.int t4), (Value.int t3), (Value.int t6)]) → True)))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop69_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, steps₅₈_spec, tens₄₈_spec, down₃₀_spec, twice₂₁_spec, count₈_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (steps 7) in (let s = 0 in (let %start = 0 in (let %end = 5 in (let rec %loop k = (fun s -> (if (k < %end) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop (k + 1)) s)) else (let %call = () in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))) in ((%loop %start) s))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨59, "_"⟩ (.app (.var ⟨58, "steps"⟩) (.int 7)) (.letin ⟨60, "s"⟩ (.int 0) (.letin ⟨67, "%start"⟩ (.int 0) (.letin ⟨68, "%end"⟩ (.int 5) (.letrec ⟨69, "%loop"⟩ ⟨70, "k"⟩ (.lam ⟨71, "s"⟩ (.ite (.binop .lt (.var ⟨70, "k"⟩) (.var ⟨68, "%end"⟩)) (.letin ⟨73, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨71, "s"⟩) (.int 3)) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨69, "%loop"⟩) (.binop .add (.var ⟨70, "k"⟩) (.int 1))) (.var ⟨73, "s"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨61, "s"⟩ (.var ⟨71, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨21, "twice"⟩) (.int 4))) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨30, "down"⟩) (.int 5))) (.letin ⟨63, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨48, "tens"⟩) (.int 2))) (.letin ⟨64, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨61, "s"⟩)) (.letin ⟨65, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))) (.app (.app (.var ⟨69, "%loop"⟩) (.var ⟨67, "%start"⟩)) (.var ⟨60, "s"⟩))))))) (fun _ _ => True) [(⟨58, "steps"⟩, steps₅₈_fn.clos), (⟨48, "tens"⟩, tens₄₈_fn.clos), (⟨30, "down"⟩, down₃₀_fn.clos), (⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [steps₅₈_fn, tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₁_body) down₃₀_body) tens₄₈_body) steps₅₈_body) (top1_wp μ)
