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
      post := fun _ _ res _ => ∃ (n₀ : Int) (result₉ : Int), ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ res = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ = n₀) }
  | 16 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₁₇ : Int) (s₁₈ : Int) (n₁₀ : Int), arg0 = .int i₁₇ ∧ arg1 = .int s₁₈ ∧ ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 i₁₇) ∧ (isSInt32 s₁₈) ∧ ((0 ≤ i₁₇) ∧ (i₁₇ ≤ n₁₀)) ∧ (s₁₈ = (2 * i₁₇))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₀ : Int) (result₂₄ : Int), ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ res = .int result₂₄ ∧ (isSInt32 result₂₄) ∧ (result₂₄ = (2 * n₁₀)) }
  | 28 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (n₂₉ : Int) (n₂₅ : Int), arg0 = .int n₂₉ ∧ ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 1000)) ∧ (isSInt32 n₂₉) ∧ ((0 ≤ n₂₉) ∧ (n₂₉ ≤ 1000))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₃₃ : Int), res = .int result₃₃ ∧ (isSInt32 result₃₃) ∧ (result₃₃ = 0) }
  | 40 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₄₁ : Int) (s₄₂ : Int) (n₃₄ : Int), arg0 = .int i₄₁ ∧ arg1 = .int s₄₂ ∧ ρ.lookup ⟨34, "n"⟩ = some (.int n₃₄) ∧ (isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100)) ∧ (isSInt32 i₄₁) ∧ (isSInt32 s₄₂) ∧ ((0 ≤ i₄₁) ∧ ((i₄₁ ≤ n₃₄) ∧ (s₄₂ = (10 * i₄₁))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₄ : Int) (result₅₇ : Int), ρ.lookup ⟨34, "n"⟩ = some (.int n₃₄) ∧ res = .int result₅₇ ∧ (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄)) }
  | 49 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (j₅₀ : Int) (s₅₁ : Int) (n₃₄ : Int) (i₄₁ : Int), arg0 = .int j₅₀ ∧ arg1 = .int s₅₁ ∧ ρ.lookup ⟨34, "n"⟩ = some (.int n₃₄) ∧ ρ.lookup ⟨41, "i"⟩ = some (.int i₄₁) ∧ (isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100)) ∧ (isSInt32 j₅₀) ∧ (isSInt32 s₅₁) ∧ ((0 ≤ j₅₀) ∧ ((j₅₀ ≤ 10) ∧ ((0 ≤ i₄₁) ∧ ((i₄₁ < n₃₄) ∧ (s₅₁ = ((10 * i₄₁) + j₅₀))))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₄ : Int) (result₅₇ : Int), ρ.lookup ⟨34, "n"⟩ = some (.int n₃₄) ∧ res = .int result₅₇ ∧ (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄)) }
  | 62 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₆₃ : Int) (n₅₈ : Int), arg0 = .int i₆₃ ∧ ρ.lookup ⟨58, "n"⟩ = some (.int n₅₈) ∧ (isSInt32 n₅₈) ∧ (isSInt32 i₆₃) ∧ ((0 ≤ i₆₃) ∧ (i₆₃ ≤ 100))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result : Int), res = .int result ∧ (isSInt32 result) }
  | 77 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (k₇₈ : Int) (s₇₉ : Int), arg0 = .int k₇₈ ∧ arg1 = .int s₇₉ ∧ (isSInt32 k₇₈) ∧ (isSInt32 s₇₉) ∧ ((0 ≤ k₇₈) ∧ ((k₇₈ ≤ 5) ∧ (s₇₉ = (3 * k₇₈))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result : Int), res = .int result ∧ (isSInt32 result) }
  | _ => none

/-- The contract of `count`. -/
def count₈_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) (result₉ : Int), arg0 = .int n₀ ∧ res = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ = n₀)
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
    (fun (result₉_v : Value) (μ' : Store) => ∃ (result₉ : Int), result₉_v = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ = n₀))
    [(⟨8, "count"⟩, none)] [.value] [.store loop4_sspec] [(⟨4, "%loop"⟩, ⟨1, [⟨0, "n"⟩], [.int], true, .int⟩)] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.and (.forallStore .tt (.forallInt .tt (.imp (.appS 3 [(.tmp 1)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 2))]) (.forallInt (.imp (.lt (.tmp 2) (.var ⟨0, "n"⟩)) (.eq (.tmp 3) (.add (.tmp 2) (.lit 1)))) (.and (.imp (.lt (.tmp 2) (.var ⟨0, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 2) (.var ⟨0, "n"⟩)) (.eq (.tmp 4) (.tmp 3))) (.and (.imp (.lt (.tmp 2) (.var ⟨0, "n"⟩)) (.appS 3 [(.tmp 1)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 4))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 2) (.var ⟨0, "n"⟩)) (.appS 4 [(.tmp 1), (.tmp 6)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 5))])) (.forallInt (.imp (.not (.lt (.tmp 2) (.var ⟨0, "n"⟩))) (.eq (.tmp 7) (.tmp 2))) (.forallInt (.and (.imp (.lt (.tmp 2) (.var ⟨0, "n"⟩)) (.eq (.tmp 8) (.tmp 5))) (.imp (.not (.lt (.tmp 2) (.var ⟨0, "n"⟩))) (.eq (.tmp 8) (.tmp 7)))) (.forallStore (.and (.imp (.lt (.tmp 2) (.var ⟨0, "n"⟩)) (.seq (.tmp 9) (.tmp 6))) (.imp (.not (.lt (.tmp 2) (.var ⟨0, "n"⟩))) (.seq (.tmp 9) (.tmp 1)))) (.appS 4 [(.tmp 1), (.tmp 9)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 8))]))))))))))))) (.and (.appS 3 [.init] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 2)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))]) (.appS 0 [(.tmp 2)] [(.int (.tmp 1))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop4_link⟩, trivial⟩)
    (fun _ _ ⟨result₉, hres, h⟩ => .intro n₀ (.intro result₉ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → ((∀ t1 : Store, True → (∀ t2 : Int, True → ((loop4_sspec.pre (t1) [(Value.int n₀), (Value.int t2)]) → (∀ t3 : Int, ((t2 < n₀) → (t3 = (t2 + (1 : Int)))) → (((t2 < n₀) → (((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int)))) ∧ (∀ t4 : Int, ((t2 < n₀) → (t4 = t3)) → (((t2 < n₀) → (loop4_sspec.pre (t1) [(Value.int n₀), (Value.int t4)])) ∧ (∀ t5 : Int, True → (∀ t6 : Store, ((t2 < n₀) → (loop4_sspec.post (t1) (t6) [(Value.int n₀), (Value.int t4), (Value.int t5)])) → (∀ t7 : Int, ((¬ (t2 < n₀)) → (t7 = t2)) → (∀ t8 : Int, (((t2 < n₀) → (t8 = t5)) ∧ ((¬ (t2 < n₀)) → (t8 = t7))) → (∀ t9 : Store, (((t2 < n₀) → (t9 = t6)) ∧ ((¬ (t2 < n₀)) → (t9 = t1))) → (loop4_sspec.post (t1) (t9) [(Value.int n₀), (Value.int t2), (Value.int t8)]))))))))))))) ∧ ((loop4_sspec.pre (μ) [(Value.int n₀), (Value.int t0)]) ∧ (∀ t1 : Int, True → (∀ t2 : Store, (loop4_sspec.post (μ) (t2) [(Value.int n₀), (Value.int t0), (Value.int t1)]) → (∃ (result₉ : Int), (Value.int t1) = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ = n₀))))))))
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
      | [arg0], _, res, _ => ∃ (n₁₀ : Int) (result₂₄ : Int), arg0 = .int n₁₀ ∧ res = .int result₂₄ ∧ (isSInt32 result₂₄) ∧ (result₂₄ = (2 * n₁₀))
      | _, _, _, _ => False }

/-- `let twice n = ...`, with its contract. -/
def twice₂₃_fn : RecFun where
  name := ⟨23, "twice"⟩
  recursive := false
  x := ⟨10, "n"⟩
  body := (.letin ⟨11, "s"⟩ (.int 0) (.letin ⟨12, "i"⟩ (.int 0) (.letrec ⟨16, "%loop"⟩ ⟨17, "i"⟩ (.lam ⟨18, "s"⟩ (.ite (.binop .lt (.var ⟨17, "i"⟩) (.var ⟨10, "n"⟩)) (.letin ⟨20, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨18, "s"⟩) (.int 2)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨22, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨17, "i"⟩) (.int 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨22, "i"⟩)) (.var ⟨20, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨13, "i"⟩ (.var ⟨17, "i"⟩) (.letin ⟨14, "s"⟩ (.var ⟨18, "s"⟩) (.var ⟨14, "s"⟩)))))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨12, "i"⟩)) (.var ⟨11, "s"⟩)))))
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
    (fun (result₂₄_v : Value) (μ' : Store) => ∃ (result₂₄ : Int), result₂₄_v = .int result₂₄ ∧ (isSInt32 result₂₄) ∧ (result₂₄ = (2 * n₁₀)))
    [(⟨23, "twice"⟩, none), (⟨8, "count"⟩, none)] [.value, .value] [.store loop16_sspec] [(⟨16, "%loop"⟩, ⟨2, [⟨10, "n"⟩], [.int, .int], true, .int⟩)] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.and (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 5 [(.tmp 2)] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))]) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.eq (.tmp 5) (.add (.tmp 4) (.lit 2)))) (.and (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 5)) (.le (.tmp 5) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.eq (.tmp 6) (.tmp 5))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.eq (.tmp 7) (.add (.tmp 3) (.lit 1)))) (.and (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.eq (.tmp 8) (.tmp 7))) (.and (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.appS 5 [(.tmp 2)] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 8)), (.int (.tmp 6))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.appS 6 [(.tmp 2), (.tmp 10)] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 8)), (.int (.tmp 6)), (.int (.tmp 9))])) (.forallInt (.imp (.not (.lt (.tmp 3) (.var ⟨10, "n"⟩))) (.eq (.tmp 11) (.tmp 3))) (.forallInt (.imp (.not (.lt (.tmp 3) (.var ⟨10, "n"⟩))) (.eq (.tmp 12) (.tmp 4))) (.forallInt (.and (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.eq (.tmp 13) (.tmp 9))) (.imp (.not (.lt (.tmp 3) (.var ⟨10, "n"⟩))) (.eq (.tmp 13) (.tmp 12)))) (.forallStore (.and (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.seq (.tmp 14) (.tmp 10))) (.imp (.not (.lt (.tmp 3) (.var ⟨10, "n"⟩))) (.seq (.tmp 14) (.tmp 2)))) (.appS 6 [(.tmp 2), (.tmp 14)] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4)), (.int (.tmp 13))])))))))))))))))))) (.and (.appS 5 [.init] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 6 [.init, (.tmp 3)] [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop16_link⟩, trivial⟩)
    (fun _ _ ⟨result₂₄, hres, h⟩ => .intro n₁₀ (.intro result₂₄ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((∀ t2 : Store, True → (∀ t3 : Int, True → (∀ t4 : Int, True → ((loop16_sspec.pre (t2) [(Value.int n₁₀), (Value.int t3), (Value.int t4)]) → (∀ t5 : Int, ((t3 < n₁₀) → (t5 = (t4 + (2 : Int)))) → (((t3 < n₁₀) → (((-2147483648 : Int) ≤ t5) ∧ (t5 ≤ (2147483647 : Int)))) ∧ (∀ t6 : Int, ((t3 < n₁₀) → (t6 = t5)) → (∀ t7 : Int, ((t3 < n₁₀) → (t7 = (t3 + (1 : Int)))) → (((t3 < n₁₀) → (((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int)))) ∧ (∀ t8 : Int, ((t3 < n₁₀) → (t8 = t7)) → (((t3 < n₁₀) → (loop16_sspec.pre (t2) [(Value.int n₁₀), (Value.int t8), (Value.int t6)])) ∧ (∀ t9 : Int, True → (∀ t10 : Store, ((t3 < n₁₀) → (loop16_sspec.post (t2) (t10) [(Value.int n₁₀), (Value.int t8), (Value.int t6), (Value.int t9)])) → (∀ t11 : Int, ((¬ (t3 < n₁₀)) → (t11 = t3)) → (∀ t12 : Int, ((¬ (t3 < n₁₀)) → (t12 = t4)) → (∀ t13 : Int, (((t3 < n₁₀) → (t13 = t9)) ∧ ((¬ (t3 < n₁₀)) → (t13 = t12))) → (∀ t14 : Store, (((t3 < n₁₀) → (t14 = t10)) ∧ ((¬ (t3 < n₁₀)) → (t14 = t2))) → (loop16_sspec.post (t2) (t14) [(Value.int n₁₀), (Value.int t3), (Value.int t4), (Value.int t13)])))))))))))))))))) ∧ ((loop16_sspec.pre (μ) [(Value.int n₁₀), (Value.int t1), (Value.int t0)]) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (loop16_sspec.post (μ) (t3) [(Value.int n₁₀), (Value.int t1), (Value.int t0), (Value.int t2)]) → (∃ (result₂₄ : Int), (Value.int t2) = .int result₂₄ ∧ (isSInt32 result₂₄) ∧ (result₂₄ = (2 * n₁₀))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop16_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₃_correct : twice₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₃_fn, count₈_fn]) (.cons (.cons .nil count₈_body) twice₂₃_body) (by simp)

/-- The contract of `down`. -/
def down₃₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₂₅ : Int), arg0 = .int n₂₅ ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂₅ : Int) (result₃₃ : Int), arg0 = .int n₂₅ ∧ res = .int result₃₃ ∧ (isSInt32 result₃₃) ∧ (result₃₃ = 0)
      | _, _, _, _ => False }

/-- `let down n = ...`, with its contract. -/
def down₃₂_fn : RecFun where
  name := ⟨32, "down"⟩
  recursive := false
  x := ⟨25, "n"⟩
  body := (.letrec ⟨28, "%loop"⟩ ⟨29, "n"⟩ (.ite (.binop .gt (.var ⟨29, "n"⟩) (.int 0)) (.letin ⟨31, "n"⟩ (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨29, "n"⟩) (.int 1)) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨28, "%loop"⟩) (.var ⟨31, "n"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨26, "n"⟩ (.var ⟨29, "n"⟩) (.var ⟨26, "n"⟩)))) (.app (.var ⟨28, "%loop"⟩) (.var ⟨25, "n"⟩)))
  ρ := [(⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := down₃₂_spec

/-- The result of `down` is an integer. -/
theorem down₃₂_gives : down₃₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [down₃₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `down`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop28_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨28, "%loop"⟩ [⟨25, "n"⟩]

/-- `loop28_sspec` says what the contract of the loop says. -/
theorem loop28_link :
    (Vc.LocalSpec.store loop28_sspec).LocalLink loopContracts ⟨28, "%loop"⟩ [⟨25, "n"⟩] [.int] .int := by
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
theorem down₃₂_body : down₃₂_fn.BodyOk loopContracts [down₃₂_fn, twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₂₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨25, "n"⟩] [] [] []
    (fun (result₃₃_v : Value) (μ' : Store) => ∃ (result₃₃ : Int), result₃₃_v = .int result₃₃ ∧ (isSInt32 result₃₃) ∧ (result₃₃ = 0))
    [(⟨32, "down"⟩, none), (⟨23, "twice"⟩, none), (⟨8, "count"⟩, none)] [.value, .value, .value] [.store loop28_sspec] [(⟨28, "%loop"⟩, ⟨3, [⟨25, "n"⟩], [.int], true, .int⟩)] true
    (.and (.forallStore .tt (.forallInt .tt (.imp (.appS 7 [(.tmp 0)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 1))]) (.forallInt (.imp (.lt (.lit 0) (.tmp 1)) (.eq (.tmp 2) (.sub (.tmp 1) (.lit 1)))) (.and (.imp (.lt (.lit 0) (.tmp 1)) (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647)))) (.forallInt (.imp (.lt (.lit 0) (.tmp 1)) (.eq (.tmp 3) (.tmp 2))) (.and (.imp (.lt (.lit 0) (.tmp 1)) (.appS 7 [(.tmp 0)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 3))])) (.forallInt .tt (.forallStore (.imp (.lt (.lit 0) (.tmp 1)) (.appS 8 [(.tmp 0), (.tmp 5)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))])) (.forallInt (.imp (.not (.lt (.lit 0) (.tmp 1))) (.eq (.tmp 6) (.tmp 1))) (.forallInt (.and (.imp (.lt (.lit 0) (.tmp 1)) (.eq (.tmp 7) (.tmp 4))) (.imp (.not (.lt (.lit 0) (.tmp 1))) (.eq (.tmp 7) (.tmp 6)))) (.forallStore (.and (.imp (.lt (.lit 0) (.tmp 1)) (.seq (.tmp 8) (.tmp 5))) (.imp (.not (.lt (.lit 0) (.tmp 1))) (.seq (.tmp 8) (.tmp 0)))) (.appS 8 [(.tmp 0), (.tmp 8)] [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 7))]))))))))))))) (.and (.appS 7 [.init] [(.int (.var ⟨25, "n"⟩)), (.int (.var ⟨25, "n"⟩))]) (.forallInt .tt (.forallStore (.appS 8 [.init, (.tmp 1)] [(.int (.var ⟨25, "n"⟩)), (.int (.var ⟨25, "n"⟩)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] [(.int (.tmp 0))])))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop28_link⟩, trivial⟩)
    (fun _ _ ⟨result₃₃, hres, h⟩ => .intro n₂₅ (.intro result₃₃ (⟨rfl, hres, h⟩)))
  kernel_show (((∀ t0 : Store, True → (∀ t1 : Int, True → ((loop28_sspec.pre (t0) [(Value.int n₂₅), (Value.int t1)]) → (∀ t2 : Int, (((0 : Int) < t1) → (t2 = (t1 - (1 : Int)))) → ((((0 : Int) < t1) → (((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int)))) ∧ (∀ t3 : Int, (((0 : Int) < t1) → (t3 = t2)) → ((((0 : Int) < t1) → (loop28_sspec.pre (t0) [(Value.int n₂₅), (Value.int t3)])) ∧ (∀ t4 : Int, True → (∀ t5 : Store, (((0 : Int) < t1) → (loop28_sspec.post (t0) (t5) [(Value.int n₂₅), (Value.int t3), (Value.int t4)])) → (∀ t6 : Int, ((¬ ((0 : Int) < t1)) → (t6 = t1)) → (∀ t7 : Int, ((((0 : Int) < t1) → (t7 = t4)) ∧ ((¬ ((0 : Int) < t1)) → (t7 = t6))) → (∀ t8 : Store, ((((0 : Int) < t1) → (t8 = t5)) ∧ ((¬ ((0 : Int) < t1)) → (t8 = t0))) → (loop28_sspec.post (t0) (t8) [(Value.int n₂₅), (Value.int t1), (Value.int t7)]))))))))))))) ∧ ((loop28_sspec.pre (μ) [(Value.int n₂₅), (Value.int n₂₅)]) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (loop28_sspec.post (μ) (t1) [(Value.int n₂₅), (Value.int n₂₅), (Value.int t0)]) → (∃ (result₃₃ : Int), (Value.int t0) = .int result₃₃ ∧ (isSInt32 result₃₃) ∧ (result₃₃ = 0)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop28_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `down` meets its contract: every call of `down` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem down₃₂_correct : down₃₂_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [down₃₂_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) down₃₂_body) (by simp)

/-- The contract of `tens`. -/
def tens₅₆_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₄ : Int), arg0 = .int n₃₄ ∧ (isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₄ : Int) (result₅₇ : Int), arg0 = .int n₃₄ ∧ res = .int result₅₇ ∧ (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄))
      | _, _, _, _ => False }

/-- `let tens n = ...`, with its contract. -/
def tens₅₆_fn : RecFun where
  name := ⟨56, "tens"⟩
  recursive := false
  x := ⟨34, "n"⟩
  body := (.letin ⟨35, "s"⟩ (.int 0) (.letin ⟨36, "i"⟩ (.int 0) (.letrec ⟨40, "%loop"⟩ ⟨41, "i"⟩ (.lam ⟨42, "s"⟩ (.ite (.binop .lt (.var ⟨41, "i"⟩) (.var ⟨34, "n"⟩)) (.letin ⟨43, "j"⟩ (.int 0) (.letrec ⟨49, "%loop"⟩ ⟨50, "j"⟩ (.lam ⟨51, "s"⟩ (.ite (.binop .lt (.var ⟨50, "j"⟩) (.int 10)) (.letin ⟨53, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨51, "s"⟩) (.int 1)) (.letin ⟨52, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨55, "j"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨50, "j"⟩) (.int 1)) (.letin ⟨54, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨49, "%loop"⟩) (.var ⟨55, "j"⟩)) (.var ⟨53, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨44, "j"⟩ (.var ⟨50, "j"⟩) (.letin ⟨45, "s"⟩ (.var ⟨51, "s"⟩) (.letin ⟨47, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨41, "i"⟩) (.int 1)) (.letin ⟨46, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨40, "%loop"⟩) (.var ⟨47, "i"⟩)) (.var ⟨45, "s"⟩)))))))) (.app (.app (.var ⟨49, "%loop"⟩) (.var ⟨43, "j"⟩)) (.var ⟨42, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨37, "i"⟩ (.var ⟨41, "i"⟩) (.letin ⟨38, "s"⟩ (.var ⟨42, "s"⟩) (.var ⟨38, "s"⟩)))))) (.app (.app (.var ⟨40, "%loop"⟩) (.var ⟨36, "i"⟩)) (.var ⟨35, "s"⟩)))))
  ρ := [(⟨32, "down"⟩, down₃₂_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := tens₅₆_spec

/-- The result of `tens` is an integer. -/
theorem tens₅₆_gives : tens₅₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [tens₅₆_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `tens`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop40_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨40, "%loop"⟩ [⟨34, "n"⟩]

/-- `loop40_sspec` says what the contract of the loop says. -/
theorem loop40_link :
    (Vc.LocalSpec.store loop40_sspec).LocalLink loopContracts ⟨40, "%loop"⟩ [⟨34, "n"⟩] [.int, .int] .int := by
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
def loop49_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨49, "%loop"⟩ [⟨34, "n"⟩, ⟨41, "i"⟩]

/-- `loop49_sspec` says what the contract of the loop says. -/
theorem loop49_link :
    (Vc.LocalSpec.store loop49_sspec).LocalLink loopContracts ⟨49, "%loop"⟩ [⟨34, "n"⟩, ⟨41, "i"⟩] [.int, .int] .int := by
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
theorem tens₅₆_body : tens₅₆_fn.BodyOk loopContracts [tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₃₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨34, "n"⟩] [] [] []
    (fun (result₅₇_v : Value) (μ' : Store) => ∃ (result₅₇ : Int), result₅₇_v = .int result₅₇ ∧ (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄)))
    [(⟨56, "tens"⟩, none), (⟨32, "down"⟩, none), (⟨23, "twice"⟩, none), (⟨8, "count"⟩, none)] [.value, .value, .value, .value] [.store loop40_sspec, .store loop49_sspec] [(⟨40, "%loop"⟩, ⟨4, [⟨34, "n"⟩], [.int, .int], true, .int⟩), (⟨49, "%loop"⟩, ⟨5, [⟨34, "n"⟩, ⟨41, "i"⟩], [.int, .int], true, .int⟩)] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.and (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 9 [(.tmp 2)] [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))]) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨34, "n"⟩)) (.eq (.tmp 5) (.lit 0))) (.and (.imp (.lt (.tmp 3) (.var ⟨34, "n"⟩)) (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 11 [(.tmp 6)] [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 7)), (.int (.tmp 8))]) (.forallInt (.imp (.lt (.tmp 7) (.lit 10)) (.eq (.tmp 9) (.add (.tmp 8) (.lit 1)))) (.and (.imp (.lt (.tmp 7) (.lit 10)) (.and (.le (.lit (-2147483648)) (.tmp 9)) (.le (.tmp 9) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 7) (.lit 10)) (.eq (.tmp 10) (.tmp 9))) (.forallInt (.imp (.lt (.tmp 7) (.lit 10)) (.eq (.tmp 11) (.add (.tmp 7) (.lit 1)))) (.and (.imp (.lt (.tmp 7) (.lit 10)) (.and (.le (.lit (-2147483648)) (.tmp 11)) (.le (.tmp 11) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 7) (.lit 10)) (.eq (.tmp 12) (.tmp 11))) (.and (.imp (.lt (.tmp 7) (.lit 10)) (.appS 11 [(.tmp 6)] [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 12)), (.int (.tmp 10))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 7) (.lit 10)) (.appS 12 [(.tmp 6), (.tmp 14)] [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 12)), (.int (.tmp 10)), (.int (.tmp 13))])) (.forallInt (.imp (.not (.lt (.tmp 7) (.lit 10))) (.eq (.tmp 15) (.tmp 7))) (.forallInt (.imp (.not (.lt (.tmp 7) (.lit 10))) (.eq (.tmp 16) (.tmp 8))) (.forallInt (.imp (.not (.lt (.tmp 7) (.lit 10))) (.eq (.tmp 17) (.add (.tmp 3) (.lit 1)))) (.and (.imp (.not (.lt (.tmp 7) (.lit 10))) (.and (.le (.lit (-2147483648)) (.tmp 17)) (.le (.tmp 17) (.lit 2147483647)))) (.forallInt (.imp (.not (.lt (.tmp 7) (.lit 10))) (.eq (.tmp 18) (.tmp 17))) (.and (.imp (.not (.lt (.tmp 7) (.lit 10))) (.appS 9 [(.tmp 6)] [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 18)), (.int (.tmp 16))])) (.forallInt .tt (.forallStore (.imp (.not (.lt (.tmp 7) (.lit 10))) (.appS 10 [(.tmp 6), (.tmp 20)] [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 18)), (.int (.tmp 16)), (.int (.tmp 19))])) (.forallInt (.and (.imp (.lt (.tmp 7) (.lit 10)) (.eq (.tmp 21) (.tmp 13))) (.imp (.not (.lt (.tmp 7) (.lit 10))) (.eq (.tmp 21) (.tmp 19)))) (.forallStore (.and (.imp (.lt (.tmp 7) (.lit 10)) (.seq (.tmp 22) (.tmp 14))) (.imp (.not (.lt (.tmp 7) (.lit 10))) (.seq (.tmp 22) (.tmp 20)))) (.appS 12 [(.tmp 6), (.tmp 22)] [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 21))]))))))))))))))))))))))))) (.and (.imp (.lt (.tmp 3) (.var ⟨34, "n"⟩)) (.appS 11 [(.tmp 2)] [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 5)), (.int (.tmp 4))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 3) (.var ⟨34, "n"⟩)) (.appS 12 [(.tmp 2), (.tmp 7)] [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 5)), (.int (.tmp 4)), (.int (.tmp 6))])) (.forallInt (.imp (.not (.lt (.tmp 3) (.var ⟨34, "n"⟩))) (.eq (.tmp 8) (.tmp 3))) (.forallInt (.imp (.not (.lt (.tmp 3) (.var ⟨34, "n"⟩))) (.eq (.tmp 9) (.tmp 4))) (.forallInt (.and (.imp (.lt (.tmp 3) (.var ⟨34, "n"⟩)) (.eq (.tmp 10) (.tmp 6))) (.imp (.not (.lt (.tmp 3) (.var ⟨34, "n"⟩))) (.eq (.tmp 10) (.tmp 9)))) (.forallStore (.and (.imp (.lt (.tmp 3) (.var ⟨34, "n"⟩)) (.seq (.tmp 11) (.tmp 7))) (.imp (.not (.lt (.tmp 3) (.var ⟨34, "n"⟩))) (.seq (.tmp 11) (.tmp 2)))) (.appS 10 [(.tmp 2), (.tmp 11)] [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4)), (.int (.tmp 10))])))))))))))))) (.and (.appS 9 [.init] [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 10 [.init, (.tmp 3)] [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop40_link⟩, ⟨by decide, _, rfl, rfl, loop49_link⟩, trivial⟩)
    (fun _ _ ⟨result₅₇, hres, h⟩ => .intro n₃₄ (.intro result₅₇ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((∀ t2 : Store, True → (∀ t3 : Int, True → (∀ t4 : Int, True → ((loop40_sspec.pre (t2) [(Value.int n₃₄), (Value.int t3), (Value.int t4)]) → (∀ t5 : Int, ((t3 < n₃₄) → (t5 = (0 : Int))) → (((t3 < n₃₄) → (∀ t6 : Store, True → (∀ t7 : Int, True → (∀ t8 : Int, True → ((loop49_sspec.pre (t6) [(Value.int n₃₄), (Value.int t3), (Value.int t7), (Value.int t8)]) → (∀ t9 : Int, ((t7 < (10 : Int)) → (t9 = (t8 + (1 : Int)))) → (((t7 < (10 : Int)) → (((-2147483648 : Int) ≤ t9) ∧ (t9 ≤ (2147483647 : Int)))) ∧ (∀ t10 : Int, ((t7 < (10 : Int)) → (t10 = t9)) → (∀ t11 : Int, ((t7 < (10 : Int)) → (t11 = (t7 + (1 : Int)))) → (((t7 < (10 : Int)) → (((-2147483648 : Int) ≤ t11) ∧ (t11 ≤ (2147483647 : Int)))) ∧ (∀ t12 : Int, ((t7 < (10 : Int)) → (t12 = t11)) → (((t7 < (10 : Int)) → (loop49_sspec.pre (t6) [(Value.int n₃₄), (Value.int t3), (Value.int t12), (Value.int t10)])) ∧ (∀ t13 : Int, True → (∀ t14 : Store, ((t7 < (10 : Int)) → (loop49_sspec.post (t6) (t14) [(Value.int n₃₄), (Value.int t3), (Value.int t12), (Value.int t10), (Value.int t13)])) → (∀ t15 : Int, ((¬ (t7 < (10 : Int))) → (t15 = t7)) → (∀ t16 : Int, ((¬ (t7 < (10 : Int))) → (t16 = t8)) → (∀ t17 : Int, ((¬ (t7 < (10 : Int))) → (t17 = (t3 + (1 : Int)))) → (((¬ (t7 < (10 : Int))) → (((-2147483648 : Int) ≤ t17) ∧ (t17 ≤ (2147483647 : Int)))) ∧ (∀ t18 : Int, ((¬ (t7 < (10 : Int))) → (t18 = t17)) → (((¬ (t7 < (10 : Int))) → (loop40_sspec.pre (t6) [(Value.int n₃₄), (Value.int t18), (Value.int t16)])) ∧ (∀ t19 : Int, True → (∀ t20 : Store, ((¬ (t7 < (10 : Int))) → (loop40_sspec.post (t6) (t20) [(Value.int n₃₄), (Value.int t18), (Value.int t16), (Value.int t19)])) → (∀ t21 : Int, (((t7 < (10 : Int)) → (t21 = t13)) ∧ ((¬ (t7 < (10 : Int))) → (t21 = t19))) → (∀ t22 : Store, (((t7 < (10 : Int)) → (t22 = t14)) ∧ ((¬ (t7 < (10 : Int))) → (t22 = t20))) → (loop49_sspec.post (t6) (t22) [(Value.int n₃₄), (Value.int t3), (Value.int t7), (Value.int t8), (Value.int t21)]))))))))))))))))))))))))) ∧ (((t3 < n₃₄) → (loop49_sspec.pre (t2) [(Value.int n₃₄), (Value.int t3), (Value.int t5), (Value.int t4)])) ∧ (∀ t6 : Int, True → (∀ t7 : Store, ((t3 < n₃₄) → (loop49_sspec.post (t2) (t7) [(Value.int n₃₄), (Value.int t3), (Value.int t5), (Value.int t4), (Value.int t6)])) → (∀ t8 : Int, ((¬ (t3 < n₃₄)) → (t8 = t3)) → (∀ t9 : Int, ((¬ (t3 < n₃₄)) → (t9 = t4)) → (∀ t10 : Int, (((t3 < n₃₄) → (t10 = t6)) ∧ ((¬ (t3 < n₃₄)) → (t10 = t9))) → (∀ t11 : Store, (((t3 < n₃₄) → (t11 = t7)) ∧ ((¬ (t3 < n₃₄)) → (t11 = t2))) → (loop40_sspec.post (t2) (t11) [(Value.int n₃₄), (Value.int t3), (Value.int t4), (Value.int t10)])))))))))))))) ∧ ((loop40_sspec.pre (μ) [(Value.int n₃₄), (Value.int t1), (Value.int t0)]) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (loop40_sspec.post (μ) (t3) [(Value.int n₃₄), (Value.int t1), (Value.int t0), (Value.int t2)]) → (∃ (result₅₇ : Int), (Value.int t2) = .int result₅₇ ∧ (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop40_sspec, loop49_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₅₆_correct : tens₅₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) down₃₂_body) tens₅₆_body) (by simp)

/-- The contract of `steps`. -/
def steps₆₆_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₅₈ : Int), arg0 = .int n₅₈ ∧ (isSInt32 n₅₈)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅₈ : Int) (result : Int), arg0 = .int n₅₈ ∧ res = .int result ∧ (isSInt32 result)
      | _, _, _, _ => False }

/-- `let steps n = ...`, without a contract: it gets the empty contract. Its proof
    says that `steps` doesn't fail on integers. -/
def steps₆₆_fn : RecFun where
  name := ⟨66, "steps"⟩
  recursive := false
  x := ⟨58, "n"⟩
  body := (.letin ⟨59, "i"⟩ (.int 0) (.letrec ⟨62, "%loop"⟩ ⟨63, "i"⟩ (.ite (.ite (.binop .lt (.var ⟨63, "i"⟩) (.var ⟨58, "n"⟩)) (.binop .lt (.var ⟨63, "i"⟩) (.int 100)) (.bool false)) (.letin ⟨65, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨63, "i"⟩) (.int 1)) (.letin ⟨64, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨62, "%loop"⟩) (.var ⟨65, "i"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨60, "i"⟩ (.var ⟨63, "i"⟩) (.var ⟨60, "i"⟩)))) (.app (.var ⟨62, "%loop"⟩) (.var ⟨59, "i"⟩))))
  ρ := [(⟨56, "tens"⟩, tens₅₆_fn.clos), (⟨32, "down"⟩, down₃₂_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := steps₆₆_spec

/-- The result of `steps` is an integer. -/
theorem steps₆₆_gives : steps₆₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [steps₆₆_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `steps`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop62_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨62, "%loop"⟩ [⟨58, "n"⟩]

/-- `loop62_sspec` says what the contract of the loop says. -/
theorem loop62_link :
    (Vc.LocalSpec.store loop62_sspec).LocalLink loopContracts ⟨62, "%loop"⟩ [⟨58, "n"⟩] [.int] .int := by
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
theorem steps₆₆_body : steps₆₆_fn.BodyOk loopContracts [steps₆₆_fn, tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₅₈, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨58, "n"⟩] [] [] []
    (fun (result_v : Value) (μ' : Store) => ∃ (result : Int), result_v = .int result ∧ (isSInt32 result))
    [(⟨66, "steps"⟩, none), (⟨56, "tens"⟩, none), (⟨32, "down"⟩, none), (⟨23, "twice"⟩, none), (⟨8, "count"⟩, none)] [.value, .value, .value, .value, .value] [.store loop62_sspec] [(⟨62, "%loop"⟩, ⟨5, [⟨58, "n"⟩], [.int], true, .int⟩)] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.and (.forallStore .tt (.forallInt .tt (.imp (.appS 11 [(.tmp 1)] [(.int (.var ⟨58, "n"⟩)), (.int (.tmp 2))]) (.forallInt (.imp (.and (.lt (.tmp 2) (.var ⟨58, "n"⟩)) (.lt (.tmp 2) (.lit 100))) (.eq (.tmp 3) (.add (.tmp 2) (.lit 1)))) (.and (.imp (.and (.lt (.tmp 2) (.var ⟨58, "n"⟩)) (.lt (.tmp 2) (.lit 100))) (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647)))) (.forallInt (.imp (.and (.lt (.tmp 2) (.var ⟨58, "n"⟩)) (.lt (.tmp 2) (.lit 100))) (.eq (.tmp 4) (.tmp 3))) (.and (.imp (.and (.lt (.tmp 2) (.var ⟨58, "n"⟩)) (.lt (.tmp 2) (.lit 100))) (.appS 11 [(.tmp 1)] [(.int (.var ⟨58, "n"⟩)), (.int (.tmp 4))])) (.forallInt .tt (.forallStore (.imp (.and (.lt (.tmp 2) (.var ⟨58, "n"⟩)) (.lt (.tmp 2) (.lit 100))) (.appS 12 [(.tmp 1), (.tmp 6)] [(.int (.var ⟨58, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 5))])) (.forallInt (.imp (.not (.and (.lt (.tmp 2) (.var ⟨58, "n"⟩)) (.lt (.tmp 2) (.lit 100)))) (.eq (.tmp 7) (.tmp 2))) (.forallInt (.and (.imp (.and (.lt (.tmp 2) (.var ⟨58, "n"⟩)) (.lt (.tmp 2) (.lit 100))) (.eq (.tmp 8) (.tmp 5))) (.imp (.not (.and (.lt (.tmp 2) (.var ⟨58, "n"⟩)) (.lt (.tmp 2) (.lit 100)))) (.eq (.tmp 8) (.tmp 7)))) (.forallStore (.and (.imp (.and (.lt (.tmp 2) (.var ⟨58, "n"⟩)) (.lt (.tmp 2) (.lit 100))) (.seq (.tmp 9) (.tmp 6))) (.imp (.not (.and (.lt (.tmp 2) (.var ⟨58, "n"⟩)) (.lt (.tmp 2) (.lit 100)))) (.seq (.tmp 9) (.tmp 1)))) (.appS 12 [(.tmp 1), (.tmp 9)] [(.int (.var ⟨58, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 8))]))))))))))))) (.and (.appS 11 [.init] [(.int (.var ⟨58, "n"⟩)), (.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 12 [.init, (.tmp 2)] [(.int (.var ⟨58, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))]) (.appS 0 [(.tmp 2)] [(.int (.tmp 1))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop62_link⟩, trivial⟩)
    (fun _ _ ⟨result, hres, h⟩ => .intro n₅₈ (.intro result (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → ((∀ t1 : Store, True → (∀ t2 : Int, True → ((loop62_sspec.pre (t1) [(Value.int n₅₈), (Value.int t2)]) → (∀ t3 : Int, (((t2 < n₅₈) ∧ (t2 < (100 : Int))) → (t3 = (t2 + (1 : Int)))) → ((((t2 < n₅₈) ∧ (t2 < (100 : Int))) → (((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int)))) ∧ (∀ t4 : Int, (((t2 < n₅₈) ∧ (t2 < (100 : Int))) → (t4 = t3)) → ((((t2 < n₅₈) ∧ (t2 < (100 : Int))) → (loop62_sspec.pre (t1) [(Value.int n₅₈), (Value.int t4)])) ∧ (∀ t5 : Int, True → (∀ t6 : Store, (((t2 < n₅₈) ∧ (t2 < (100 : Int))) → (loop62_sspec.post (t1) (t6) [(Value.int n₅₈), (Value.int t4), (Value.int t5)])) → (∀ t7 : Int, ((¬ ((t2 < n₅₈) ∧ (t2 < (100 : Int)))) → (t7 = t2)) → (∀ t8 : Int, ((((t2 < n₅₈) ∧ (t2 < (100 : Int))) → (t8 = t5)) ∧ ((¬ ((t2 < n₅₈) ∧ (t2 < (100 : Int)))) → (t8 = t7))) → (∀ t9 : Store, ((((t2 < n₅₈) ∧ (t2 < (100 : Int))) → (t9 = t6)) ∧ ((¬ ((t2 < n₅₈) ∧ (t2 < (100 : Int)))) → (t9 = t1))) → (loop62_sspec.post (t1) (t9) [(Value.int n₅₈), (Value.int t2), (Value.int t8)]))))))))))))) ∧ ((loop62_sspec.pre (μ) [(Value.int n₅₈), (Value.int t0)]) ∧ (∀ t1 : Int, True → (∀ t2 : Store, (loop62_sspec.post (μ) (t2) [(Value.int n₅₈), (Value.int t0), (Value.int t1)]) → (∃ (result : Int), (Value.int t1) = .int result ∧ (isSInt32 result))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop62_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `steps` meets its contract: every call of `steps` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem steps₆₆_correct : steps₆₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [steps₆₆_fn, tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) down₃₂_body) tens₅₆_body) steps₆₆_body) (by simp)

/-- The contract on the store of a loop of a top-level expression, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop77_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨77, "%loop"⟩ []

/-- `loop77_sspec` says what the contract of the loop says. -/
theorem loop77_link :
    (Vc.LocalSpec.store loop77_sspec).LocalLink loopContracts ⟨77, "%loop"⟩ [] [.int, .int] .int := by
  refine Vc.StoreSpec.ofContract_link rfl (fun _ _ _ => rfl) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0, arg1] =>
      obtain ⟨_, _, harg0, harg1, _⟩ := h
      exact ⟨⟨_, harg0⟩, ⟨_, harg1⟩, trivial⟩
    | [] | [_] | _ :: _ :: _ :: _ => exact h.elim
  · intro _ vs μ v μ' h
    simp only [Vc.ResKind.Fits] at h ⊢
    grind


/-- The proof obligation of the top-level expression `(let _ = (steps 7) in (let s = 0 in (let k = 0 in (let rec %loop k = (fun s -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop k) s))) else (let %call = () in (let k = k in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop k) s)))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [steps₆₆_fn, tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn] (.letin ⟨67, "_"⟩ (.app (.var ⟨66, "steps"⟩) (.int 7)) (.letin ⟨68, "s"⟩ (.int 0) (.letin ⟨69, "k"⟩ (.int 0) (.letrec ⟨77, "%loop"⟩ ⟨78, "k"⟩ (.lam ⟨79, "s"⟩ (.ite (.binop .lt (.var ⟨78, "k"⟩) (.int 5)) (.letin ⟨81, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨79, "s"⟩) (.int 3)) (.letin ⟨80, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨83, "k"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨78, "k"⟩) (.int 1)) (.letin ⟨82, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨77, "%loop"⟩) (.var ⟨83, "k"⟩)) (.var ⟨81, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨70, "k"⟩ (.var ⟨78, "k"⟩) (.letin ⟨71, "s"⟩ (.var ⟨79, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨23, "twice"⟩) (.int 4))) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨32, "down"⟩) (.int 5))) (.letin ⟨73, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨56, "tens"⟩) (.int 2))) (.letin ⟨74, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨71, "s"⟩)) (.letin ⟨75, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (.app (.app (.var ⟨77, "%loop"⟩) (.var ⟨69, "k"⟩)) (.var ⟨68, "s"⟩)))))) (fun _ _ => True) [(⟨66, "steps"⟩, steps₆₆_fn.clos), (⟨56, "tens"⟩, tens₅₆_fn.clos), (⟨32, "down"⟩, down₃₂_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨66, "steps"⟩, some 1), (⟨56, "tens"⟩, some 1), (⟨32, "down"⟩, some 1), (⟨23, "twice"⟩, some 1), (⟨8, "count"⟩, some 1)] [.int, .int, .int, .int, .int] [.store loop77_sspec] [(⟨77, "%loop"⟩, ⟨5, [], [.int, .int], true, .int⟩)]
    (.and (.appS 1 [.init] [(.int (.lit 7))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 7)), (.int (.tmp 0))]) (.forallInt (.eq (.tmp 2) (.tmp 0)) (.forallInt (.eq (.tmp 3) (.lit 0)) (.forallInt (.eq (.tmp 4) (.lit 0)) (.and (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 11 [(.tmp 5)] [(.int (.tmp 6)), (.int (.tmp 7))]) (.forallInt (.imp (.lt (.tmp 6) (.lit 5)) (.eq (.tmp 8) (.add (.tmp 7) (.lit 3)))) (.and (.imp (.lt (.tmp 6) (.lit 5)) (.and (.le (.lit (-2147483648)) (.tmp 8)) (.le (.tmp 8) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 6) (.lit 5)) (.eq (.tmp 9) (.tmp 8))) (.forallInt (.imp (.lt (.tmp 6) (.lit 5)) (.eq (.tmp 10) (.add (.tmp 6) (.lit 1)))) (.and (.imp (.lt (.tmp 6) (.lit 5)) (.and (.le (.lit (-2147483648)) (.tmp 10)) (.le (.tmp 10) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 6) (.lit 5)) (.eq (.tmp 11) (.tmp 10))) (.and (.imp (.lt (.tmp 6) (.lit 5)) (.appS 11 [(.tmp 5)] [(.int (.tmp 11)), (.int (.tmp 9))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 6) (.lit 5)) (.appS 12 [(.tmp 5), (.tmp 13)] [(.int (.tmp 11)), (.int (.tmp 9)), (.int (.tmp 12))])) (.forallInt (.imp (.not (.lt (.tmp 6) (.lit 5))) (.eq (.tmp 14) (.tmp 6))) (.forallInt (.imp (.not (.lt (.tmp 6) (.lit 5))) (.eq (.tmp 15) (.tmp 7))) (.and (.imp (.not (.lt (.tmp 6) (.lit 5))) (.appS 9 [(.tmp 5)] [(.int (.lit 3))])) (.forallInt .tt (.forallStore (.imp (.not (.lt (.tmp 6) (.lit 5))) (.appS 10 [(.tmp 5), (.tmp 17)] [(.int (.lit 3)), (.int (.tmp 16))])) (.and (.imp (.not (.lt (.tmp 6) (.lit 5))) (.appS 7 [(.tmp 17)] [(.int (.lit 4))])) (.forallInt .tt (.forallStore (.imp (.not (.lt (.tmp 6) (.lit 5))) (.appS 8 [(.tmp 17), (.tmp 19)] [(.int (.lit 4)), (.int (.tmp 18))])) (.forallInt (.imp (.not (.lt (.tmp 6) (.lit 5))) (.eq (.tmp 20) (.add (.tmp 16) (.tmp 18)))) (.and (.imp (.not (.lt (.tmp 6) (.lit 5))) (.and (.le (.lit (-2147483648)) (.tmp 20)) (.le (.tmp 20) (.lit 2147483647)))) (.and (.imp (.not (.lt (.tmp 6) (.lit 5))) (.appS 5 [(.tmp 19)] [(.int (.lit 5))])) (.forallInt .tt (.forallStore (.imp (.not (.lt (.tmp 6) (.lit 5))) (.appS 6 [(.tmp 19), (.tmp 22)] [(.int (.lit 5)), (.int (.tmp 21))])) (.forallInt (.imp (.not (.lt (.tmp 6) (.lit 5))) (.eq (.tmp 23) (.add (.tmp 20) (.tmp 21)))) (.and (.imp (.not (.lt (.tmp 6) (.lit 5))) (.and (.le (.lit (-2147483648)) (.tmp 23)) (.le (.tmp 23) (.lit 2147483647)))) (.and (.imp (.not (.lt (.tmp 6) (.lit 5))) (.appS 3 [(.tmp 22)] [(.int (.lit 2))])) (.forallInt .tt (.forallStore (.imp (.not (.lt (.tmp 6) (.lit 5))) (.appS 4 [(.tmp 22), (.tmp 25)] [(.int (.lit 2)), (.int (.tmp 24))])) (.forallInt (.imp (.not (.lt (.tmp 6) (.lit 5))) (.eq (.tmp 26) (.add (.tmp 23) (.tmp 24)))) (.and (.imp (.not (.lt (.tmp 6) (.lit 5))) (.and (.le (.lit (-2147483648)) (.tmp 26)) (.le (.tmp 26) (.lit 2147483647)))) (.forallInt (.imp (.not (.lt (.tmp 6) (.lit 5))) (.eq (.tmp 27) (.add (.tmp 26) (.tmp 15)))) (.and (.imp (.not (.lt (.tmp 6) (.lit 5))) (.and (.le (.lit (-2147483648)) (.tmp 27)) (.le (.tmp 27) (.lit 2147483647)))) (.forallInt (.and (.imp (.lt (.tmp 6) (.lit 5)) (.eq (.tmp 28) (.tmp 12))) (.imp (.not (.lt (.tmp 6) (.lit 5))) (.eq (.tmp 28) (.tmp 27)))) (.forallStore (.and (.imp (.lt (.tmp 6) (.lit 5)) (.seq (.tmp 29) (.tmp 13))) (.imp (.not (.lt (.tmp 6) (.lit 5))) (.seq (.tmp 29) (.tmp 25)))) (.appS 12 [(.tmp 5), (.tmp 29)] [(.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 28))])))))))))))))))))))))))))))))))))))))) (.and (.appS 11 [(.tmp 1)] [(.int (.tmp 4)), (.int (.tmp 3))]) (.forallInt .tt (.forallStore (.appS 12 [(.tmp 1), (.tmp 6)] [(.int (.tmp 4)), (.int (.tmp 3)), (.int (.tmp 5))]) (.appS 0 [(.tmp 6)] [])))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨steps₆₆_gives, tens₅₆_gives, down₃₂_gives, twice₂₃_gives, count₈_gives, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop77_link⟩, trivial⟩) (fun _ _ _ => trivial)
  kernel_show ((steps₆₆_spec.pre [(Value.int (7 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (steps₆₆_spec.post [(Value.int (7 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → (∀ t3 : Int, (t3 = (0 : Int)) → (∀ t4 : Int, (t4 = (0 : Int)) → ((∀ t5 : Store, True → (∀ t6 : Int, True → (∀ t7 : Int, True → ((loop77_sspec.pre (t5) [(Value.int t6), (Value.int t7)]) → (∀ t8 : Int, ((t6 < (5 : Int)) → (t8 = (t7 + (3 : Int)))) → (((t6 < (5 : Int)) → (((-2147483648 : Int) ≤ t8) ∧ (t8 ≤ (2147483647 : Int)))) ∧ (∀ t9 : Int, ((t6 < (5 : Int)) → (t9 = t8)) → (∀ t10 : Int, ((t6 < (5 : Int)) → (t10 = (t6 + (1 : Int)))) → (((t6 < (5 : Int)) → (((-2147483648 : Int) ≤ t10) ∧ (t10 ≤ (2147483647 : Int)))) ∧ (∀ t11 : Int, ((t6 < (5 : Int)) → (t11 = t10)) → (((t6 < (5 : Int)) → (loop77_sspec.pre (t5) [(Value.int t11), (Value.int t9)])) ∧ (∀ t12 : Int, True → (∀ t13 : Store, ((t6 < (5 : Int)) → (loop77_sspec.post (t5) (t13) [(Value.int t11), (Value.int t9), (Value.int t12)])) → (∀ t14 : Int, ((¬ (t6 < (5 : Int))) → (t14 = t6)) → (∀ t15 : Int, ((¬ (t6 < (5 : Int))) → (t15 = t7)) → (((¬ (t6 < (5 : Int))) → (count₈_spec.pre [(Value.int (3 : Int))] (t5))) ∧ (∀ t16 : Int, True → (∀ t17 : Store, ((¬ (t6 < (5 : Int))) → (count₈_spec.post [(Value.int (3 : Int))] (t5) (Value.int t16) (t17))) → (((¬ (t6 < (5 : Int))) → (twice₂₃_spec.pre [(Value.int (4 : Int))] (t17))) ∧ (∀ t18 : Int, True → (∀ t19 : Store, ((¬ (t6 < (5 : Int))) → (twice₂₃_spec.post [(Value.int (4 : Int))] (t17) (Value.int t18) (t19))) → (∀ t20 : Int, ((¬ (t6 < (5 : Int))) → (t20 = (t16 + t18))) → (((¬ (t6 < (5 : Int))) → (((-2147483648 : Int) ≤ t20) ∧ (t20 ≤ (2147483647 : Int)))) ∧ (((¬ (t6 < (5 : Int))) → (down₃₂_spec.pre [(Value.int (5 : Int))] (t19))) ∧ (∀ t21 : Int, True → (∀ t22 : Store, ((¬ (t6 < (5 : Int))) → (down₃₂_spec.post [(Value.int (5 : Int))] (t19) (Value.int t21) (t22))) → (∀ t23 : Int, ((¬ (t6 < (5 : Int))) → (t23 = (t20 + t21))) → (((¬ (t6 < (5 : Int))) → (((-2147483648 : Int) ≤ t23) ∧ (t23 ≤ (2147483647 : Int)))) ∧ (((¬ (t6 < (5 : Int))) → (tens₅₆_spec.pre [(Value.int (2 : Int))] (t22))) ∧ (∀ t24 : Int, True → (∀ t25 : Store, ((¬ (t6 < (5 : Int))) → (tens₅₆_spec.post [(Value.int (2 : Int))] (t22) (Value.int t24) (t25))) → (∀ t26 : Int, ((¬ (t6 < (5 : Int))) → (t26 = (t23 + t24))) → (((¬ (t6 < (5 : Int))) → (((-2147483648 : Int) ≤ t26) ∧ (t26 ≤ (2147483647 : Int)))) ∧ (∀ t27 : Int, ((¬ (t6 < (5 : Int))) → (t27 = (t26 + t15))) → (((¬ (t6 < (5 : Int))) → (((-2147483648 : Int) ≤ t27) ∧ (t27 ≤ (2147483647 : Int)))) ∧ (∀ t28 : Int, (((t6 < (5 : Int)) → (t28 = t12)) ∧ ((¬ (t6 < (5 : Int))) → (t28 = t27))) → (∀ t29 : Store, (((t6 < (5 : Int)) → (t29 = t13)) ∧ ((¬ (t6 < (5 : Int))) → (t29 = t25))) → (loop77_sspec.post (t5) (t29) [(Value.int t6), (Value.int t7), (Value.int t28)])))))))))))))))))))))))))))))))))))))) ∧ ((loop77_sspec.pre (t1) [(Value.int t4), (Value.int t3)]) ∧ (∀ t5 : Int, True → (∀ t6 : Store, (loop77_sspec.post (t1) (t6) [(Value.int t4), (Value.int t3), (Value.int t5)]) → True))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop77_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, steps₆₆_spec, tens₅₆_spec, down₃₂_spec, twice₂₃_spec, count₈_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (steps 7) in (let s = 0 in (let k = 0 in (let rec %loop k = (fun s -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop k) s))) else (let %call = () in (let k = k in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop k) s)))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨67, "_"⟩ (.app (.var ⟨66, "steps"⟩) (.int 7)) (.letin ⟨68, "s"⟩ (.int 0) (.letin ⟨69, "k"⟩ (.int 0) (.letrec ⟨77, "%loop"⟩ ⟨78, "k"⟩ (.lam ⟨79, "s"⟩ (.ite (.binop .lt (.var ⟨78, "k"⟩) (.int 5)) (.letin ⟨81, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨79, "s"⟩) (.int 3)) (.letin ⟨80, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨83, "k"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨78, "k"⟩) (.int 1)) (.letin ⟨82, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨77, "%loop"⟩) (.var ⟨83, "k"⟩)) (.var ⟨81, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨70, "k"⟩ (.var ⟨78, "k"⟩) (.letin ⟨71, "s"⟩ (.var ⟨79, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨23, "twice"⟩) (.int 4))) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨32, "down"⟩) (.int 5))) (.letin ⟨73, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨56, "tens"⟩) (.int 2))) (.letin ⟨74, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨71, "s"⟩)) (.letin ⟨75, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (.app (.app (.var ⟨77, "%loop"⟩) (.var ⟨69, "k"⟩)) (.var ⟨68, "s"⟩)))))) (fun _ _ => True) [(⟨66, "steps"⟩, steps₆₆_fn.clos), (⟨56, "tens"⟩, tens₅₆_fn.clos), (⟨32, "down"⟩, down₃₂_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [steps₆₆_fn, tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) down₃₂_body) tens₅₆_body) steps₆₆_body) (top1_wp μ)
