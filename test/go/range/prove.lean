import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 5 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ («%i₆» : Int) (s₇ : Int) (n₀ : Int), arg0 = .int «%i₆» ∧ arg1 = .int s₇ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 «%i₆») ∧ (isSInt32 s₇) ∧ (((0 ≤ «%i₆») ∧ («%i₆» ≤ n₀)) ∧ (s₇ = (2 * «%i₆»)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₀ : Int) («%result₁₄» : Int), ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ res = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») ∧ («%result₁₄» = (2 * n₀)) }
  | _ => none

/-- The contract of `twice`. -/
def twice₁₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) («%result₁₄» : Int), arg0 = .int n₀ ∧ res = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») ∧ («%result₁₄» = (2 * n₀))
      | _, _, _, _ => False }

/-- `let twice n = ...`, with its contract. -/
def twice₁₃_fn : RecFun where
  name := ⟨13, "twice"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "%n"⟩ (.var ⟨0, "n"⟩) (.letrec ⟨5, "%loop"⟩ ⟨6, "%i"⟩ (.lam ⟨7, "s"⟩ (.ite (.binop .lt (.var ⟨6, "%i"⟩) (.var ⟨2, "%n"⟩)) (.letin ⟨8, "i"⟩ (.var ⟨6, "%i"⟩) (.letin ⟨10, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨7, "s"⟩) (.int 2)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨12, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "i"⟩) (.int 100)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨5, "%loop"⟩) (.binop .add (.var ⟨6, "%i"⟩) (.int 1))) (.var ⟨10, "s"⟩))))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨3, "s"⟩ (.var ⟨7, "s"⟩) (.var ⟨3, "s"⟩))))) (.app (.app (.var ⟨5, "%loop"⟩) (.int 0)) (.var ⟨1, "s"⟩)))))
  ρ := []
  spec := twice₁₃_spec

/-- The result of `twice` is an integer. -/
theorem twice₁₃_gives : twice₁₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [twice₁₃_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `twice`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop5_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨5, "%loop"⟩ [⟨0, "n"⟩]

/-- `loop5_sspec` says what the contract of the loop says. -/
theorem loop5_link :
    (Vc.LocalSpec.store loop5_sspec).LocalLink loopContracts ⟨5, "%loop"⟩ [⟨0, "n"⟩] [.int, .int] .int := by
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
theorem twice₁₃_body : twice₁₃_fn.BodyOk loopContracts [twice₁₃_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "n"⟩] [] [] []
    (fun («%result₁₄_v» : Value) (μ' : Store) => ∃ («%result₁₄» : Int), «%result₁₄_v» = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») ∧ («%result₁₄» = (2 * n₀)))
    [(⟨13, "twice"⟩, none)] [.value] [.store loop5_sspec] [(⟨5, "%loop"⟩, ⟨1, [⟨0, "n"⟩], [.int, .int], true, .int⟩)] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.var ⟨0, "n"⟩)) (.and (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 3 [(.tmp 2)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))]) (.forallInt (.imp (.lt (.tmp 3) (.tmp 1)) (.eq (.tmp 5) (.tmp 3))) (.forallInt (.imp (.lt (.tmp 3) (.tmp 1)) (.eq (.tmp 6) (.add (.tmp 4) (.lit 2)))) (.and (.imp (.lt (.tmp 3) (.tmp 1)) (.and (.le (.lit (-2147483648)) (.tmp 6)) (.le (.tmp 6) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 3) (.tmp 1)) (.eq (.tmp 7) (.tmp 6))) (.forallInt (.imp (.lt (.tmp 3) (.tmp 1)) (.eq (.tmp 8) (.add (.tmp 5) (.lit 100)))) (.and (.imp (.lt (.tmp 3) (.tmp 1)) (.and (.le (.lit (-2147483648)) (.tmp 8)) (.le (.tmp 8) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 3) (.tmp 1)) (.eq (.tmp 9) (.tmp 8))) (.and (.imp (.lt (.tmp 3) (.tmp 1)) (.appS 3 [(.tmp 2)] [(.int (.var ⟨0, "n"⟩)), (.int (.add (.tmp 3) (.lit 1))), (.int (.tmp 7))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 3) (.tmp 1)) (.appS 4 [(.tmp 2), (.tmp 11)] [(.int (.var ⟨0, "n"⟩)), (.int (.add (.tmp 3) (.lit 1))), (.int (.tmp 7)), (.int (.tmp 10))])) (.forallInt (.imp (.not (.lt (.tmp 3) (.tmp 1))) (.eq (.tmp 12) (.tmp 4))) (.forallInt (.and (.imp (.lt (.tmp 3) (.tmp 1)) (.eq (.tmp 13) (.tmp 10))) (.imp (.not (.lt (.tmp 3) (.tmp 1))) (.eq (.tmp 13) (.tmp 12)))) (.forallStore (.and (.imp (.lt (.tmp 3) (.tmp 1)) (.seq (.tmp 14) (.tmp 11))) (.imp (.not (.lt (.tmp 3) (.tmp 1))) (.seq (.tmp 14) (.tmp 2)))) (.appS 4 [(.tmp 2), (.tmp 14)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4)), (.int (.tmp 13))])))))))))))))))))) (.and (.appS 3 [.init] [(.int (.var ⟨0, "n"⟩)), (.int (.lit 0)), (.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 3)] [(.int (.var ⟨0, "n"⟩)), (.int (.lit 0)), (.int (.tmp 0)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop5_link⟩, trivial⟩)
    (fun _ _ ⟨«%result₁₄», hres, h⟩ => .intro n₀ (.intro «%result₁₄» (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = n₀) → ((∀ t2 : Store, True → (∀ t3 : Int, True → (∀ t4 : Int, True → ((loop5_sspec.pre (t2) [(Value.int n₀), (Value.int t3), (Value.int t4)]) → (∀ t5 : Int, ((t3 < t1) → (t5 = t3)) → (∀ t6 : Int, ((t3 < t1) → (t6 = (t4 + (2 : Int)))) → (((t3 < t1) → (((-2147483648 : Int) ≤ t6) ∧ (t6 ≤ (2147483647 : Int)))) ∧ (∀ t7 : Int, ((t3 < t1) → (t7 = t6)) → (∀ t8 : Int, ((t3 < t1) → (t8 = (t5 + (100 : Int)))) → (((t3 < t1) → (((-2147483648 : Int) ≤ t8) ∧ (t8 ≤ (2147483647 : Int)))) ∧ (∀ t9 : Int, ((t3 < t1) → (t9 = t8)) → (((t3 < t1) → (loop5_sspec.pre (t2) [(Value.int n₀), (Value.int (t3 + (1 : Int))), (Value.int t7)])) ∧ (∀ t10 : Int, True → (∀ t11 : Store, ((t3 < t1) → (loop5_sspec.post (t2) (t11) [(Value.int n₀), (Value.int (t3 + (1 : Int))), (Value.int t7), (Value.int t10)])) → (∀ t12 : Int, ((¬ (t3 < t1)) → (t12 = t4)) → (∀ t13 : Int, (((t3 < t1) → (t13 = t10)) ∧ ((¬ (t3 < t1)) → (t13 = t12))) → (∀ t14 : Store, (((t3 < t1) → (t14 = t11)) ∧ ((¬ (t3 < t1)) → (t14 = t2))) → (loop5_sspec.post (t2) (t14) [(Value.int n₀), (Value.int t3), (Value.int t4), (Value.int t13)])))))))))))))))))) ∧ ((loop5_sspec.pre (μ) [(Value.int n₀), (Value.int (0 : Int)), (Value.int t0)]) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (loop5_sspec.post (μ) (t3) [(Value.int n₀), (Value.int (0 : Int)), (Value.int t0), (Value.int t2)]) → (∃ («%result₁₄» : Int), (Value.int t2) = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») ∧ («%result₁₄» = (2 * n₀))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop5_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₃_correct : twice₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₃_fn]) (.cons .nil twice₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(twice 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₃_fn] (.app (.var ⟨13, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨13, "twice"⟩, twice₁₃_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨13, "twice"⟩, some 1)] [.int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 5))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 5)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨twice₁₃_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((twice₁₃_spec.pre [(Value.int (5 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (twice₁₃_spec.post [(Value.int (5 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, twice₁₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(twice 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨13, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨13, "twice"⟩, twice₁₃_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₃_fn]) (.cons .nil twice₁₃_body) (top1_wp μ)
