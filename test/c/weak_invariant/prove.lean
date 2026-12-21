import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 6 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₇ : Int) (s₈ : Int) (n₀ : Int), arg0 = .int i₇ ∧ arg1 = .int s₈ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 i₇) ∧ (isSInt32 s₈) ∧ ((0 ≤ i₇) ∧ (i₇ ≤ n₀))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₀ : Int) (result₁₄ : Int), ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ res = .int result₁₄ ∧ (isSInt32 result₁₄) ∧ (result₁₄ = (2 * n₀)) }
  | _ => none

/-- The contract of `twice`. -/
def twice₁₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) (result₁₄ : Int), arg0 = .int n₀ ∧ res = .int result₁₄ ∧ (isSInt32 result₁₄) ∧ (result₁₄ = (2 * n₀))
      | _, _, _, _ => False }

/-- `let twice n = ...`, with its contract. -/
def twice₁₃_fn : RecFun where
  name := ⟨13, "twice"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "i"⟩ (.int 0) (.letrec ⟨6, "%loop"⟩ ⟨7, "i"⟩ (.lam ⟨8, "s"⟩ (.ite (.binop .lt (.var ⟨7, "i"⟩) (.var ⟨0, "n"⟩)) (.letin ⟨10, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "s"⟩) (.int 2)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨12, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨7, "i"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨6, "%loop"⟩) (.var ⟨12, "i"⟩)) (.var ⟨10, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨3, "i"⟩ (.var ⟨7, "i"⟩) (.letin ⟨4, "s"⟩ (.var ⟨8, "s"⟩) (.var ⟨4, "s"⟩)))))) (.app (.app (.var ⟨6, "%loop"⟩) (.var ⟨2, "i"⟩)) (.var ⟨1, "s"⟩)))))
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
def loop6_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨6, "%loop"⟩ [⟨0, "n"⟩]

/-- `loop6_sspec` says what the contract of the loop says. -/
theorem loop6_link :
    (Vc.LocalSpec.store loop6_sspec).LocalLink loopContracts ⟨6, "%loop"⟩ [⟨0, "n"⟩] [.int, .int] .int := by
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
    (fun (result₁₄_v : Value) (μ' : Store) => ∃ (result₁₄ : Int), result₁₄_v = .int result₁₄ ∧ (isSInt32 result₁₄) ∧ (result₁₄ = (2 * n₀)))
    [(⟨13, "twice"⟩, none)] [.value] [.store loop6_sspec] [(⟨6, "%loop"⟩, ⟨1, [⟨0, "n"⟩], [.int, .int], true, .int⟩)] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.and (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 3 [(.tmp 2)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))]) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.eq (.tmp 5) (.add (.tmp 4) (.lit 2)))) (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 5)) (.le (.tmp 5) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.eq (.tmp 6) (.tmp 5))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.eq (.tmp 7) (.add (.tmp 3) (.lit 1)))) (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.eq (.tmp 8) (.tmp 7))) (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.appS 3 [(.tmp 2)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 8)), (.int (.tmp 6))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.appS 4 [(.tmp 2), (.tmp 10)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 8)), (.int (.tmp 6)), (.int (.tmp 9))])) (.forallInt (.imp (.not (.lt (.tmp 3) (.var ⟨0, "n"⟩))) (.eq (.tmp 11) (.tmp 3))) (.forallInt (.imp (.not (.lt (.tmp 3) (.var ⟨0, "n"⟩))) (.eq (.tmp 12) (.tmp 4))) (.forallInt (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.eq (.tmp 13) (.tmp 9))) (.imp (.not (.lt (.tmp 3) (.var ⟨0, "n"⟩))) (.eq (.tmp 13) (.tmp 12)))) (.forallStore (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.seq (.tmp 14) (.tmp 10))) (.imp (.not (.lt (.tmp 3) (.var ⟨0, "n"⟩))) (.seq (.tmp 14) (.tmp 2)))) (.appS 4 [(.tmp 2), (.tmp 14)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4)), (.int (.tmp 13))])))))))))))))))))) (.and (.appS 3 [.init] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 3)] [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop6_link⟩, trivial⟩)
    (fun _ _ ⟨result₁₄, hres, h⟩ => .intro n₀ (.intro result₁₄ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((∀ t2 : Store, True → (∀ t3 : Int, True → (∀ t4 : Int, True → ((loop6_sspec.pre (t2) [(Value.int n₀), (Value.int t3), (Value.int t4)]) → (∀ t5 : Int, ((t3 < n₀) → (t5 = (t4 + (2 : Int)))) → (((t3 < n₀) → (((-2147483648 : Int) ≤ t5) ∧ (t5 ≤ (2147483647 : Int)))) ∧ (∀ t6 : Int, ((t3 < n₀) → (t6 = t5)) → (∀ t7 : Int, ((t3 < n₀) → (t7 = (t3 + (1 : Int)))) → (((t3 < n₀) → (((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int)))) ∧ (∀ t8 : Int, ((t3 < n₀) → (t8 = t7)) → (((t3 < n₀) → (loop6_sspec.pre (t2) [(Value.int n₀), (Value.int t8), (Value.int t6)])) ∧ (∀ t9 : Int, True → (∀ t10 : Store, ((t3 < n₀) → (loop6_sspec.post (t2) (t10) [(Value.int n₀), (Value.int t8), (Value.int t6), (Value.int t9)])) → (∀ t11 : Int, ((¬ (t3 < n₀)) → (t11 = t3)) → (∀ t12 : Int, ((¬ (t3 < n₀)) → (t12 = t4)) → (∀ t13 : Int, (((t3 < n₀) → (t13 = t9)) ∧ ((¬ (t3 < n₀)) → (t13 = t12))) → (∀ t14 : Store, (((t3 < n₀) → (t14 = t10)) ∧ ((¬ (t3 < n₀)) → (t14 = t2))) → (loop6_sspec.post (t2) (t14) [(Value.int n₀), (Value.int t3), (Value.int t4), (Value.int t13)])))))))))))))))))) ∧ ((loop6_sspec.pre (μ) [(Value.int n₀), (Value.int t1), (Value.int t0)]) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (loop6_sspec.post (μ) (t3) [(Value.int n₀), (Value.int t1), (Value.int t0), (Value.int t2)]) → (∃ (result₁₄ : Int), (Value.int t2) = .int result₁₄ ∧ (isSInt32 result₁₄) ∧ (result₁₄ = (2 * n₀))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop6_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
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
