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
        | [arg0], _ => ∃ (c₅_0 : Int) (c₅_1 : Int) (n₀ : Int), arg0 = .record [.int c₅_0, .int c₅_1] ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ isSInt32 c₅_0 ∧ isSInt32 c₅_1 ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ ((0 ≤ c₅_0) ∧ (c₅_0 ≤ n₀)) ∧ (c₅_1 = (2 * c₅_0))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₀ : Int) (result₁₁ : Int), ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ res = .int result₁₁ ∧ (isSInt32 result₁₁) ∧ (result₁₁ = (2 * n₀)) }
  | _ => none

/-- The contract of `twice`. -/
def twice₁₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) (result₁₁ : Int), arg0 = .int n₀ ∧ res = .int result₁₁ ∧ (isSInt32 result₁₁) ∧ (result₁₁ = (2 * n₀))
      | _, _, _, _ => False }

/-- `let twice n = ...`, with its contract. -/
def twice₁₀_fn : RecFun where
  name := ⟨10, "twice"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "c"⟩ (.record [(.int 0), (.int 0)]) (.letrec ⟨4, "%loop"⟩ ⟨5, "c"⟩ (.ite (.binop .lt (.field (.var ⟨5, "c"⟩) 0) (.var ⟨0, "n"⟩)) (.letin ⟨7, "c"⟩ (.setField (.var ⟨5, "c"⟩) 1 (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨5, "c"⟩) 1) (.int 2)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨9, "c"⟩ (.setField (.var ⟨7, "c"⟩) 0 (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨7, "c"⟩) 0) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨9, "c"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨2, "c"⟩ (.var ⟨5, "c"⟩) (.field (.var ⟨2, "c"⟩) 1)))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨1, "c"⟩))))
  ρ := []
  spec := twice₁₀_spec

/-- The result of `twice` is an integer. -/
theorem twice₁₀_gives : twice₁₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [twice₁₀_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `twice`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop4_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨4, "%loop"⟩ [⟨0, "n"⟩]

/-- `loop4_sspec` says what the contract of the loop says. -/
theorem loop4_link :
    loop4_sspec.LocalLink loopContracts ⟨4, "%loop"⟩ [⟨0, "n"⟩] [.val] .int := by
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
theorem twice₁₀_body : twice₁₀_fn.BodyOk loopContracts [twice₁₀_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "n"⟩] [] [] []
    (fun (result₁₁_v : Value) (μ' : Store) => ∃ (result₁₁ : Int), result₁₁_v = .int result₁₁ ∧ (isSInt32 result₁₁) ∧ (result₁₁ = (2 * n₀)))
    [(⟨10, "twice"⟩, none)] [.value] [loop4_sspec] [(⟨4, "%loop"⟩, ⟨1, [⟨0, "n"⟩], [.val], .int⟩)] true
    (.forallVal (.vgives (.record (.cons (.int (.lit 0)) (.cons (.int (.lit 0)) .nil))) (.tmp 0)) (.and (.forallStore .tt (.forallVal .tt (.imp (.appS 3 [(.tmp 1)] [(.int (.var ⟨0, "n"⟩)), (.tmp 2)]) (.and (.vok (.field 0 (.tmp 2))) (.forallVal (.vgives (.field 0 (.tmp 2)) (.tmp 3)) (.and (.isInt (.tmp 3)) (.forallInt (.veq (.tmp 3) (.int (.tmp 4))) (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.vok (.field 1 (.tmp 2)))) (.forallVal (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.vgives (.field 1 (.tmp 2)) (.tmp 5))) (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.isInt (.tmp 5))) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.veq (.tmp 5) (.int (.tmp 6)))) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.eq (.tmp 7) (.add (.tmp 6) (.lit 2)))) (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647)))) (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.vok (.setField 1 (.tmp 2) (.int (.tmp 7))))) (.forallVal (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.vgives (.setField 1 (.tmp 2) (.int (.tmp 7))) (.tmp 8))) (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.vok (.field 0 (.tmp 8)))) (.forallVal (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.vgives (.field 0 (.tmp 8)) (.tmp 9))) (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.isInt (.tmp 9))) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.veq (.tmp 9) (.int (.tmp 10)))) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.eq (.tmp 11) (.add (.tmp 10) (.lit 1)))) (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 11)) (.le (.tmp 11) (.lit 2147483647)))) (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.vok (.setField 0 (.tmp 8) (.int (.tmp 11))))) (.forallVal (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.vgives (.setField 0 (.tmp 8) (.int (.tmp 11))) (.tmp 12))) (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.appS 3 [(.tmp 1)] [(.int (.var ⟨0, "n"⟩)), (.tmp 12)])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.appS 4 [(.tmp 1), (.tmp 14)] [(.int (.var ⟨0, "n"⟩)), (.tmp 12), (.int (.tmp 13))])) (.and (.imp (.not (.lt (.tmp 4) (.var ⟨0, "n"⟩))) (.vok (.field 1 (.tmp 2)))) (.forallVal (.imp (.not (.lt (.tmp 4) (.var ⟨0, "n"⟩))) (.vgives (.field 1 (.tmp 2)) (.tmp 15))) (.and (.imp (.not (.lt (.tmp 4) (.var ⟨0, "n"⟩))) (.isInt (.tmp 15))) (.forallInt (.imp (.not (.lt (.tmp 4) (.var ⟨0, "n"⟩))) (.veq (.tmp 15) (.int (.tmp 16)))) (.forallInt (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.eq (.tmp 17) (.tmp 13))) (.imp (.not (.lt (.tmp 4) (.var ⟨0, "n"⟩))) (.eq (.tmp 17) (.tmp 16)))) (.forallStore (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.seq (.tmp 18) (.tmp 14))) (.imp (.not (.lt (.tmp 4) (.var ⟨0, "n"⟩))) (.seq (.tmp 18) (.tmp 1)))) (.appS 4 [(.tmp 1), (.tmp 18)] [(.int (.var ⟨0, "n"⟩)), (.tmp 2), (.int (.tmp 17))]))))))))))))))))))))))))))))))))) (.and (.appS 3 [.init] [(.int (.var ⟨0, "n"⟩)), (.tmp 0)]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 2)] [(.int (.var ⟨0, "n"⟩)), (.tmp 0), (.int (.tmp 1))]) (.appS 0 [(.tmp 2)] [(.int (.tmp 1))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop4_link⟩, trivial⟩)
    (fun _ _ ⟨result₁₁, hres, h⟩ => .intro n₀ (.intro result₁₁ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (0 : Int)) Value.nil))))) = .ok t0) → ((∀ t1 : Store, True → (∀ t2 : Value, True → ((loop4_sspec.pre (t1) [(Value.int n₀), t2]) → ((Outcome.isOk (fieldV t2 0) = true) ∧ (∀ t3 : Value, ((fieldV t2 0) = .ok t3) → ((Value.isInt t3 = true) ∧ (∀ t4 : Int, (t3 = (Value.int t4)) → (((t4 < n₀) → (Outcome.isOk (fieldV t2 1) = true)) ∧ (∀ t5 : Value, ((t4 < n₀) → ((fieldV t2 1) = .ok t5)) → (((t4 < n₀) → (Value.isInt t5 = true)) ∧ (∀ t6 : Int, ((t4 < n₀) → (t5 = (Value.int t6))) → (∀ t7 : Int, ((t4 < n₀) → (t7 = (t6 + (2 : Int)))) → (((t4 < n₀) → (((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int)))) ∧ (((t4 < n₀) → (Outcome.isOk (setFieldV t2 1 (Value.int t7)) = true)) ∧ (∀ t8 : Value, ((t4 < n₀) → ((setFieldV t2 1 (Value.int t7)) = .ok t8)) → (((t4 < n₀) → (Outcome.isOk (fieldV t8 0) = true)) ∧ (∀ t9 : Value, ((t4 < n₀) → ((fieldV t8 0) = .ok t9)) → (((t4 < n₀) → (Value.isInt t9 = true)) ∧ (∀ t10 : Int, ((t4 < n₀) → (t9 = (Value.int t10))) → (∀ t11 : Int, ((t4 < n₀) → (t11 = (t10 + (1 : Int)))) → (((t4 < n₀) → (((-2147483648 : Int) ≤ t11) ∧ (t11 ≤ (2147483647 : Int)))) ∧ (((t4 < n₀) → (Outcome.isOk (setFieldV t8 0 (Value.int t11)) = true)) ∧ (∀ t12 : Value, ((t4 < n₀) → ((setFieldV t8 0 (Value.int t11)) = .ok t12)) → (((t4 < n₀) → (loop4_sspec.pre (t1) [(Value.int n₀), t12])) ∧ (∀ t13 : Int, True → (∀ t14 : Store, ((t4 < n₀) → (loop4_sspec.post (t1) (t14) [(Value.int n₀), t12, (Value.int t13)])) → (((¬ (t4 < n₀)) → (Outcome.isOk (fieldV t2 1) = true)) ∧ (∀ t15 : Value, ((¬ (t4 < n₀)) → ((fieldV t2 1) = .ok t15)) → (((¬ (t4 < n₀)) → (Value.isInt t15 = true)) ∧ (∀ t16 : Int, ((¬ (t4 < n₀)) → (t15 = (Value.int t16))) → (∀ t17 : Int, (((t4 < n₀) → (t17 = t13)) ∧ ((¬ (t4 < n₀)) → (t17 = t16))) → (∀ t18 : Store, (((t4 < n₀) → (t18 = t14)) ∧ ((¬ (t4 < n₀)) → (t18 = t1))) → (loop4_sspec.post (t1) (t18) [(Value.int n₀), t2, (Value.int t17)]))))))))))))))))))))))))))))))))) ∧ ((loop4_sspec.pre (μ) [(Value.int n₀), t0]) ∧ (∀ t1 : Int, True → (∀ t2 : Store, (loop4_sspec.post (μ) (t2) [(Value.int n₀), t0, (Value.int t1)]) → (∃ (result₁₁ : Int), (Value.int t1) = .int result₁₁ ∧ (isSInt32 result₁₁) ∧ (result₁₁ = (2 * n₀)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop4_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₀_correct : twice₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₀_fn]) (.cons .nil twice₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(twice 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₀_fn] (.app (.var ⟨10, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨10, "twice"⟩, twice₁₀_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨10, "twice"⟩, some 1)] [.int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 5))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 5)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨twice₁₀_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((twice₁₀_spec.pre [(Value.int (5 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (twice₁₀_spec.post [(Value.int (5 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, twice₁₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(twice 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨10, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨10, "twice"⟩, twice₁₀_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₀_fn]) (.cons .nil twice₁₀_body) (top1_wp μ)
