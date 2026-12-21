import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 13 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (r₁₄ : Int) (i₁₅ : Int) (n₇ : Int), arg0 = .int r₁₄ ∧ arg1 = .int i₁₅ ∧ ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 100)) ∧ (isSInt32 r₁₄) ∧ (isSInt32 i₁₅) ∧ (((0 ≤ i₁₅) ∧ (i₁₅ ≤ n₇)) ∧ (r₁₄ = (3 * i₁₅)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₇ : Int) («%result₂₁» : Int), ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ res = .int «%result₂₁» ∧ (isSInt32 «%result₂₁») ∧ («%result₂₁» = (3 * n₇)) }
  | _ => none

/-- The contract of `double`. -/
def double₅_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) («%result₆» : Int), arg0 = .int n₀ ∧ res = .int «%result₆» ∧ (isSInt32 «%result₆») ∧ («%result₆» = (2 * n₀))
      | _, _, _, _ => False }

/-- `let double n = ...`, with its contract. -/
def double₅_fn : RecFun where
  name := ⟨5, "double"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "r"⟩ (.int 0) (.letin ⟨2, "r"⟩ (.var ⟨0, "n"⟩) (.letin ⟨4, "r"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨2, "r"⟩) (.var ⟨0, "n"⟩)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨4, "r"⟩))))
  ρ := []
  spec := double₅_spec

/-- The result of `double` is an integer. -/
theorem double₅_gives : double₅_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [double₅_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₅_body : double₅_fn.BodyOk loopContracts [double₅_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "n"⟩] [] [] []
    (fun («%result₆_v» : Value) (μ' : Store) => ∃ («%result₆» : Int), «%result₆_v» = .int «%result₆» ∧ (isSInt32 «%result₆») ∧ («%result₆» = (2 * n₀)))
    [(⟨5, "double"⟩, none)] [.value] [] [] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.var ⟨0, "n"⟩)) (.forallInt (.eq (.tmp 2) (.add (.tmp 1) (.var ⟨0, "n"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.forallInt (.eq (.tmp 3) (.tmp 2)) (.appS 0 [.init] [(.int (.tmp 3))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₆», hres, h⟩ => .intro n₀ (.intro «%result₆» (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = n₀) → (∀ t2 : Int, (t2 = (t1 + n₀)) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ (∀ t3 : Int, (t3 = t2) → (∃ («%result₆» : Int), (Value.int t3) = .int «%result₆» ∧ (isSInt32 «%result₆») ∧ («%result₆» = (2 * n₀)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₅_correct : double₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [double₅_fn]) (.cons .nil double₅_body) (by simp)

/-- The contract of `triple`. -/
def triple₂₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) («%result₂₁» : Int), arg0 = .int n₇ ∧ res = .int «%result₂₁» ∧ (isSInt32 «%result₂₁») ∧ («%result₂₁» = (3 * n₇))
      | _, _, _, _ => False }

/-- `let triple n = ...`, with its contract. -/
def triple₂₀_fn : RecFun where
  name := ⟨20, "triple"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨8, "r"⟩ (.int 0) (.letin ⟨9, "i"⟩ (.int 0) (.letrec ⟨13, "%loop"⟩ ⟨14, "r"⟩ (.lam ⟨15, "i"⟩ (.ite (.binop .lt (.var ⟨15, "i"⟩) (.var ⟨7, "n"⟩)) (.letin ⟨17, "r"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨14, "r"⟩) (.int 3)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨19, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "i"⟩) (.int 1)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨13, "%loop"⟩) (.var ⟨17, "r"⟩)) (.var ⟨19, "i"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨10, "r"⟩ (.var ⟨14, "r"⟩) (.letin ⟨11, "i"⟩ (.var ⟨15, "i"⟩) (.var ⟨10, "r"⟩)))))) (.app (.app (.var ⟨13, "%loop"⟩) (.var ⟨8, "r"⟩)) (.var ⟨9, "i"⟩)))))
  ρ := [(⟨5, "double"⟩, double₅_fn.clos)]
  spec := triple₂₀_spec

/-- The result of `triple` is an integer. -/
theorem triple₂₀_gives : triple₂₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [triple₂₀_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `triple`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop13_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨13, "%loop"⟩ [⟨7, "n"⟩]

/-- `loop13_sspec` says what the contract of the loop says. -/
theorem loop13_link :
    (Vc.LocalSpec.store loop13_sspec).LocalLink loopContracts ⟨13, "%loop"⟩ [⟨7, "n"⟩] [.int, .int] .int := by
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

/-- The proof obligation of `triple`. If the proof fails, write one by hand. -/
theorem triple₂₀_body : triple₂₀_fn.BodyOk loopContracts [triple₂₀_fn, double₅_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨7, "n"⟩] [] [] []
    (fun («%result₂₁_v» : Value) (μ' : Store) => ∃ («%result₂₁» : Int), «%result₂₁_v» = .int «%result₂₁» ∧ (isSInt32 «%result₂₁») ∧ («%result₂₁» = (3 * n₇)))
    [(⟨20, "triple"⟩, none), (⟨5, "double"⟩, none)] [.value, .value] [.store loop13_sspec] [(⟨13, "%loop"⟩, ⟨2, [⟨7, "n"⟩], [.int, .int], true, .int⟩)] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.and (.forallStore .tt (.forallInt .tt (.forallInt .tt (.imp (.appS 5 [(.tmp 2)] [(.int (.var ⟨7, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))]) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.eq (.tmp 5) (.add (.tmp 3) (.lit 3)))) (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 5)) (.le (.tmp 5) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.eq (.tmp 6) (.tmp 5))) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.eq (.tmp 7) (.add (.tmp 4) (.lit 1)))) (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.eq (.tmp 8) (.tmp 7))) (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.appS 5 [(.tmp 2)] [(.int (.var ⟨7, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 8))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.appS 6 [(.tmp 2), (.tmp 10)] [(.int (.var ⟨7, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 8)), (.int (.tmp 9))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.var ⟨7, "n"⟩))) (.eq (.tmp 11) (.tmp 3))) (.forallInt (.imp (.not (.lt (.tmp 4) (.var ⟨7, "n"⟩))) (.eq (.tmp 12) (.tmp 4))) (.forallInt (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.eq (.tmp 13) (.tmp 9))) (.imp (.not (.lt (.tmp 4) (.var ⟨7, "n"⟩))) (.eq (.tmp 13) (.tmp 11)))) (.forallStore (.and (.imp (.lt (.tmp 4) (.var ⟨7, "n"⟩)) (.seq (.tmp 14) (.tmp 10))) (.imp (.not (.lt (.tmp 4) (.var ⟨7, "n"⟩))) (.seq (.tmp 14) (.tmp 2)))) (.appS 6 [(.tmp 2), (.tmp 14)] [(.int (.var ⟨7, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4)), (.int (.tmp 13))])))))))))))))))))) (.and (.appS 5 [.init] [(.int (.var ⟨7, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))]) (.forallInt .tt (.forallStore (.appS 6 [.init, (.tmp 3)] [(.int (.var ⟨7, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop13_link⟩, trivial⟩)
    (fun _ _ ⟨«%result₂₁», hres, h⟩ => .intro n₇ (.intro «%result₂₁» (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((∀ t2 : Store, True → (∀ t3 : Int, True → (∀ t4 : Int, True → ((loop13_sspec.pre (t2) [(Value.int n₇), (Value.int t3), (Value.int t4)]) → (∀ t5 : Int, ((t4 < n₇) → (t5 = (t3 + (3 : Int)))) → (((t4 < n₇) → (((-2147483648 : Int) ≤ t5) ∧ (t5 ≤ (2147483647 : Int)))) ∧ (∀ t6 : Int, ((t4 < n₇) → (t6 = t5)) → (∀ t7 : Int, ((t4 < n₇) → (t7 = (t4 + (1 : Int)))) → (((t4 < n₇) → (((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int)))) ∧ (∀ t8 : Int, ((t4 < n₇) → (t8 = t7)) → (((t4 < n₇) → (loop13_sspec.pre (t2) [(Value.int n₇), (Value.int t6), (Value.int t8)])) ∧ (∀ t9 : Int, True → (∀ t10 : Store, ((t4 < n₇) → (loop13_sspec.post (t2) (t10) [(Value.int n₇), (Value.int t6), (Value.int t8), (Value.int t9)])) → (∀ t11 : Int, ((¬ (t4 < n₇)) → (t11 = t3)) → (∀ t12 : Int, ((¬ (t4 < n₇)) → (t12 = t4)) → (∀ t13 : Int, (((t4 < n₇) → (t13 = t9)) ∧ ((¬ (t4 < n₇)) → (t13 = t11))) → (∀ t14 : Store, (((t4 < n₇) → (t14 = t10)) ∧ ((¬ (t4 < n₇)) → (t14 = t2))) → (loop13_sspec.post (t2) (t14) [(Value.int n₇), (Value.int t3), (Value.int t4), (Value.int t13)])))))))))))))))))) ∧ ((loop13_sspec.pre (μ) [(Value.int n₇), (Value.int t0), (Value.int t1)]) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (loop13_sspec.post (μ) (t3) [(Value.int n₇), (Value.int t0), (Value.int t1), (Value.int t2)]) → (∃ («%result₂₁» : Int), (Value.int t2) = .int «%result₂₁» ∧ (isSInt32 «%result₂₁») ∧ («%result₂₁» = (3 * n₇))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop13_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `triple` meets its contract: every call of `triple` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem triple₂₀_correct : triple₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [triple₂₀_fn, double₅_fn]) (.cons (.cons .nil double₅_body) triple₂₀_body) (by simp)

/-- The contract of `pick`. -/
def pick₂₅_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (b₂₂ : Bool), arg0 = .bool b₂₂ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (b₂₂ : Bool) («%result₂₆» : Int), arg0 = .bool b₂₂ ∧ res = .int «%result₂₆» ∧ (isSInt32 «%result₂₆») ∧ ((«%result₂₆» = 1) ∨ («%result₂₆» = 2))
      | _, _, _, _ => False }

/-- `let pick b = ...`, with its contract. -/
def pick₂₅_fn : RecFun where
  name := ⟨25, "pick"⟩
  recursive := false
  x := ⟨22, "b"⟩
  body := (.letin ⟨23, "r"⟩ (.int 0) (.letin ⟨24, "r"⟩ (.int 1) (.ite (.var ⟨22, "b"⟩) (.int 2) (.var ⟨24, "r"⟩))))
  ρ := [(⟨20, "triple"⟩, triple₂₀_fn.clos), (⟨5, "double"⟩, double₅_fn.clos)]
  spec := pick₂₅_spec

/-- The result of `pick` is an integer. -/
theorem pick₂₅_gives : pick₂₅_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [pick₂₅_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `pick`. If the proof fails, write one by hand. -/
theorem pick₂₅_body : pick₂₅_fn.BodyOk loopContracts [pick₂₅_fn, triple₂₀_fn, double₅_fn] := by
  intro va μ ⟨b₂₂_b, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [] [] [⟨22, "b"⟩] []
    (fun («%result₂₆_v» : Value) (μ' : Store) => ∃ («%result₂₆» : Int), «%result₂₆_v» = .int «%result₂₆» ∧ (isSInt32 «%result₂₆») ∧ ((«%result₂₆» = 1) ∨ («%result₂₆» = 2)))
    [(⟨25, "pick"⟩, none), (⟨20, "triple"⟩, none), (⟨5, "double"⟩, none)] [.value, .value, .value] [] [] true
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 1)) (.forallInt (.and (.imp (.not (.eq (.var ⟨22, "b"⟩) (.lit 0))) (.eq (.tmp 2) (.lit 2))) (.imp (.not (.not (.eq (.var ⟨22, "b"⟩) (.lit 0)))) (.eq (.tmp 2) (.tmp 1)))) (.appS 0 [.init] [(.int (.tmp 2))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₂₆», hres, h⟩ => .intro b₂₂_b (.intro «%result₂₆» (⟨rfl, hres, h⟩)))
  kernel_show (let b₂₂ : Int := (if b₂₂_b then 1 else 0); (∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (1 : Int)) → (∀ t2 : Int, (((¬ (b₂₂ = (0 : Int))) → (t2 = (2 : Int))) ∧ ((¬ (¬ (b₂₂ = (0 : Int)))) → (t2 = t1))) → (∃ («%result₂₆» : Int), (Value.int t2) = .int «%result₂₆» ∧ (isSInt32 «%result₂₆») ∧ ((«%result₂₆» = 1) ∨ («%result₂₆» = 2)))))))
  all_goals cases b₂₂_b
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `pick` meets its contract: every call of `pick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pick₂₅_correct : pick₂₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [pick₂₅_fn, triple₂₀_fn, double₅_fn]) (.cons (.cons (.cons .nil double₅_body) triple₂₀_body) pick₂₅_body) (by simp)

/-- The contract of `never`. -/
def never₂₉_spec : FunSpec := {
    pre := fun
      | [arg0], _ => arg0 = .unit ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ («%result₃₀» : Bool), arg0 = .unit ∧ res = .bool «%result₃₀» ∧ (¬ («%result₃₀» = true))
      | _, _, _, _ => False }

/-- `let never _ = ...`, with its contract. -/
def never₂₉_fn : RecFun where
  name := ⟨29, "never"⟩
  recursive := false
  x := ⟨27, "_"⟩
  body := (.letin ⟨28, "ok"⟩ (.bool false) (.var ⟨28, "ok"⟩))
  ρ := [(⟨25, "pick"⟩, pick₂₅_fn.clos), (⟨20, "triple"⟩, triple₂₀_fn.clos), (⟨5, "double"⟩, double₅_fn.clos)]
  spec := never₂₉_spec

/-- The result of `never` is a boolean. -/
theorem never₂₉_gives : never₂₉_spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [never₂₉_spec] at h
  split at h
  · obtain ⟨r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `never`. If the proof fails, write one by hand. -/
theorem never₂₉_body : never₂₉_fn.BodyOk loopContracts [never₂₉_fn, pick₂₅_fn, triple₂₀_fn, double₅_fn] := by
  intro va μ ⟨hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [] [] [] []
    (fun («%result₃₀_v» : Value) (μ' : Store) => ∃ («%result₃₀» : Bool), «%result₃₀_v» = .bool «%result₃₀» ∧ (¬ («%result₃₀» = true)))
    [(⟨29, "never"⟩, none), (⟨25, "pick"⟩, none), (⟨20, "triple"⟩, none), (⟨5, "double"⟩, none)] [.value, .value, .value, .value] [] [] false
    (.forallInt (.iff (.not (.eq (.tmp 0) (.lit 0))) .ff) (.and (.imp (.not (.eq (.tmp 0) (.lit 0))) (.appS 0 [.init] [(.bool (.lit 1))])) (.imp (.not (.not (.eq (.tmp 0) (.lit 0)))) (.appS 0 [.init] [(.bool (.lit 0))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₃₀», hres, h⟩ => .intro «%result₃₀» (⟨rfl, hres, h⟩))
  kernel_show ((∀ t0 : Int, ((¬ (t0 = (0 : Int))) ↔ False) → (((¬ (t0 = (0 : Int))) → (∃ («%result₃₀» : Bool), (Value.bool (decide ((1 : Int) ≠ 0))) = .bool «%result₃₀» ∧ (¬ («%result₃₀» = true)))) ∧ ((¬ (¬ (t0 = (0 : Int)))) → (∃ («%result₃₀» : Bool), (Value.bool (decide ((0 : Int) ≠ 0))) = .bool «%result₃₀» ∧ (¬ («%result₃₀» = true)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `never` meets its contract: every call of `never` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem never₂₉_correct : never₂₉_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [never₂₉_fn, pick₂₅_fn, triple₂₀_fn, double₅_fn]) (.cons (.cons (.cons (.cons .nil double₅_body) triple₂₀_body) pick₂₅_body) never₂₉_body) (by simp)

/-- The proof obligation of the top-level expression `(let s = (let %r = ((let %r = ((let %r = ((double 3) + (triple 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick true)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick false)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (if (never ()) then (let s = 0 in (let %call = () in (let s = s in s))) else (let %call = () in (let s = s in s))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [never₂₉_fn, pick₂₅_fn, triple₂₀_fn, double₅_fn] (.letin ⟨34, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨5, "double"⟩) (.int 3)) (.app (.var ⟨20, "triple"⟩) (.int 4))) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨25, "pick"⟩) (.bool true))) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨25, "pick"⟩) (.bool false))) (.letin ⟨33, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.ite (.app (.var ⟨29, "never"⟩) .unit) (.letin ⟨37, "s"⟩ (.int 0) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨35, "s"⟩ (.var ⟨37, "s"⟩) (.var ⟨35, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨35, "s"⟩ (.var ⟨34, "s"⟩) (.var ⟨35, "s"⟩))))) (fun _ _ => True) [(⟨29, "never"⟩, never₂₉_fn.clos), (⟨25, "pick"⟩, pick₂₅_fn.clos), (⟨20, "triple"⟩, triple₂₀_fn.clos), (⟨5, "double"⟩, double₅_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨29, "never"⟩, some 1), (⟨25, "pick"⟩, some 1), (⟨20, "triple"⟩, some 1), (⟨5, "double"⟩, some 1)] [.bool, .int, .int, .int] [] []
    (.and (.appS 7 [.init] [(.int (.lit 3))]) (.forallInt .tt (.forallStore (.appS 8 [.init, (.tmp 1)] [(.int (.lit 3)), (.int (.tmp 0))]) (.and (.appS 5 [(.tmp 1)] [(.int (.lit 4))]) (.forallInt .tt (.forallStore (.appS 6 [(.tmp 1), (.tmp 3)] [(.int (.lit 4)), (.int (.tmp 2))]) (.forallInt (.eq (.tmp 4) (.add (.tmp 0) (.tmp 2))) (.and (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647))) (.and (.appS 3 [(.tmp 3)] [(.bool (.lit 1))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 3), (.tmp 6)] [(.bool (.lit 1)), (.int (.tmp 5))]) (.forallInt (.eq (.tmp 7) (.add (.tmp 4) (.tmp 5))) (.and (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647))) (.and (.appS 3 [(.tmp 6)] [(.bool (.lit 0))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 6), (.tmp 9)] [(.bool (.lit 0)), (.int (.tmp 8))]) (.forallInt (.eq (.tmp 10) (.add (.tmp 7) (.tmp 8))) (.and (.and (.le (.lit (-2147483648)) (.tmp 10)) (.le (.tmp 10) (.lit 2147483647))) (.forallInt (.eq (.tmp 11) (.tmp 10)) (.and (.appS 1 [(.tmp 9)] [.unit]) (.forallInt .tt (.forallStore (.appS 2 [(.tmp 9), (.tmp 13)] [.unit, (.bool (.tmp 12))]) (.forallInt (.imp (.not (.eq (.tmp 12) (.lit 0))) (.eq (.tmp 14) (.lit 0))) (.forallInt (.imp (.not (.eq (.tmp 12) (.lit 0))) (.eq (.tmp 15) (.tmp 14))) (.forallInt (.imp (.not (.not (.eq (.tmp 12) (.lit 0)))) (.eq (.tmp 16) (.tmp 11))) (.forallInt (.and (.imp (.not (.eq (.tmp 12) (.lit 0))) (.eq (.tmp 17) (.tmp 15))) (.imp (.not (.not (.eq (.tmp 12) (.lit 0)))) (.eq (.tmp 17) (.tmp 16)))) (.appS 0 [(.tmp 13)] [])))))))))))))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨never₂₉_gives, pick₂₅_gives, triple₂₀_gives, double₅_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((double₅_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (double₅_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → ((triple₂₀_spec.pre [(Value.int (4 : Int))] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (triple₂₀_spec.post [(Value.int (4 : Int))] (t1) (Value.int t2) (t3)) → (∀ t4 : Int, (t4 = (t0 + t2)) → ((((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int))) ∧ ((pick₂₅_spec.pre [(Value.bool (decide ((1 : Int) ≠ 0)))] (t3)) ∧ (∀ t5 : Int, True → (∀ t6 : Store, (pick₂₅_spec.post [(Value.bool (decide ((1 : Int) ≠ 0)))] (t3) (Value.int t5) (t6)) → (∀ t7 : Int, (t7 = (t4 + t5)) → ((((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int))) ∧ ((pick₂₅_spec.pre [(Value.bool (decide ((0 : Int) ≠ 0)))] (t6)) ∧ (∀ t8 : Int, True → (∀ t9 : Store, (pick₂₅_spec.post [(Value.bool (decide ((0 : Int) ≠ 0)))] (t6) (Value.int t8) (t9)) → (∀ t10 : Int, (t10 = (t7 + t8)) → ((((-2147483648 : Int) ≤ t10) ∧ (t10 ≤ (2147483647 : Int))) ∧ (∀ t11 : Int, (t11 = t10) → ((never₂₉_spec.pre [Value.unit] (t9)) ∧ (∀ t12 : Int, True → (∀ t13 : Store, (never₂₉_spec.post [Value.unit] (t9) (Value.bool (decide (t12 ≠ 0))) (t13)) → (∀ t14 : Int, ((¬ (t12 = (0 : Int))) → (t14 = (0 : Int))) → (∀ t15 : Int, ((¬ (t12 = (0 : Int))) → (t15 = t14)) → (∀ t16 : Int, ((¬ (¬ (t12 = (0 : Int)))) → (t16 = t11)) → (∀ t17 : Int, (((¬ (t12 = (0 : Int))) → (t17 = t15)) ∧ ((¬ (¬ (t12 = (0 : Int)))) → (t17 = t16))) → True))))))))))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, never₂₉_spec, pick₂₅_spec, triple₂₀_spec, double₅_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let s = (let %r = ((let %r = ((let %r = ((double 3) + (triple 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick true)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick false)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (if (never ()) then (let s = 0 in (let %call = () in (let s = s in s))) else (let %call = () in (let s = s in s))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨34, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨5, "double"⟩) (.int 3)) (.app (.var ⟨20, "triple"⟩) (.int 4))) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨25, "pick"⟩) (.bool true))) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨25, "pick"⟩) (.bool false))) (.letin ⟨33, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.ite (.app (.var ⟨29, "never"⟩) .unit) (.letin ⟨37, "s"⟩ (.int 0) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨35, "s"⟩ (.var ⟨37, "s"⟩) (.var ⟨35, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨35, "s"⟩ (.var ⟨34, "s"⟩) (.var ⟨35, "s"⟩))))) (fun _ _ => True) [(⟨29, "never"⟩, never₂₉_fn.clos), (⟨25, "pick"⟩, pick₂₅_fn.clos), (⟨20, "triple"⟩, triple₂₀_fn.clos), (⟨5, "double"⟩, double₅_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [never₂₉_fn, pick₂₅_fn, triple₂₀_fn, double₅_fn]) (.cons (.cons (.cons (.cons .nil double₅_body) triple₂₀_body) pick₂₅_body) never₂₉_body) (top1_wp μ)
