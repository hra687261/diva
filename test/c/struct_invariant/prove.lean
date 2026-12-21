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

/-- The contract on integers and records of a loop of `twice`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop4_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₀, c₅] => ∃ (c₅_0 : Int) (c₅_1 : Int), c₅ = .record [.int c₅_0, .int c₅_1] ∧ isSInt32 c₅_0 ∧ isSInt32 c₅_1 ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ ((0 ≤ c₅_0) ∧ (c₅_0 ≤ n₀)) ∧ (c₅_1 = (2 * c₅_0))
    | _ => False
  post := fun
    | [.int n₀, _, .int result₁₁] => (isSInt32 result₁₁) ∧ (result₁₁ = (2 * n₀))
    | _ => False

/-- `loop4_ispec` says what the contract of the loop says. -/
theorem loop4_link :
    (Vc.LocalSpec.int loop4_ispec).LocalLink loopContracts ⟨4, "%loop"⟩ [⟨0, "n"⟩]
      [.val] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₀], ⟨hn₀, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop4_ispec] at h
      generalize hvs : List.map Value.int [n₀] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        obtain ⟨_, _, hr0, h⟩ := h
        exact ⟨_, _, _, hr0, hn₀, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop4_ispec] at hp
      generalize hvs : List.map Value.int [n₀] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        obtain ⟨n₀', r, hn₀', hv, h⟩ := h
        rw [hn₀] at hn₀'
        cases hn₀'
        exact ⟨r, hv, h⟩
      · exact hp.elim
    · intro vs _ h
      match vs with
      | [arg0] =>
        obtain ⟨c₅_0, c₅_1, n₀', harg0, hn₀', h⟩ := h
        rw [hn₀] at hn₀'
        cases hn₀'
        subst harg0
        exact ⟨⟨trivial, trivial⟩, _, _, rfl, h⟩
      | [] => exact h.elim
      | _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop4_ispec] at hp
      generalize hvs : List.map Value.int [n₀] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, r, hn₀, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₀_body : twice₁₀_fn.BodyOk loopContracts [twice₁₀_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "n"⟩] [] []
    (fun result₁₁ : Int => (isSInt32 result₁₁) ∧ (result₁₁ = (2 * n₀)))
    [(⟨10, "twice"⟩, none)] [none] [.int loop4_ispec] [(⟨4, "%loop"⟩, ⟨1, [⟨0, "n"⟩], [.val], false, .value⟩)]
    (.forallVal (.vgives (.record (.cons (.int (.lit 0)) (.cons (.int (.lit 0)) .nil))) (.tmp 0)) (.and (.forallVal .tt (.imp (.app 3 [(.int (.var ⟨0, "n"⟩)), (.tmp 1)]) (.and (.vok (.field 0 (.tmp 1))) (.forallVal (.vgives (.field 0 (.tmp 1)) (.tmp 2)) (.and (.isInt (.tmp 2)) (.forallInt (.veq (.tmp 2) (.int (.tmp 3))) (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.vok (.field 1 (.tmp 1)))) (.forallVal (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.vgives (.field 1 (.tmp 1)) (.tmp 4))) (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.isInt (.tmp 4))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.veq (.tmp 4) (.int (.tmp 5)))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.eq (.tmp 6) (.add (.tmp 5) (.lit 2)))) (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 6)) (.le (.tmp 6) (.lit 2147483647)))) (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.vok (.setField 1 (.tmp 1) (.int (.tmp 6))))) (.forallVal (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.vgives (.setField 1 (.tmp 1) (.int (.tmp 6))) (.tmp 7))) (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.vok (.field 0 (.tmp 7)))) (.forallVal (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.vgives (.field 0 (.tmp 7)) (.tmp 8))) (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.isInt (.tmp 8))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.veq (.tmp 8) (.int (.tmp 9)))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.eq (.tmp 10) (.add (.tmp 9) (.lit 1)))) (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 10)) (.le (.tmp 10) (.lit 2147483647)))) (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.vok (.setField 0 (.tmp 7) (.int (.tmp 10))))) (.forallVal (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.vgives (.setField 0 (.tmp 7) (.int (.tmp 10))) (.tmp 11))) (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.app 3 [(.int (.var ⟨0, "n"⟩)), (.tmp 11)])) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.app 4 [(.int (.var ⟨0, "n"⟩)), (.tmp 11), (.int (.tmp 12))])) (.and (.imp (.not (.lt (.tmp 3) (.var ⟨0, "n"⟩))) (.vok (.field 1 (.tmp 1)))) (.forallVal (.imp (.not (.lt (.tmp 3) (.var ⟨0, "n"⟩))) (.vgives (.field 1 (.tmp 1)) (.tmp 13))) (.and (.imp (.not (.lt (.tmp 3) (.var ⟨0, "n"⟩))) (.isInt (.tmp 13))) (.forallInt (.imp (.not (.lt (.tmp 3) (.var ⟨0, "n"⟩))) (.veq (.tmp 13) (.int (.tmp 14)))) (.forallInt (.and (.imp (.lt (.tmp 3) (.var ⟨0, "n"⟩)) (.eq (.tmp 15) (.tmp 12))) (.imp (.not (.lt (.tmp 3) (.var ⟨0, "n"⟩))) (.eq (.tmp 15) (.tmp 14)))) (.app 4 [(.int (.var ⟨0, "n"⟩)), (.tmp 1), (.int (.tmp 15))])))))))))))))))))))))))))))))) (.and (.app 3 [(.int (.var ⟨0, "n"⟩)), (.tmp 0)]) (.forallInt (.app 4 [(.int (.var ⟨0, "n"⟩)), (.tmp 0), (.int (.tmp 1))]) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop4_link⟩, trivial⟩)
    (fun result₁₁ _ h => .intro n₀ (.intro result₁₁ (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (0 : Int)) Value.nil))))) = .ok t0) → ((∀ t1 : Value, True → ((∃ (c₅_0 : Int) (c₅_1 : Int), t1 = .record [.int c₅_0, .int c₅_1] ∧ isSInt32 c₅_0 ∧ isSInt32 c₅_1 ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ ((0 ≤ c₅_0) ∧ (c₅_0 ≤ n₀)) ∧ (c₅_1 = (2 * c₅_0))) → ((Outcome.isOk (fieldV t1 0) = true) ∧ (∀ t2 : Value, ((fieldV t1 0) = .ok t2) → ((Value.isInt t2 = true) ∧ (∀ t3 : Int, (t2 = (Value.int t3)) → (((t3 < n₀) → (Outcome.isOk (fieldV t1 1) = true)) ∧ (∀ t4 : Value, ((t3 < n₀) → ((fieldV t1 1) = .ok t4)) → (((t3 < n₀) → (Value.isInt t4 = true)) ∧ (∀ t5 : Int, ((t3 < n₀) → (t4 = (Value.int t5))) → (∀ t6 : Int, ((t3 < n₀) → (t6 = (t5 + (2 : Int)))) → (((t3 < n₀) → (((-2147483648 : Int) ≤ t6) ∧ (t6 ≤ (2147483647 : Int)))) ∧ (((t3 < n₀) → (Outcome.isOk (setFieldV t1 1 (Value.int t6)) = true)) ∧ (∀ t7 : Value, ((t3 < n₀) → ((setFieldV t1 1 (Value.int t6)) = .ok t7)) → (((t3 < n₀) → (Outcome.isOk (fieldV t7 0) = true)) ∧ (∀ t8 : Value, ((t3 < n₀) → ((fieldV t7 0) = .ok t8)) → (((t3 < n₀) → (Value.isInt t8 = true)) ∧ (∀ t9 : Int, ((t3 < n₀) → (t8 = (Value.int t9))) → (∀ t10 : Int, ((t3 < n₀) → (t10 = (t9 + (1 : Int)))) → (((t3 < n₀) → (((-2147483648 : Int) ≤ t10) ∧ (t10 ≤ (2147483647 : Int)))) ∧ (((t3 < n₀) → (Outcome.isOk (setFieldV t7 0 (Value.int t10)) = true)) ∧ (∀ t11 : Value, ((t3 < n₀) → ((setFieldV t7 0 (Value.int t10)) = .ok t11)) → (((t3 < n₀) → (∃ (c₅_0 : Int) (c₅_1 : Int), t11 = .record [.int c₅_0, .int c₅_1] ∧ isSInt32 c₅_0 ∧ isSInt32 c₅_1 ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ ((0 ≤ c₅_0) ∧ (c₅_0 ≤ n₀)) ∧ (c₅_1 = (2 * c₅_0)))) ∧ (∀ t12 : Int, ((t3 < n₀) → ((isSInt32 t12) ∧ (t12 = (2 * n₀)))) → (((¬ (t3 < n₀)) → (Outcome.isOk (fieldV t1 1) = true)) ∧ (∀ t13 : Value, ((¬ (t3 < n₀)) → ((fieldV t1 1) = .ok t13)) → (((¬ (t3 < n₀)) → (Value.isInt t13 = true)) ∧ (∀ t14 : Int, ((¬ (t3 < n₀)) → (t13 = (Value.int t14))) → (∀ t15 : Int, (((t3 < n₀) → (t15 = t12)) ∧ ((¬ (t3 < n₀)) → (t15 = t14))) → ((isSInt32 t15) ∧ (t15 = (2 * n₀)))))))))))))))))))))))))))))))) ∧ ((∃ (c₅_0 : Int) (c₅_1 : Int), t0 = .record [.int c₅_0, .int c₅_1] ∧ isSInt32 c₅_0 ∧ isSInt32 c₅_1 ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ ((0 ≤ c₅_0) ∧ (c₅_0 ≤ n₀)) ∧ (c₅_1 = (2 * c₅_0))) ∧ (∀ t1 : Int, ((isSInt32 t1) ∧ (t1 = (2 * n₀))) → ((isSInt32 t1) ∧ (t1 = (2 * n₀))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₀_correct : twice₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₀_fn]) (.cons .nil twice₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(twice 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₀_fn] (.app (.var ⟨10, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨10, "twice"⟩, twice₁₀_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨10, "twice"⟩, some 1)] [.int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 5))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 5)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨twice₁₀_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((twice₁₀_spec.pre [(Value.int (5 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (twice₁₀_spec.post [(Value.int (5 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, twice₁₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(twice 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨10, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨10, "twice"⟩, twice₁₀_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₀_fn]) (.cons .nil twice₁₀_body) (top1_wp μ)
