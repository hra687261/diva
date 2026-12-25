import Diva.Verify.VcSound
import Diva.Verify.Tactics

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
        | [arg0, arg1], _ => ∃ (s₇ : Int) (i₈ : Int) (n₀ : Int), arg0 = .int s₇ ∧ arg1 = .int i₈ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ (0 ≤ n₀) ∧ (n₀ ≤ 1000) ∧ (isSInt32 s₇) ∧ (isSInt32 i₈) ∧ ((((0 ≤ i₈) ∧ (i₈ ≤ n₀)) ∧ (0 ≤ s₇)) ∧ (s₇ ≤ (1000 * i₈)))
        | _, _ => False
      post := fun _ μ res μ' => ∃ («%result₁₄» : Int), μ <+: μ' ∧ res = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») }
  | 21 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₂₂ : Int) (s₂₃ : Int) (n₁₅ : Int), arg0 = .int i₂₂ ∧ arg1 = .int s₂₃ ∧ ρ.lookup ⟨15, "n"⟩ = some (.int n₁₅) ∧ (isSInt32 n₁₅) ∧ (0 ≤ n₁₅) ∧ (n₁₅ ≤ 1000) ∧ (isSInt32 i₂₂) ∧ (isSInt32 s₂₃) ∧ ((1 ≤ i₂₂) ∧ ((i₂₂ ≤ (n₁₅ + 1)) ∧ ((0 ≤ s₂₃) ∧ (s₂₃ ≤ (1000 * i₂₂)))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₂₉ : Int), res = .int result₂₉ ∧ (isSInt32 result₂₉) }
  | 34 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1, arg2, arg3], _ => ∃ (s₇ : Int) (i₈ : Int) (i₂₂ : Int) (s₂₃ : Int) (n₀ : Int), arg0 = .int s₇ ∧ arg1 = .int i₈ ∧ arg2 = .int i₂₂ ∧ arg3 = .int s₂₃ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ (0 ≤ n₀) ∧ (n₀ ≤ 1000) ∧ (isSInt32 s₇) ∧ (isSInt32 i₈) ∧ (isSInt32 i₂₂) ∧ (isSInt32 s₂₃) ∧ ((s₇ = s₂₃) ∧ ((i₈ = (i₂₂ - 1)) ∧ ((1 ≤ i₂₂) ∧ ((i₂₂ ≤ (n₀ + 1)) ∧ ((0 ≤ s₂₃) ∧ (s₂₃ ≤ (1000 * i₂₂)))))))
        | _, _ => False
      post := fun _ μ res μ' => ∃ (r₃₀ : Bool), μ <+: μ' ∧ res = .bool r₃₀ ∧ (r₃₀ = true) }
  | 43 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1, arg2, arg3], _ => ∃ (s₇ : Int) (i₈ : Int) (i₂₂ : Int) (s₂₃ : Int) (n₀ : Int), arg0 = .int s₇ ∧ arg1 = .int i₈ ∧ arg2 = .int i₂₂ ∧ arg3 = .int s₂₃ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ (0 ≤ n₀) ∧ (n₀ ≤ 1000) ∧ (isSInt32 s₇) ∧ (isSInt32 i₈) ∧ (isSInt32 i₂₂) ∧ (isSInt32 s₂₃) ∧ ((s₇ = s₂₃) ∧ ((i₈ = (i₂₂ - 1)) ∧ ((1 ≤ i₂₂) ∧ ((i₂₂ ≤ (n₀ + 1)) ∧ ((0 ≤ s₂₃) ∧ (s₂₃ ≤ (1000 * i₂₂)))))))
        | _, _ => False
      post := fun _ μ _ μ' => μ <+: μ' ∧ True }
  | 45 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1, arg2, arg3], _ => ∃ (s₇ : Int) (i₈ : Int) (i₂₂ : Int) (s₂₃ : Int) (n₀ : Int), arg0 = .int s₇ ∧ arg1 = .int i₈ ∧ arg2 = .int i₂₂ ∧ arg3 = .int s₂₃ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ (0 ≤ n₀) ∧ (n₀ ≤ 1000) ∧ (isSInt32 s₇) ∧ (isSInt32 i₈) ∧ (isSInt32 i₂₂) ∧ (isSInt32 s₂₃) ∧ ((s₇ = s₂₃) ∧ ((i₈ = (i₂₂ - 1)) ∧ ((1 ≤ i₂₂) ∧ ((i₂₂ ≤ (n₀ + 1)) ∧ ((0 ≤ s₂₃) ∧ (s₂₃ ≤ (1000 * i₂₂)))))))
        | _, _ => False
      post := fun _ μ _ μ' => μ <+: μ' ∧ True }
  | 47 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1, arg2, arg3], _ => ∃ (s₇ : Int) (i₈ : Int) (i₂₂ : Int) (s₂₃ : Int) (n₀ : Int), arg0 = .int s₇ ∧ arg1 = .int i₈ ∧ arg2 = .int i₂₂ ∧ arg3 = .int s₂₃ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ (0 ≤ n₀) ∧ (n₀ ≤ 1000) ∧ (isSInt32 s₇) ∧ (isSInt32 i₈) ∧ (isSInt32 i₂₂) ∧ (isSInt32 s₂₃) ∧ ((s₇ = s₂₃) ∧ ((i₈ = (i₂₂ - 1)) ∧ ((1 ≤ i₂₂) ∧ ((i₂₂ ≤ (n₀ + 1)) ∧ ((0 ≤ s₂₃) ∧ (s₂₃ ≤ (1000 * i₂₂)))))))
        | _, _ => False
      post := fun _ μ _ μ' => μ <+: μ' ∧ True }
  | _ => none

/-- The contract of `sum`. -/
def sum₁₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (n₀ : Int) («%result₁₄» : Int), μ <+: μ' ∧ arg0 = .int n₀ ∧ res = .int «%result₁₄» ∧ (isSInt32 «%result₁₄»)
      | _, _, _, _ => False }

/-- `let sum n = ...`, with its contract. -/
def sum₁₃_fn : RecFun where
  name := ⟨13, "sum"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "i"⟩ (.int 0) (.letrec ⟨6, "%loop"⟩ ⟨7, "s"⟩ (.lam ⟨8, "i"⟩ (.ite (.binop .lt (.var ⟨8, "i"⟩) (.var ⟨0, "n"⟩)) (.letin ⟨10, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "i"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨12, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨7, "s"⟩) (.var ⟨10, "i"⟩)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨6, "%loop"⟩) (.var ⟨12, "s"⟩)) (.var ⟨10, "i"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨3, "s"⟩ (.var ⟨7, "s"⟩) (.letin ⟨4, "i"⟩ (.var ⟨8, "i"⟩) (.var ⟨3, "s"⟩)))))) (.app (.app (.var ⟨6, "%loop"⟩) (.var ⟨1, "s"⟩)) (.var ⟨2, "i"⟩)))))
  ρ := []
  spec := sum₁₃_spec

/-- The result of `sum` is an integer. -/
theorem sum₁₃_gives : sum₁₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sum₁₃_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `sum`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop6_sspec : FunSpec := Vc.ofContract loopContracts ⟨6, "%loop"⟩ [⟨0, "n"⟩]

/-- `loop6_sspec` says what the contract of the loop says. -/
theorem loop6_link :
    Vc.LocalLink loop6_sspec loopContracts ⟨6, "%loop"⟩ [⟨0, "n"⟩] [.int, .int] .int := by
  refine Vc.ofContract_link rfl (fun E os h => by
    match os, h with
    | [o0], ⟨ho0, _⟩ =>
      simp only [ho0, List.zip, List.zipWith, List.lookup, Var.mk_beq_mk]
      rfl
    | [], h | _ :: _ :: _, h =>
      exact absurd (Vc.Lookups.length h) (by simp)) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0, arg1] =>
      obtain ⟨_, _, _, harg0, harg1, _⟩ := h
      exact ⟨⟨_, harg0⟩, ⟨_, harg1⟩, trivial⟩
    | [] | [_] | _ :: _ :: _ :: _ => exact h.elim
  · intro _ vs μ v μ' h
    simp only [Formula.SlotKind.Fits] at h ⊢
    grind

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₁₃_body : sum₁₃_fn.BodyOk loopContracts [sum₁₃_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨0, "n"⟩, .int)] []
    (fun («%result₁₄_v» : Value) (μ' : Store) => ∃ («%result₁₄» : Int), «%result₁₄_v» = .int «%result₁₄» ∧ μ <+: μ' ∧ (isSInt32 «%result₁₄»))
    [(⟨13, "sum"⟩, none)] [(⟨6, "%loop"⟩, loop6_sspec)] [(⟨6, "%loop"⟩, ⟨[⟨0, "n"⟩], [.int, .int], .int⟩)] true
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.forall_ .int (.eq (.tmp 1) (.lit 0)) (.and (.forall_ .store .tt (.forall_ .int .tt (.forall_ .int .tt (.imp (.pre ⟨6, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))] (.tmp 2)) (.forall_ .int (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.eq (.tmp 5) (.add (.tmp 4) (.lit 1)))) (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 5)) (.le (.tmp 5) (.lit 2147483647)))) (.forall_ .int (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.eq (.tmp 6) (.tmp 5))) (.forall_ .int (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.eq (.tmp 7) (.add (.tmp 3) (.tmp 6)))) (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647)))) (.forall_ .int (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.eq (.tmp 8) (.tmp 7))) (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.pre ⟨6, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 8)), (.int (.tmp 6))] (.tmp 2))) (.forall_ .int .tt (.forall_ .store (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.postOf ⟨6, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 8)), (.int (.tmp 6))] (.tmp 2) (.int (.tmp 9)) (.tmp 10))) (.forall_ .int (.imp (.not (.lt (.tmp 4) (.var ⟨0, "n"⟩))) (.eq (.tmp 11) (.tmp 3))) (.forall_ .int (.imp (.not (.lt (.tmp 4) (.var ⟨0, "n"⟩))) (.eq (.tmp 12) (.tmp 4))) (.forall_ .int (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.eq (.tmp 13) (.tmp 9))) (.imp (.not (.lt (.tmp 4) (.var ⟨0, "n"⟩))) (.eq (.tmp 13) (.tmp 11)))) (.forall_ .store (.and (.imp (.lt (.tmp 4) (.var ⟨0, "n"⟩)) (.seq (.tmp 14) (.tmp 10))) (.imp (.not (.lt (.tmp 4) (.var ⟨0, "n"⟩))) (.seq (.tmp 14) (.tmp 2)))) (.postOf ⟨6, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))] (.tmp 2) (.int (.tmp 13)) (.tmp 14))))))))))))))))))) (.and (.pre ⟨6, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨6, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))] .init (.int (.tmp 2)) (.tmp 3)) (.post (.tmp 3) [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop6_link⟩, trivial⟩)
    (fun _ _ ⟨«%result₁₄», hres, hf0, h⟩ => .intro n₀ (.intro «%result₁₄» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((∀ t2 : Store, True → (∀ t3 : Int, True → (∀ t4 : Int, True → ((loop6_sspec.pre [(Value.int n₀), (Value.int t3), (Value.int t4)] (t2)) → (∀ t5 : Int, ((t4 < n₀) → (t5 = (t4 + (1 : Int)))) → (((t4 < n₀) → (((-2147483648 : Int) ≤ t5) ∧ (t5 ≤ (2147483647 : Int)))) ∧ (∀ t6 : Int, ((t4 < n₀) → (t6 = t5)) → (∀ t7 : Int, ((t4 < n₀) → (t7 = (t3 + t6))) → (((t4 < n₀) → (((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int)))) ∧ (∀ t8 : Int, ((t4 < n₀) → (t8 = t7)) → (((t4 < n₀) → (loop6_sspec.pre [(Value.int n₀), (Value.int t8), (Value.int t6)] (t2))) ∧ (∀ t9 : Int, True → (∀ t10 : Store, ((t4 < n₀) → (loop6_sspec.post [(Value.int n₀), (Value.int t8), (Value.int t6)] (t2) (Value.int t9) (t10))) → (∀ t11 : Int, ((¬ (t4 < n₀)) → (t11 = t3)) → (∀ t12 : Int, ((¬ (t4 < n₀)) → (t12 = t4)) → (∀ t13 : Int, (((t4 < n₀) → (t13 = t9)) ∧ ((¬ (t4 < n₀)) → (t13 = t11))) → (∀ t14 : Store, (((t4 < n₀) → (t14 = t10)) ∧ ((¬ (t4 < n₀)) → (t14 = t2))) → (loop6_sspec.post [(Value.int n₀), (Value.int t3), (Value.int t4)] (t2) (Value.int t13) (t14))))))))))))))))))) ∧ ((loop6_sspec.pre [(Value.int n₀), (Value.int t0), (Value.int t1)] (μ)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (loop6_sspec.post [(Value.int n₀), (Value.int t0), (Value.int t1)] (μ) (Value.int t2) (t3)) → (∃ («%result₁₄» : Int), (Value.int t2) = .int «%result₁₄» ∧ μ <+: t3 ∧ (isSInt32 «%result₁₄»)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop6_sspec, Vc.ofContract, Vc.splitEnv, loopContracts, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Int.reduceBEq, Bool.false_and, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₁₃_correct : sum₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum₁₃_fn]) (.cons .nil sum₁₃_body) (by simp)

/-- The contract of `sum`. -/
def sum₂₈_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₅ : Int), arg0 = .int n₁₅ ∧ (isSInt32 n₁₅) ∧ ((0 ≤ n₁₅) ∧ (n₁₅ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₅ : Int) (result₂₉ : Int), arg0 = .int n₁₅ ∧ res = .int result₂₉ ∧ (isSInt32 result₂₉)
      | _, _, _, _ => False }

/-- `let sum n = ...`, with its contract. -/
def sum₂₈_fn : RecFun where
  name := ⟨28, "sum"⟩
  recursive := false
  x := ⟨15, "n"⟩
  body := (.letin ⟨16, "s"⟩ (.int 0) (.letin ⟨17, "i"⟩ (.int 1) (.letrec ⟨21, "%loop"⟩ ⟨22, "i"⟩ (.lam ⟨23, "s"⟩ (.ite (.binop .le (.var ⟨22, "i"⟩) (.var ⟨15, "n"⟩)) (.letin ⟨25, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨23, "s"⟩) (.var ⟨22, "i"⟩)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨27, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨22, "i"⟩) (.int 1)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨21, "%loop"⟩) (.var ⟨27, "i"⟩)) (.var ⟨25, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨18, "i"⟩ (.var ⟨22, "i"⟩) (.letin ⟨19, "s"⟩ (.var ⟨23, "s"⟩) (.var ⟨19, "s"⟩)))))) (.app (.app (.var ⟨21, "%loop"⟩) (.var ⟨17, "i"⟩)) (.var ⟨16, "s"⟩)))))
  ρ := [(⟨13, "sum"⟩, sum₁₃_fn.clos)]
  spec := sum₂₈_spec

/-- The result of `sum` is an integer. -/
theorem sum₂₈_gives : sum₂₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sum₂₈_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `sum`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop21_sspec : FunSpec := Vc.ofContract loopContracts ⟨21, "%loop"⟩ [⟨15, "n"⟩]

/-- `loop21_sspec` says what the contract of the loop says. -/
theorem loop21_link :
    Vc.LocalLink loop21_sspec loopContracts ⟨21, "%loop"⟩ [⟨15, "n"⟩] [.int, .int] .int := by
  refine Vc.ofContract_link rfl (fun E os h => by
    match os, h with
    | [o0], ⟨ho0, _⟩ =>
      simp only [ho0, List.zip, List.zipWith, List.lookup, Var.mk_beq_mk]
      rfl
    | [], h | _ :: _ :: _, h =>
      exact absurd (Vc.Lookups.length h) (by simp)) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0, arg1] =>
      obtain ⟨_, _, _, harg0, harg1, _⟩ := h
      exact ⟨⟨_, harg0⟩, ⟨_, harg1⟩, trivial⟩
    | [] | [_] | _ :: _ :: _ :: _ => exact h.elim
  · intro _ vs μ v μ' h
    simp only [Formula.SlotKind.Fits] at h ⊢
    grind

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₂₈_body : sum₂₈_fn.BodyOk loopContracts [sum₂₈_fn, sum₁₃_fn] := by
  intro va μ ⟨n₁₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨15, "n"⟩, .int)] []
    (fun (result₂₉_v : Value) (μ' : Store) => ∃ (result₂₉ : Int), result₂₉_v = .int result₂₉ ∧ (isSInt32 result₂₉))
    [(⟨28, "sum"⟩, none), (⟨13, "sum"⟩, none)] [(⟨21, "%loop"⟩, loop21_sspec)] [(⟨21, "%loop"⟩, ⟨[⟨15, "n"⟩], [.int, .int], .int⟩)] true
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.forall_ .int (.eq (.tmp 1) (.lit 1)) (.and (.forall_ .store .tt (.forall_ .int .tt (.forall_ .int .tt (.imp (.pre ⟨21, "%loop"⟩ [(.int (.var ⟨15, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))] (.tmp 2)) (.forall_ .int (.imp (.le (.tmp 3) (.var ⟨15, "n"⟩)) (.eq (.tmp 5) (.add (.tmp 4) (.tmp 3)))) (.and (.imp (.le (.tmp 3) (.var ⟨15, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 5)) (.le (.tmp 5) (.lit 2147483647)))) (.forall_ .int (.imp (.le (.tmp 3) (.var ⟨15, "n"⟩)) (.eq (.tmp 6) (.tmp 5))) (.forall_ .int (.imp (.le (.tmp 3) (.var ⟨15, "n"⟩)) (.eq (.tmp 7) (.add (.tmp 3) (.lit 1)))) (.and (.imp (.le (.tmp 3) (.var ⟨15, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647)))) (.forall_ .int (.imp (.le (.tmp 3) (.var ⟨15, "n"⟩)) (.eq (.tmp 8) (.tmp 7))) (.and (.imp (.le (.tmp 3) (.var ⟨15, "n"⟩)) (.pre ⟨21, "%loop"⟩ [(.int (.var ⟨15, "n"⟩)), (.int (.tmp 8)), (.int (.tmp 6))] (.tmp 2))) (.forall_ .int .tt (.forall_ .store (.imp (.le (.tmp 3) (.var ⟨15, "n"⟩)) (.postOf ⟨21, "%loop"⟩ [(.int (.var ⟨15, "n"⟩)), (.int (.tmp 8)), (.int (.tmp 6))] (.tmp 2) (.int (.tmp 9)) (.tmp 10))) (.forall_ .int (.imp (.not (.le (.tmp 3) (.var ⟨15, "n"⟩))) (.eq (.tmp 11) (.tmp 3))) (.forall_ .int (.imp (.not (.le (.tmp 3) (.var ⟨15, "n"⟩))) (.eq (.tmp 12) (.tmp 4))) (.forall_ .int (.and (.imp (.le (.tmp 3) (.var ⟨15, "n"⟩)) (.eq (.tmp 13) (.tmp 9))) (.imp (.not (.le (.tmp 3) (.var ⟨15, "n"⟩))) (.eq (.tmp 13) (.tmp 12)))) (.forall_ .store (.and (.imp (.le (.tmp 3) (.var ⟨15, "n"⟩)) (.seq (.tmp 14) (.tmp 10))) (.imp (.not (.le (.tmp 3) (.var ⟨15, "n"⟩))) (.seq (.tmp 14) (.tmp 2)))) (.postOf ⟨21, "%loop"⟩ [(.int (.var ⟨15, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))] (.tmp 2) (.int (.tmp 13)) (.tmp 14))))))))))))))))))) (.and (.pre ⟨21, "%loop"⟩ [(.int (.var ⟨15, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨21, "%loop"⟩ [(.int (.var ⟨15, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0))] .init (.int (.tmp 2)) (.tmp 3)) (.post (.tmp 3) [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop21_link⟩, trivial⟩)
    (fun _ _ ⟨result₂₉, hres, h⟩ => .intro n₁₅ (.intro result₂₉ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (1 : Int)) → ((∀ t2 : Store, True → (∀ t3 : Int, True → (∀ t4 : Int, True → ((loop21_sspec.pre [(Value.int n₁₅), (Value.int t3), (Value.int t4)] (t2)) → (∀ t5 : Int, ((t3 ≤ n₁₅) → (t5 = (t4 + t3))) → (((t3 ≤ n₁₅) → (((-2147483648 : Int) ≤ t5) ∧ (t5 ≤ (2147483647 : Int)))) ∧ (∀ t6 : Int, ((t3 ≤ n₁₅) → (t6 = t5)) → (∀ t7 : Int, ((t3 ≤ n₁₅) → (t7 = (t3 + (1 : Int)))) → (((t3 ≤ n₁₅) → (((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int)))) ∧ (∀ t8 : Int, ((t3 ≤ n₁₅) → (t8 = t7)) → (((t3 ≤ n₁₅) → (loop21_sspec.pre [(Value.int n₁₅), (Value.int t8), (Value.int t6)] (t2))) ∧ (∀ t9 : Int, True → (∀ t10 : Store, ((t3 ≤ n₁₅) → (loop21_sspec.post [(Value.int n₁₅), (Value.int t8), (Value.int t6)] (t2) (Value.int t9) (t10))) → (∀ t11 : Int, ((¬ (t3 ≤ n₁₅)) → (t11 = t3)) → (∀ t12 : Int, ((¬ (t3 ≤ n₁₅)) → (t12 = t4)) → (∀ t13 : Int, (((t3 ≤ n₁₅) → (t13 = t9)) ∧ ((¬ (t3 ≤ n₁₅)) → (t13 = t12))) → (∀ t14 : Store, (((t3 ≤ n₁₅) → (t14 = t10)) ∧ ((¬ (t3 ≤ n₁₅)) → (t14 = t2))) → (loop21_sspec.post [(Value.int n₁₅), (Value.int t3), (Value.int t4)] (t2) (Value.int t13) (t14))))))))))))))))))) ∧ ((loop21_sspec.pre [(Value.int n₁₅), (Value.int t1), (Value.int t0)] (μ)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (loop21_sspec.post [(Value.int n₁₅), (Value.int t1), (Value.int t0)] (μ) (Value.int t2) (t3)) → (∃ (result₂₉ : Int), (Value.int t2) = .int result₂₉ ∧ (isSInt32 result₂₉)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop21_sspec, Vc.ofContract, Vc.splitEnv, loopContracts, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Int.reduceBEq, Bool.false_and, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₂₈_correct : sum₂₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum₂₈_fn, sum₁₃_fn]) (.cons (.cons .nil sum₁₃_body) sum₂₈_body) (by simp)

/-- The contract of `sum_equiv`. -/
def sum_equiv₃₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (n₀ : Int) (r₃₀ : Bool), μ <+: μ' ∧ arg0 = .int n₀ ∧ res = .bool r₃₀ ∧ (r₃₀ = true)
      | _, _, _, _ => False }

/-- `let sum_equiv n = ...`, with its contract. -/
def sum_equiv₃₁_fn : RecFun where
  name := ⟨31, "sum_equiv"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "i"⟩ (.int 0) (.letin ⟨15, "n"⟩ (.var ⟨0, "n"⟩) (.letin ⟨16, "s"⟩ (.int 0) (.letin ⟨17, "i"⟩ (.int 1) (.letrec ⟨34, "%loop"⟩ ⟨7, "s"⟩ (.lam ⟨8, "i"⟩ (.lam ⟨22, "i"⟩ (.lam ⟨23, "s"⟩ (.ite (.binop .lt (.var ⟨8, "i"⟩) (.var ⟨0, "n"⟩)) (.ite (.binop .le (.var ⟨22, "i"⟩) (.var ⟨15, "n"⟩)) (.letin ⟨10, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "i"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨12, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨7, "s"⟩) (.var ⟨10, "i"⟩)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨35, "s"⟩ (.var ⟨12, "s"⟩) (.letin ⟨36, "i"⟩ (.var ⟨10, "i"⟩) (.letin ⟨25, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨23, "s"⟩) (.var ⟨22, "i"⟩)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨27, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨22, "i"⟩) (.int 1)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨37, "i"⟩ (.var ⟨27, "i"⟩) (.letin ⟨38, "s"⟩ (.var ⟨25, "s"⟩) (.app (.app (.app (.app (.var ⟨34, "%loop"⟩) (.var ⟨35, "s"⟩)) (.var ⟨36, "i"⟩)) (.var ⟨37, "i"⟩)) (.var ⟨38, "s"⟩)))))))))))) (.assert (.bool false))) (.ite (.binop .le (.var ⟨22, "i"⟩) (.var ⟨15, "n"⟩)) (.assert (.bool false)) (.binop .eq (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨3, "s"⟩ (.var ⟨7, "s"⟩) (.letin ⟨4, "i"⟩ (.var ⟨8, "i"⟩) (.var ⟨3, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨18, "i"⟩ (.var ⟨22, "i"⟩) (.letin ⟨19, "s"⟩ (.var ⟨23, "s"⟩) (.var ⟨19, "s"⟩)))))))))) (.app (.app (.app (.app (.var ⟨34, "%loop"⟩) (.var ⟨1, "s"⟩)) (.var ⟨2, "i"⟩)) (.var ⟨17, "i"⟩)) (.var ⟨16, "s"⟩))))))))
  ρ := [(⟨28, "sum"⟩, sum₂₈_fn.clos), (⟨13, "sum"⟩, sum₁₃_fn.clos)]
  spec := sum_equiv₃₁_spec

/-- The result of `sum_equiv` is a boolean. -/
theorem sum_equiv₃₁_gives : sum_equiv₃₁_spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [sum_equiv₃₁_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `sum_equiv`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop34_sspec : FunSpec := Vc.ofContract loopContracts ⟨34, "%loop"⟩ [⟨0, "n"⟩]

/-- `loop34_sspec` says what the contract of the loop says. -/
theorem loop34_link :
    Vc.LocalLink loop34_sspec loopContracts ⟨34, "%loop"⟩ [⟨0, "n"⟩] [.int, .int, .int, .int] .bool := by
  refine Vc.ofContract_link rfl (fun E os h => by
    match os, h with
    | [o0], ⟨ho0, _⟩ =>
      simp only [ho0, List.zip, List.zipWith, List.lookup, Var.mk_beq_mk]
      rfl
    | [], h | _ :: _ :: _, h =>
      exact absurd (Vc.Lookups.length h) (by simp)) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0, arg1, arg2, arg3] =>
      obtain ⟨_, _, _, _, _, harg0, harg1, harg2, harg3, _⟩ := h
      exact ⟨⟨_, harg0⟩, ⟨_, harg1⟩, ⟨_, harg2⟩, ⟨_, harg3⟩, trivial⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact h.elim
  · intro _ vs μ v μ' h
    simp only [Formula.SlotKind.Fits] at h ⊢
    grind

/-- The proof obligation of `sum_equiv`. If the proof fails, write one by hand. -/
theorem sum_equiv₃₁_body : sum_equiv₃₁_fn.BodyOk loopContracts [sum_equiv₃₁_fn, sum₂₈_fn, sum₁₃_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨0, "n"⟩, .int)] []
    (fun (r₃₀_v : Value) (μ' : Store) => ∃ (r₃₀ : Bool), r₃₀_v = .bool r₃₀ ∧ μ <+: μ' ∧ (r₃₀ = true))
    [(⟨31, "sum_equiv"⟩, none), (⟨28, "sum"⟩, none), (⟨13, "sum"⟩, none)] [(⟨34, "%loop"⟩, loop34_sspec)] [(⟨34, "%loop"⟩, ⟨[⟨0, "n"⟩], [.int, .int, .int, .int], .bool⟩)] false
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.forall_ .int (.eq (.tmp 1) (.lit 0)) (.forall_ .int (.eq (.tmp 2) (.var ⟨0, "n"⟩)) (.forall_ .int (.eq (.tmp 3) (.lit 0)) (.forall_ .int (.eq (.tmp 4) (.lit 1)) (.and (.forall_ .store .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.imp (.pre ⟨34, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5)) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 10) (.add (.tmp 7) (.lit 1))))) (.and (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 10)) (.le (.tmp 10) (.lit 2147483647))))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 11) (.tmp 10)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 12) (.add (.tmp 6) (.tmp 11))))) (.and (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 12)) (.le (.tmp 12) (.lit 2147483647))))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 13) (.tmp 12)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 14) (.tmp 13)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 15) (.tmp 11)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 16) (.add (.tmp 9) (.tmp 8))))) (.and (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 16)) (.le (.tmp 16) (.lit 2147483647))))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 17) (.tmp 16)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 18) (.add (.tmp 8) (.lit 1))))) (.and (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 18)) (.le (.tmp 18) (.lit 2147483647))))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 19) (.tmp 18)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 20) (.tmp 19)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 21) (.tmp 17)))) (.and (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.pre ⟨34, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 14)), (.int (.tmp 15)), (.int (.tmp 20)), (.int (.tmp 21))] (.tmp 5)))) (.forall_ .bool .tt (.forall_ .store (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.postOf ⟨34, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 14)), (.int (.tmp 15)), (.int (.tmp 20)), (.int (.tmp 21))] (.tmp 5) (.bool (.tmp 22)) (.tmp 23)))) (.and (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.not (.not (.le (.tmp 8) (.tmp 2))))) (.forall_ .store (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.and (.imp (.le (.tmp 8) (.tmp 2)) (.seq (.tmp 24) (.tmp 23))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.seq (.tmp 24) (.tmp 5))))) (.and (.imp (.not (.lt (.tmp 7) (.var ⟨0, "n"⟩))) (.not (.le (.tmp 8) (.tmp 2)))) (.forall_ .int (.imp (.not (.lt (.tmp 7) (.var ⟨0, "n"⟩))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 25) (.tmp 6)))) (.forall_ .int (.imp (.not (.lt (.tmp 7) (.var ⟨0, "n"⟩))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 26) (.tmp 7)))) (.forall_ .int (.imp (.not (.lt (.tmp 7) (.var ⟨0, "n"⟩))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 27) (.tmp 8)))) (.forall_ .int (.imp (.not (.lt (.tmp 7) (.var ⟨0, "n"⟩))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 28) (.tmp 9)))) (.forall_ .store (.and (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.seq (.tmp 29) (.tmp 24))) (.imp (.not (.lt (.tmp 7) (.var ⟨0, "n"⟩))) (.seq (.tmp 29) (.tmp 5)))) (.and (.imp (.or (.and (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.isTrue (.tmp 22))) (.and (.not (.lt (.tmp 7) (.var ⟨0, "n"⟩))) (.eq (.tmp 25) (.tmp 28)))) (.postOf ⟨34, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5) (.bool (.lit true)) (.tmp 29))) (.imp (.not (.or (.and (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.isTrue (.tmp 22))) (.and (.not (.lt (.tmp 7) (.var ⟨0, "n"⟩))) (.eq (.tmp 25) (.tmp 28))))) (.postOf ⟨34, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5) (.bool (.lit false)) (.tmp 29))))))))))))))))))))))))))))))))))))) (.and (.pre ⟨34, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1)), (.int (.tmp 4)), (.int (.tmp 3))] .init) (.forall_ .bool .tt (.forall_ .store (.postOf ⟨34, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1)), (.int (.tmp 4)), (.int (.tmp 3))] .init (.bool (.tmp 5)) (.tmp 6)) (.and (.imp (.isTrue (.tmp 5)) (.post (.tmp 6) [(.bool (.lit true))])) (.imp (.not (.isTrue (.tmp 5))) (.post (.tmp 6) [(.bool (.lit false))]))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop34_link⟩, trivial⟩)
    (fun _ _ ⟨r₃₀, hres, hf0, h⟩ => .intro n₀ (.intro r₃₀ (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → (∀ t2 : Int, (t2 = n₀) → (∀ t3 : Int, (t3 = (0 : Int)) → (∀ t4 : Int, (t4 = (1 : Int)) → ((∀ t5 : Store, True → (∀ t6 : Int, True → (∀ t7 : Int, True → (∀ t8 : Int, True → (∀ t9 : Int, True → ((loop34_sspec.pre [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5)) → (∀ t10 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t10 = (t7 + (1 : Int))))) → (((t7 < n₀) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t10) ∧ (t10 ≤ (2147483647 : Int))))) ∧ (∀ t11 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t11 = t10))) → (∀ t12 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t12 = (t6 + t11)))) → (((t7 < n₀) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t12) ∧ (t12 ≤ (2147483647 : Int))))) ∧ (∀ t13 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t13 = t12))) → (∀ t14 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t14 = t13))) → (∀ t15 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t15 = t11))) → (∀ t16 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t16 = (t9 + t8)))) → (((t7 < n₀) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t16) ∧ (t16 ≤ (2147483647 : Int))))) ∧ (∀ t17 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t17 = t16))) → (∀ t18 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t18 = (t8 + (1 : Int))))) → (((t7 < n₀) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t18) ∧ (t18 ≤ (2147483647 : Int))))) ∧ (∀ t19 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t19 = t18))) → (∀ t20 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t20 = t19))) → (∀ t21 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t21 = t17))) → (((t7 < n₀) → ((t8 ≤ t2) → (loop34_sspec.pre [(Value.int n₀), (Value.int t14), (Value.int t15), (Value.int t20), (Value.int t21)] (t5)))) ∧ (∀ t22 : Bool, True → (∀ t23 : Store, ((t7 < n₀) → ((t8 ≤ t2) → (loop34_sspec.post [(Value.int n₀), (Value.int t14), (Value.int t15), (Value.int t20), (Value.int t21)] (t5) (Value.bool t22) (t23)))) → (((t7 < n₀) → (¬ (¬ (t8 ≤ t2)))) ∧ (∀ t24 : Store, ((t7 < n₀) → (((t8 ≤ t2) → (t24 = t23)) ∧ ((¬ (t8 ≤ t2)) → (t24 = t5)))) → (((¬ (t7 < n₀)) → (¬ (t8 ≤ t2))) ∧ (∀ t25 : Int, ((¬ (t7 < n₀)) → ((¬ (t8 ≤ t2)) → (t25 = t6))) → (∀ t26 : Int, ((¬ (t7 < n₀)) → ((¬ (t8 ≤ t2)) → (t26 = t7))) → (∀ t27 : Int, ((¬ (t7 < n₀)) → ((¬ (t8 ≤ t2)) → (t27 = t8))) → (∀ t28 : Int, ((¬ (t7 < n₀)) → ((¬ (t8 ≤ t2)) → (t28 = t9))) → (∀ t29 : Store, (((t7 < n₀) → (t29 = t24)) ∧ ((¬ (t7 < n₀)) → (t29 = t5))) → (((((t7 < n₀) ∧ (t22 = true)) ∨ ((¬ (t7 < n₀)) ∧ (t25 = t28))) → (loop34_sspec.post [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5) (Value.bool true) (t29))) ∧ ((¬ (((t7 < n₀) ∧ (t22 = true)) ∨ ((¬ (t7 < n₀)) ∧ (t25 = t28)))) → (loop34_sspec.post [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5) (Value.bool false) (t29))))))))))))))))))))))))))))))))))))) ∧ ((loop34_sspec.pre [(Value.int n₀), (Value.int t0), (Value.int t1), (Value.int t4), (Value.int t3)] (μ)) ∧ (∀ t5 : Bool, True → (∀ t6 : Store, (loop34_sspec.post [(Value.int n₀), (Value.int t0), (Value.int t1), (Value.int t4), (Value.int t3)] (μ) (Value.bool t5) (t6)) → (((t5 = true) → (∃ (r₃₀ : Bool), (Value.bool true) = .bool r₃₀ ∧ μ <+: t6 ∧ (r₃₀ = true))) ∧ ((¬ (t5 = true)) → (∃ (r₃₀ : Bool), (Value.bool false) = .bool r₃₀ ∧ μ <+: t6 ∧ (r₃₀ = true))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop34_sspec, Vc.ofContract, Vc.splitEnv, loopContracts, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Int.reduceBEq, Bool.false_and, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hpre ⊢
  all_goals split_omega

/-- `sum_equiv` meets its contract: every call of `sum_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_equiv₃₁_correct : sum_equiv₃₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum_equiv₃₁_fn, sum₂₈_fn, sum₁₃_fn]) (.cons (.cons (.cons .nil sum₁₃_body) sum₂₈_body) sum_equiv₃₁_body) (by simp)

/-- The contract of `sum_requires_a_b`. -/
def sum_requires_a_b₃₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (n₀ : Int), μ <+: μ' ∧ arg0 = .int n₀ ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _, _, _ => False }

/-- `let sum_requires_a_b n = ...`, with its contract. -/
def sum_requires_a_b₃₂_fn : RecFun where
  name := ⟨32, "sum_requires_a_b"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := .unit
  ρ := [(⟨31, "sum_equiv"⟩, sum_equiv₃₁_fn.clos), (⟨28, "sum"⟩, sum₂₈_fn.clos), (⟨13, "sum"⟩, sum₁₃_fn.clos)]
  spec := sum_requires_a_b₃₂_spec

/-- The proof obligation of `sum_requires_a_b`. If the proof fails, write one by hand. -/
theorem sum_requires_a_b₃₂_body : sum_requires_a_b₃₂_fn.BodyOk loopContracts [sum_requires_a_b₃₂_fn, sum_equiv₃₁_fn, sum₂₈_fn, sum₁₃_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [(⟨0, "n"⟩, .int)] []
    (fun μ' : Store => μ <+: μ' ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)))
    [(⟨32, "sum_requires_a_b"⟩, none), (⟨31, "sum_equiv"⟩, none), (⟨28, "sum"⟩, none), (⟨13, "sum"⟩, none)] [] []
    (.post .init [])
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨hf0, h⟩ => .intro n₀ (⟨hf0, rfl, h⟩))
  kernel_show ((μ <+: μ ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum_requires_a_b` meets its contract: every call of `sum_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_requires_a_b₃₂_correct : sum_requires_a_b₃₂_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum_requires_a_b₃₂_fn, sum_equiv₃₁_fn, sum₂₈_fn, sum₁₃_fn]) (.cons (.cons (.cons (.cons .nil sum₁₃_body) sum₂₈_body) sum_equiv₃₁_body) sum_requires_a_b₃₂_body) (by simp)

/-- The contract of `sum_requires_b_a`. -/
def sum_requires_b_a₃₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (n₀ : Int), μ <+: μ' ∧ arg0 = .int n₀ ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _, _, _ => False }

/-- `let sum_requires_b_a n = ...`, with its contract. -/
def sum_requires_b_a₃₃_fn : RecFun where
  name := ⟨33, "sum_requires_b_a"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := .unit
  ρ := [(⟨32, "sum_requires_a_b"⟩, sum_requires_a_b₃₂_fn.clos), (⟨31, "sum_equiv"⟩, sum_equiv₃₁_fn.clos), (⟨28, "sum"⟩, sum₂₈_fn.clos), (⟨13, "sum"⟩, sum₁₃_fn.clos)]
  spec := sum_requires_b_a₃₃_spec

/-- The proof obligation of `sum_requires_b_a`. If the proof fails, write one by hand. -/
theorem sum_requires_b_a₃₃_body : sum_requires_b_a₃₃_fn.BodyOk loopContracts [sum_requires_b_a₃₃_fn, sum_requires_a_b₃₂_fn, sum_equiv₃₁_fn, sum₂₈_fn, sum₁₃_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [(⟨0, "n"⟩, .int)] []
    (fun μ' : Store => μ <+: μ' ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)))
    [(⟨33, "sum_requires_b_a"⟩, none), (⟨32, "sum_requires_a_b"⟩, none), (⟨31, "sum_equiv"⟩, none), (⟨28, "sum"⟩, none), (⟨13, "sum"⟩, none)] [] []
    (.post .init [])
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨hf0, h⟩ => .intro n₀ (⟨hf0, rfl, h⟩))
  kernel_show ((μ <+: μ ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum_requires_b_a` meets its contract: every call of `sum_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_requires_b_a₃₃_correct : sum_requires_b_a₃₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum_requires_b_a₃₃_fn, sum_requires_a_b₃₂_fn, sum_equiv₃₁_fn, sum₂₈_fn, sum₁₃_fn]) (.cons (.cons (.cons (.cons (.cons .nil sum₁₃_body) sum₂₈_body) sum_equiv₃₁_body) sum_requires_a_b₃₂_body) sum_requires_b_a₃₃_body) (by simp)

/-- The contract of `sum_loops1`. -/
def sum_loops1₄₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (n₀ : Int), μ <+: μ' ∧ arg0 = .int n₀ ∧ True
      | _, _, _, _ => False }

/-- `let sum_loops1 n = ...`, with its contract. -/
def sum_loops1₄₀_fn : RecFun where
  name := ⟨40, "sum_loops1"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨-1, "_"⟩ (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "i"⟩ (.int 0) (.letin ⟨15, "n"⟩ (.var ⟨0, "n"⟩) (.letin ⟨16, "s"⟩ (.int 0) (.letin ⟨17, "i"⟩ (.int 1) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨7, "s"⟩ (.var ⟨1, "s"⟩) (.letin ⟨8, "i"⟩ (.var ⟨2, "i"⟩) (.letin ⟨22, "i"⟩ (.var ⟨17, "i"⟩) (.letin ⟨23, "s"⟩ (.var ⟨16, "s"⟩) (.assert (.ite (.binop .eq (.var ⟨7, "s"⟩) (.var ⟨23, "s"⟩)) (.ite (.binop .eq (.var ⟨8, "i"⟩) (.binop .sub (.var ⟨22, "i"⟩) (.int 1))) (.ite (.binop .le (.int 1) (.var ⟨22, "i"⟩)) (.ite (.binop .le (.var ⟨22, "i"⟩) (.binop .add (.var ⟨0, "n"⟩) (.int 1))) (.ite (.binop .le (.int 0) (.var ⟨23, "s"⟩)) (.binop .le (.var ⟨23, "s"⟩) (.binop .mul (.int 1000) (.var ⟨22, "i"⟩))) (.bool false)) (.bool false)) (.bool false)) (.bool false)) (.bool false))))))))))))) .unit)
  ρ := [(⟨33, "sum_requires_b_a"⟩, sum_requires_b_a₃₃_fn.clos), (⟨32, "sum_requires_a_b"⟩, sum_requires_a_b₃₂_fn.clos), (⟨31, "sum_equiv"⟩, sum_equiv₃₁_fn.clos), (⟨28, "sum"⟩, sum₂₈_fn.clos), (⟨13, "sum"⟩, sum₁₃_fn.clos)]
  spec := sum_loops1₄₀_spec

/-- The proof obligation of `sum_loops1`. If the proof fails, write one by hand. -/
theorem sum_loops1₄₀_body : sum_loops1₄₀_fn.BodyOk loopContracts [sum_loops1₄₀_fn, sum_requires_b_a₃₃_fn, sum_requires_a_b₃₂_fn, sum_equiv₃₁_fn, sum₂₈_fn, sum₁₃_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [(⟨0, "n"⟩, .int)] []
    (fun μ' : Store => μ <+: μ' ∧ True)
    [(⟨40, "sum_loops1"⟩, none), (⟨33, "sum_requires_b_a"⟩, none), (⟨32, "sum_requires_a_b"⟩, none), (⟨31, "sum_equiv"⟩, none), (⟨28, "sum"⟩, none), (⟨13, "sum"⟩, none)] [] []
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.forall_ .int (.eq (.tmp 1) (.lit 0)) (.forall_ .int (.eq (.tmp 2) (.var ⟨0, "n"⟩)) (.forall_ .int (.eq (.tmp 3) (.lit 0)) (.forall_ .int (.eq (.tmp 4) (.lit 1)) (.forall_ .int (.eq (.tmp 5) (.tmp 0)) (.forall_ .int (.eq (.tmp 6) (.tmp 1)) (.forall_ .int (.eq (.tmp 7) (.tmp 4)) (.forall_ .int (.eq (.tmp 8) (.tmp 3)) (.and (.and (.eq (.tmp 5) (.tmp 8)) (.and (.eq (.tmp 6) (.sub (.tmp 7) (.lit 1))) (.and (.le (.lit 1) (.tmp 7)) (.and (.le (.tmp 7) (.add (.var ⟨0, "n"⟩) (.lit 1))) (.and (.le (.lit 0) (.tmp 8)) (.le (.tmp 8) (.mul (.lit 1000) (.tmp 7)))))))) (.post .init [])))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨hf0, h⟩ => .intro n₀ (⟨hf0, rfl, h⟩))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → (∀ t2 : Int, (t2 = n₀) → (∀ t3 : Int, (t3 = (0 : Int)) → (∀ t4 : Int, (t4 = (1 : Int)) → (∀ t5 : Int, (t5 = t0) → (∀ t6 : Int, (t6 = t1) → (∀ t7 : Int, (t7 = t4) → (∀ t8 : Int, (t8 = t3) → (((t5 = t8) ∧ ((t6 = (t7 - (1 : Int))) ∧ (((1 : Int) ≤ t7) ∧ ((t7 ≤ (n₀ + (1 : Int))) ∧ (((0 : Int) ≤ t8) ∧ (t8 ≤ ((1000 : Int) * t7))))))) ∧ (μ <+: μ ∧ True))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum_loops1` meets its contract: every call of `sum_loops1` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_loops1₄₀_correct : sum_loops1₄₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum_loops1₄₀_fn, sum_requires_b_a₃₃_fn, sum_requires_a_b₃₂_fn, sum_equiv₃₁_fn, sum₂₈_fn, sum₁₃_fn]) (.cons (.cons (.cons (.cons (.cons (.cons .nil sum₁₃_body) sum₂₈_body) sum_equiv₃₁_body) sum_requires_a_b₃₂_body) sum_requires_b_a₃₃_body) sum_loops1₄₀_body) (by simp)

/-- The contract of `sum_loops2`. -/
def sum_loops2₄₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (n₀ : Int), μ <+: μ' ∧ arg0 = .int n₀ ∧ True
      | _, _, _, _ => False }

/-- `let sum_loops2 n = ...`, with its contract. -/
def sum_loops2₄₂_fn : RecFun where
  name := ⟨42, "sum_loops2"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨-1, "_"⟩ (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "i"⟩ (.int 0) (.letin ⟨15, "n"⟩ (.var ⟨0, "n"⟩) (.letin ⟨16, "s"⟩ (.int 0) (.letin ⟨17, "i"⟩ (.int 1) (.letrec ⟨43, "%loop"⟩ ⟨7, "s"⟩ (.lam ⟨8, "i"⟩ (.lam ⟨22, "i"⟩ (.lam ⟨23, "s"⟩ (.ite (.binop .lt (.var ⟨8, "i"⟩) (.var ⟨0, "n"⟩)) (.ite (.binop .le (.var ⟨22, "i"⟩) (.var ⟨15, "n"⟩)) (.letin ⟨10, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "i"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨12, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨7, "s"⟩) (.var ⟨10, "i"⟩)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨35, "s"⟩ (.var ⟨12, "s"⟩) (.letin ⟨36, "i"⟩ (.var ⟨10, "i"⟩) (.letin ⟨25, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨23, "s"⟩) (.var ⟨22, "i"⟩)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨27, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨22, "i"⟩) (.int 1)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨37, "i"⟩ (.var ⟨27, "i"⟩) (.letin ⟨38, "s"⟩ (.var ⟨25, "s"⟩) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨7, "s"⟩ (.var ⟨35, "s"⟩) (.letin ⟨8, "i"⟩ (.var ⟨36, "i"⟩) (.letin ⟨22, "i"⟩ (.var ⟨37, "i"⟩) (.letin ⟨23, "s"⟩ (.var ⟨38, "s"⟩) (.assert (.ite (.binop .eq (.var ⟨7, "s"⟩) (.var ⟨23, "s"⟩)) (.ite (.binop .eq (.var ⟨8, "i"⟩) (.binop .sub (.var ⟨22, "i"⟩) (.int 1))) (.ite (.binop .le (.int 1) (.var ⟨22, "i"⟩)) (.ite (.binop .le (.var ⟨22, "i"⟩) (.binop .add (.var ⟨0, "n"⟩) (.int 1))) (.ite (.binop .le (.int 0) (.var ⟨23, "s"⟩)) (.binop .le (.var ⟨23, "s"⟩) (.binop .mul (.int 1000) (.var ⟨22, "i"⟩))) (.bool false)) (.bool false)) (.bool false)) (.bool false)) (.bool false)))))))))))))))))) .unit) .unit)))) .unit)))))) .unit)
  ρ := [(⟨40, "sum_loops1"⟩, sum_loops1₄₀_fn.clos), (⟨33, "sum_requires_b_a"⟩, sum_requires_b_a₃₃_fn.clos), (⟨32, "sum_requires_a_b"⟩, sum_requires_a_b₃₂_fn.clos), (⟨31, "sum_equiv"⟩, sum_equiv₃₁_fn.clos), (⟨28, "sum"⟩, sum₂₈_fn.clos), (⟨13, "sum"⟩, sum₁₃_fn.clos)]
  spec := sum_loops2₄₂_spec

/-- The contract on the store of a loop of `sum_loops2`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop43_sspec : FunSpec := Vc.ofContract loopContracts ⟨43, "%loop"⟩ [⟨0, "n"⟩]

/-- `loop43_sspec` says what the contract of the loop says. -/
theorem loop43_link :
    Vc.LocalLink loop43_sspec loopContracts ⟨43, "%loop"⟩ [⟨0, "n"⟩] [.int, .int, .int, .int] .val := by
  refine Vc.ofContract_link rfl (fun E os h => by
    match os, h with
    | [o0], ⟨ho0, _⟩ =>
      simp only [ho0, List.zip, List.zipWith, List.lookup, Var.mk_beq_mk]
      rfl
    | [], h | _ :: _ :: _, h =>
      exact absurd (Vc.Lookups.length h) (by simp)) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0, arg1, arg2, arg3] =>
      obtain ⟨_, _, _, _, _, harg0, harg1, harg2, harg3, _⟩ := h
      exact ⟨⟨_, harg0⟩, ⟨_, harg1⟩, ⟨_, harg2⟩, ⟨_, harg3⟩, trivial⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact h.elim
  · exact fun _ => trivial

/-- The proof obligation of `sum_loops2`. If the proof fails, write one by hand. -/
theorem sum_loops2₄₂_body : sum_loops2₄₂_fn.BodyOk loopContracts [sum_loops2₄₂_fn, sum_loops1₄₀_fn, sum_requires_b_a₃₃_fn, sum_requires_a_b₃₂_fn, sum_equiv₃₁_fn, sum₂₈_fn, sum₁₃_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [(⟨0, "n"⟩, .int)] []
    (fun μ' : Store => μ <+: μ' ∧ True)
    [(⟨42, "sum_loops2"⟩, none), (⟨40, "sum_loops1"⟩, none), (⟨33, "sum_requires_b_a"⟩, none), (⟨32, "sum_requires_a_b"⟩, none), (⟨31, "sum_equiv"⟩, none), (⟨28, "sum"⟩, none), (⟨13, "sum"⟩, none)] [(⟨43, "%loop"⟩, loop43_sspec)] [(⟨43, "%loop"⟩, ⟨[⟨0, "n"⟩], [.int, .int, .int, .int], .val⟩)]
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.forall_ .int (.eq (.tmp 1) (.lit 0)) (.forall_ .int (.eq (.tmp 2) (.var ⟨0, "n"⟩)) (.forall_ .int (.eq (.tmp 3) (.lit 0)) (.forall_ .int (.eq (.tmp 4) (.lit 1)) (.and (.forall_ .store .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.imp (.pre ⟨43, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5)) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 10) (.add (.tmp 7) (.lit 1))))) (.and (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 10)) (.le (.tmp 10) (.lit 2147483647))))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 11) (.tmp 10)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 12) (.add (.tmp 6) (.tmp 11))))) (.and (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 12)) (.le (.tmp 12) (.lit 2147483647))))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 13) (.tmp 12)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 14) (.tmp 13)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 15) (.tmp 11)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 16) (.add (.tmp 9) (.tmp 8))))) (.and (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 16)) (.le (.tmp 16) (.lit 2147483647))))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 17) (.tmp 16)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 18) (.add (.tmp 8) (.lit 1))))) (.and (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 18)) (.le (.tmp 18) (.lit 2147483647))))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 19) (.tmp 18)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 20) (.tmp 19)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 21) (.tmp 17)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 22) (.tmp 14)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 23) (.tmp 15)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 24) (.tmp 20)))) (.forall_ .int (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 25) (.tmp 21)))) (.and (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.eq (.tmp 22) (.tmp 25)) (.and (.eq (.tmp 23) (.sub (.tmp 24) (.lit 1))) (.and (.le (.lit 1) (.tmp 24)) (.and (.le (.tmp 24) (.add (.var ⟨0, "n"⟩) (.lit 1))) (.and (.le (.lit 0) (.tmp 25)) (.le (.tmp 25) (.mul (.lit 1000) (.tmp 24)))))))))) (.postOf ⟨43, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5) .unit (.tmp 5))))))))))))))))))))))))))))) (.post .init [])))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop43_link⟩, trivial⟩)
    (fun _ _ ⟨hf0, h⟩ => .intro n₀ (⟨hf0, rfl, h⟩))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → (∀ t2 : Int, (t2 = n₀) → (∀ t3 : Int, (t3 = (0 : Int)) → (∀ t4 : Int, (t4 = (1 : Int)) → ((∀ t5 : Store, True → (∀ t6 : Int, True → (∀ t7 : Int, True → (∀ t8 : Int, True → (∀ t9 : Int, True → ((loop43_sspec.pre [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5)) → (∀ t10 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t10 = (t7 + (1 : Int))))) → (((t7 < n₀) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t10) ∧ (t10 ≤ (2147483647 : Int))))) ∧ (∀ t11 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t11 = t10))) → (∀ t12 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t12 = (t6 + t11)))) → (((t7 < n₀) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t12) ∧ (t12 ≤ (2147483647 : Int))))) ∧ (∀ t13 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t13 = t12))) → (∀ t14 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t14 = t13))) → (∀ t15 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t15 = t11))) → (∀ t16 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t16 = (t9 + t8)))) → (((t7 < n₀) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t16) ∧ (t16 ≤ (2147483647 : Int))))) ∧ (∀ t17 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t17 = t16))) → (∀ t18 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t18 = (t8 + (1 : Int))))) → (((t7 < n₀) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t18) ∧ (t18 ≤ (2147483647 : Int))))) ∧ (∀ t19 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t19 = t18))) → (∀ t20 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t20 = t19))) → (∀ t21 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t21 = t17))) → (∀ t22 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t22 = t14))) → (∀ t23 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t23 = t15))) → (∀ t24 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t24 = t20))) → (∀ t25 : Int, ((t7 < n₀) → ((t8 ≤ t2) → (t25 = t21))) → (((t7 < n₀) → ((t8 ≤ t2) → ((t22 = t25) ∧ ((t23 = (t24 - (1 : Int))) ∧ (((1 : Int) ≤ t24) ∧ ((t24 ≤ (n₀ + (1 : Int))) ∧ (((0 : Int) ≤ t25) ∧ (t25 ≤ ((1000 : Int) * t24))))))))) ∧ (loop43_sspec.post [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5) Value.unit (t5))))))))))))))))))))))))))))) ∧ (μ <+: μ ∧ True))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop43_sspec, Vc.ofContract, Vc.splitEnv, loopContracts, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Int.reduceBEq, Bool.false_and, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum_loops2` meets its contract: every call of `sum_loops2` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_loops2₄₂_correct : sum_loops2₄₂_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum_loops2₄₂_fn, sum_loops1₄₀_fn, sum_requires_b_a₃₃_fn, sum_requires_a_b₃₂_fn, sum_equiv₃₁_fn, sum₂₈_fn, sum₁₃_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil sum₁₃_body) sum₂₈_body) sum_equiv₃₁_body) sum_requires_a_b₃₂_body) sum_requires_b_a₃₃_body) sum_loops1₄₀_body) sum_loops2₄₂_body) (by simp)

/-- The contract of `sum_loops3`. -/
def sum_loops3₄₄_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (n₀ : Int), μ <+: μ' ∧ arg0 = .int n₀ ∧ True
      | _, _, _, _ => False }

/-- `let sum_loops3 n = ...`, with its contract. -/
def sum_loops3₄₄_fn : RecFun where
  name := ⟨44, "sum_loops3"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨-1, "_"⟩ (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "i"⟩ (.int 0) (.letin ⟨15, "n"⟩ (.var ⟨0, "n"⟩) (.letin ⟨16, "s"⟩ (.int 0) (.letin ⟨17, "i"⟩ (.int 1) (.letrec ⟨45, "%loop"⟩ ⟨7, "s"⟩ (.lam ⟨8, "i"⟩ (.lam ⟨22, "i"⟩ (.lam ⟨23, "s"⟩ (.ite (.binop .lt (.var ⟨8, "i"⟩) (.var ⟨0, "n"⟩)) (.ite (.binop .le (.var ⟨22, "i"⟩) (.var ⟨15, "n"⟩)) .unit (.assert (.bool false))) (.ite (.binop .le (.var ⟨22, "i"⟩) (.var ⟨15, "n"⟩)) (.assert (.bool false)) .unit))))) .unit)))))) .unit)
  ρ := [(⟨42, "sum_loops2"⟩, sum_loops2₄₂_fn.clos), (⟨40, "sum_loops1"⟩, sum_loops1₄₀_fn.clos), (⟨33, "sum_requires_b_a"⟩, sum_requires_b_a₃₃_fn.clos), (⟨32, "sum_requires_a_b"⟩, sum_requires_a_b₃₂_fn.clos), (⟨31, "sum_equiv"⟩, sum_equiv₃₁_fn.clos), (⟨28, "sum"⟩, sum₂₈_fn.clos), (⟨13, "sum"⟩, sum₁₃_fn.clos)]
  spec := sum_loops3₄₄_spec

/-- The contract on the store of a loop of `sum_loops3`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop45_sspec : FunSpec := Vc.ofContract loopContracts ⟨45, "%loop"⟩ [⟨0, "n"⟩]

/-- `loop45_sspec` says what the contract of the loop says. -/
theorem loop45_link :
    Vc.LocalLink loop45_sspec loopContracts ⟨45, "%loop"⟩ [⟨0, "n"⟩] [.int, .int, .int, .int] .val := by
  refine Vc.ofContract_link rfl (fun E os h => by
    match os, h with
    | [o0], ⟨ho0, _⟩ =>
      simp only [ho0, List.zip, List.zipWith, List.lookup, Var.mk_beq_mk]
      rfl
    | [], h | _ :: _ :: _, h =>
      exact absurd (Vc.Lookups.length h) (by simp)) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0, arg1, arg2, arg3] =>
      obtain ⟨_, _, _, _, _, harg0, harg1, harg2, harg3, _⟩ := h
      exact ⟨⟨_, harg0⟩, ⟨_, harg1⟩, ⟨_, harg2⟩, ⟨_, harg3⟩, trivial⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact h.elim
  · exact fun _ => trivial

/-- The proof obligation of `sum_loops3`. If the proof fails, write one by hand. -/
theorem sum_loops3₄₄_body : sum_loops3₄₄_fn.BodyOk loopContracts [sum_loops3₄₄_fn, sum_loops2₄₂_fn, sum_loops1₄₀_fn, sum_requires_b_a₃₃_fn, sum_requires_a_b₃₂_fn, sum_equiv₃₁_fn, sum₂₈_fn, sum₁₃_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [(⟨0, "n"⟩, .int)] []
    (fun μ' : Store => μ <+: μ' ∧ True)
    [(⟨44, "sum_loops3"⟩, none), (⟨42, "sum_loops2"⟩, none), (⟨40, "sum_loops1"⟩, none), (⟨33, "sum_requires_b_a"⟩, none), (⟨32, "sum_requires_a_b"⟩, none), (⟨31, "sum_equiv"⟩, none), (⟨28, "sum"⟩, none), (⟨13, "sum"⟩, none)] [(⟨45, "%loop"⟩, loop45_sspec)] [(⟨45, "%loop"⟩, ⟨[⟨0, "n"⟩], [.int, .int, .int, .int], .val⟩)]
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.forall_ .int (.eq (.tmp 1) (.lit 0)) (.forall_ .int (.eq (.tmp 2) (.var ⟨0, "n"⟩)) (.forall_ .int (.eq (.tmp 3) (.lit 0)) (.forall_ .int (.eq (.tmp 4) (.lit 1)) (.and (.forall_ .store .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.imp (.pre ⟨45, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5)) (.and (.imp (.lt (.tmp 7) (.var ⟨0, "n"⟩)) (.not (.not (.le (.tmp 8) (.tmp 2))))) (.and (.imp (.not (.lt (.tmp 7) (.var ⟨0, "n"⟩))) (.not (.le (.tmp 8) (.tmp 2)))) (.postOf ⟨45, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5) .unit (.tmp 5)))))))))) (.post .init [])))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop45_link⟩, trivial⟩)
    (fun _ _ ⟨hf0, h⟩ => .intro n₀ (⟨hf0, rfl, h⟩))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → (∀ t2 : Int, (t2 = n₀) → (∀ t3 : Int, (t3 = (0 : Int)) → (∀ t4 : Int, (t4 = (1 : Int)) → ((∀ t5 : Store, True → (∀ t6 : Int, True → (∀ t7 : Int, True → (∀ t8 : Int, True → (∀ t9 : Int, True → ((loop45_sspec.pre [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5)) → (((t7 < n₀) → (¬ (¬ (t8 ≤ t2)))) ∧ (((¬ (t7 < n₀)) → (¬ (t8 ≤ t2))) ∧ (loop45_sspec.post [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5) Value.unit (t5)))))))))) ∧ (μ <+: μ ∧ True))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop45_sspec, Vc.ofContract, Vc.splitEnv, loopContracts, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Int.reduceBEq, Bool.false_and, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum_loops3` meets its contract: every call of `sum_loops3` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_loops3₄₄_correct : sum_loops3₄₄_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum_loops3₄₄_fn, sum_loops2₄₂_fn, sum_loops1₄₀_fn, sum_requires_b_a₃₃_fn, sum_requires_a_b₃₂_fn, sum_equiv₃₁_fn, sum₂₈_fn, sum₁₃_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil sum₁₃_body) sum₂₈_body) sum_equiv₃₁_body) sum_requires_a_b₃₂_body) sum_requires_b_a₃₃_body) sum_loops1₄₀_body) sum_loops2₄₂_body) sum_loops3₄₄_body) (by simp)

/-- The contract of `sum_loops4`. -/
def sum_loops4₄₆_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (n₀ : Int), μ <+: μ' ∧ arg0 = .int n₀ ∧ True
      | _, _, _, _ => False }

/-- `let sum_loops4 n = ...`, with its contract. -/
def sum_loops4₄₆_fn : RecFun where
  name := ⟨46, "sum_loops4"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨-1, "_"⟩ (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "i"⟩ (.int 0) (.letin ⟨15, "n"⟩ (.var ⟨0, "n"⟩) (.letin ⟨16, "s"⟩ (.int 0) (.letin ⟨17, "i"⟩ (.int 1) (.letrec ⟨47, "%loop"⟩ ⟨7, "s"⟩ (.lam ⟨8, "i"⟩ (.lam ⟨22, "i"⟩ (.lam ⟨23, "s"⟩ (.ite (.binop .lt (.var ⟨8, "i"⟩) (.var ⟨0, "n"⟩)) .unit (.ite (.binop .le (.var ⟨22, "i"⟩) (.var ⟨15, "n"⟩)) .unit (.assert (.binop .eq (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨3, "s"⟩ (.var ⟨7, "s"⟩) (.letin ⟨4, "i"⟩ (.var ⟨8, "i"⟩) (.var ⟨3, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨18, "i"⟩ (.var ⟨22, "i"⟩) (.letin ⟨19, "s"⟩ (.var ⟨23, "s"⟩) (.var ⟨19, "s"⟩))))))))))) .unit)))))) .unit)
  ρ := [(⟨44, "sum_loops3"⟩, sum_loops3₄₄_fn.clos), (⟨42, "sum_loops2"⟩, sum_loops2₄₂_fn.clos), (⟨40, "sum_loops1"⟩, sum_loops1₄₀_fn.clos), (⟨33, "sum_requires_b_a"⟩, sum_requires_b_a₃₃_fn.clos), (⟨32, "sum_requires_a_b"⟩, sum_requires_a_b₃₂_fn.clos), (⟨31, "sum_equiv"⟩, sum_equiv₃₁_fn.clos), (⟨28, "sum"⟩, sum₂₈_fn.clos), (⟨13, "sum"⟩, sum₁₃_fn.clos)]
  spec := sum_loops4₄₆_spec

/-- The contract on the store of a loop of `sum_loops4`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop47_sspec : FunSpec := Vc.ofContract loopContracts ⟨47, "%loop"⟩ [⟨0, "n"⟩]

/-- `loop47_sspec` says what the contract of the loop says. -/
theorem loop47_link :
    Vc.LocalLink loop47_sspec loopContracts ⟨47, "%loop"⟩ [⟨0, "n"⟩] [.int, .int, .int, .int] .val := by
  refine Vc.ofContract_link rfl (fun E os h => by
    match os, h with
    | [o0], ⟨ho0, _⟩ =>
      simp only [ho0, List.zip, List.zipWith, List.lookup, Var.mk_beq_mk]
      rfl
    | [], h | _ :: _ :: _, h =>
      exact absurd (Vc.Lookups.length h) (by simp)) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0, arg1, arg2, arg3] =>
      obtain ⟨_, _, _, _, _, harg0, harg1, harg2, harg3, _⟩ := h
      exact ⟨⟨_, harg0⟩, ⟨_, harg1⟩, ⟨_, harg2⟩, ⟨_, harg3⟩, trivial⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact h.elim
  · exact fun _ => trivial

/-- The proof obligation of `sum_loops4`. If the proof fails, write one by hand. -/
theorem sum_loops4₄₆_body : sum_loops4₄₆_fn.BodyOk loopContracts [sum_loops4₄₆_fn, sum_loops3₄₄_fn, sum_loops2₄₂_fn, sum_loops1₄₀_fn, sum_requires_b_a₃₃_fn, sum_requires_a_b₃₂_fn, sum_equiv₃₁_fn, sum₂₈_fn, sum₁₃_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [(⟨0, "n"⟩, .int)] []
    (fun μ' : Store => μ <+: μ' ∧ True)
    [(⟨46, "sum_loops4"⟩, none), (⟨44, "sum_loops3"⟩, none), (⟨42, "sum_loops2"⟩, none), (⟨40, "sum_loops1"⟩, none), (⟨33, "sum_requires_b_a"⟩, none), (⟨32, "sum_requires_a_b"⟩, none), (⟨31, "sum_equiv"⟩, none), (⟨28, "sum"⟩, none), (⟨13, "sum"⟩, none)] [(⟨47, "%loop"⟩, loop47_sspec)] [(⟨47, "%loop"⟩, ⟨[⟨0, "n"⟩], [.int, .int, .int, .int], .val⟩)]
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.forall_ .int (.eq (.tmp 1) (.lit 0)) (.forall_ .int (.eq (.tmp 2) (.var ⟨0, "n"⟩)) (.forall_ .int (.eq (.tmp 3) (.lit 0)) (.forall_ .int (.eq (.tmp 4) (.lit 1)) (.and (.forall_ .store .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.imp (.pre ⟨47, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5)) (.forall_ .int (.imp (.not (.lt (.tmp 7) (.var ⟨0, "n"⟩))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 10) (.tmp 6)))) (.forall_ .int (.imp (.not (.lt (.tmp 7) (.var ⟨0, "n"⟩))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 11) (.tmp 7)))) (.forall_ .int (.imp (.not (.lt (.tmp 7) (.var ⟨0, "n"⟩))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 12) (.tmp 8)))) (.forall_ .int (.imp (.not (.lt (.tmp 7) (.var ⟨0, "n"⟩))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 13) (.tmp 9)))) (.and (.imp (.not (.lt (.tmp 7) (.var ⟨0, "n"⟩))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 10) (.tmp 13)))) (.postOf ⟨47, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5) .unit (.tmp 5))))))))))))) (.post .init [])))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop47_link⟩, trivial⟩)
    (fun _ _ ⟨hf0, h⟩ => .intro n₀ (⟨hf0, rfl, h⟩))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → (∀ t2 : Int, (t2 = n₀) → (∀ t3 : Int, (t3 = (0 : Int)) → (∀ t4 : Int, (t4 = (1 : Int)) → ((∀ t5 : Store, True → (∀ t6 : Int, True → (∀ t7 : Int, True → (∀ t8 : Int, True → (∀ t9 : Int, True → ((loop47_sspec.pre [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5)) → (∀ t10 : Int, ((¬ (t7 < n₀)) → ((¬ (t8 ≤ t2)) → (t10 = t6))) → (∀ t11 : Int, ((¬ (t7 < n₀)) → ((¬ (t8 ≤ t2)) → (t11 = t7))) → (∀ t12 : Int, ((¬ (t7 < n₀)) → ((¬ (t8 ≤ t2)) → (t12 = t8))) → (∀ t13 : Int, ((¬ (t7 < n₀)) → ((¬ (t8 ≤ t2)) → (t13 = t9))) → (((¬ (t7 < n₀)) → ((¬ (t8 ≤ t2)) → (t10 = t13))) ∧ (loop47_sspec.post [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5) Value.unit (t5))))))))))))) ∧ (μ <+: μ ∧ True))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop47_sspec, Vc.ofContract, Vc.splitEnv, loopContracts, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Int.reduceBEq, Bool.false_and, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum_loops4` meets its contract: every call of `sum_loops4` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_loops4₄₆_correct : sum_loops4₄₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum_loops4₄₆_fn, sum_loops3₄₄_fn, sum_loops2₄₂_fn, sum_loops1₄₀_fn, sum_requires_b_a₃₃_fn, sum_requires_a_b₃₂_fn, sum_equiv₃₁_fn, sum₂₈_fn, sum₁₃_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil sum₁₃_body) sum₂₈_body) sum_equiv₃₁_body) sum_requires_a_b₃₂_body) sum_requires_b_a₃₃_body) sum_loops1₄₀_body) sum_loops2₄₂_body) sum_loops3₄₄_body) sum_loops4₄₆_body) (by simp)
