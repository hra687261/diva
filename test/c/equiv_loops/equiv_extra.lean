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
        | [arg0, arg1], _ => ∃ (s₇ : Int) (i₈ : Int) (n₀ : Int), arg0 = .int s₇ ∧ arg1 = .int i₈ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ (0 ≤ n₀) ∧ (n₀ ≤ 1000) ∧ (isSInt32 s₇) ∧ (isSInt32 i₈) ∧ ((((1 ≤ i₈) ∧ (i₈ ≤ (n₀ + 2))) ∧ (0 ≤ s₇)) ∧ (s₇ ≤ (1000 * i₈)))
        | _, _ => False
      post := fun _ μ res μ' => ∃ («%result₁₅» : Int), μ <+: μ' ∧ res = .int «%result₁₅» ∧ (isSInt32 «%result₁₅») }
  | 22 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₂₃ : Int) (s₂₄ : Int) (n₁₆ : Int), arg0 = .int i₂₃ ∧ arg1 = .int s₂₄ ∧ ρ.lookup ⟨16, "n"⟩ = some (.int n₁₆) ∧ (isSInt32 n₁₆) ∧ (0 ≤ n₁₆) ∧ (n₁₆ ≤ 1000) ∧ (isSInt32 i₂₃) ∧ (isSInt32 s₂₄) ∧ ((1 ≤ i₂₃) ∧ ((i₂₃ ≤ (n₁₆ + 1)) ∧ ((0 ≤ s₂₄) ∧ (s₂₄ ≤ (1000 * i₂₃)))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₃₀ : Int), res = .int result₃₀ ∧ (isSInt32 result₃₀) }
  | 35 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1, arg2, arg3], _ => ∃ (s₇ : Int) (i₈ : Int) (i₂₃ : Int) (s₂₄ : Int) (n₀ : Int), arg0 = .int s₇ ∧ arg1 = .int i₈ ∧ arg2 = .int i₂₃ ∧ arg3 = .int s₂₄ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ (0 ≤ n₀) ∧ (n₀ ≤ 1000) ∧ (isSInt32 s₇) ∧ (isSInt32 i₈) ∧ (isSInt32 i₂₃) ∧ (isSInt32 s₂₄) ∧ ((s₇ = s₂₄) ∧ ((i₈ = i₂₃) ∧ ((1 ≤ i₂₃) ∧ ((i₂₃ ≤ (n₀ + 1)) ∧ ((0 ≤ s₂₄) ∧ (s₂₄ ≤ (1000 * i₂₃)))))))
        | _, _ => False
      post := fun _ μ res μ' => ∃ (r₃₁ : Bool), μ <+: μ' ∧ res = .bool r₃₁ ∧ (r₃₁ = true) }
  | 44 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1, arg2, arg3], _ => ∃ (s₇ : Int) (i₈ : Int) (i₂₃ : Int) (s₂₄ : Int) (n₀ : Int), arg0 = .int s₇ ∧ arg1 = .int i₈ ∧ arg2 = .int i₂₃ ∧ arg3 = .int s₂₄ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ (0 ≤ n₀) ∧ (n₀ ≤ 1000) ∧ (isSInt32 s₇) ∧ (isSInt32 i₈) ∧ (isSInt32 i₂₃) ∧ (isSInt32 s₂₄) ∧ ((s₇ = s₂₄) ∧ ((i₈ = i₂₃) ∧ ((1 ≤ i₂₃) ∧ ((i₂₃ ≤ (n₀ + 1)) ∧ ((0 ≤ s₂₄) ∧ (s₂₄ ≤ (1000 * i₂₃)))))))
        | _, _ => False
      post := fun _ μ _ μ' => μ <+: μ' ∧ True }
  | 46 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1, arg2, arg3], _ => ∃ (s₇ : Int) (i₈ : Int) (i₂₃ : Int) (s₂₄ : Int) (n₀ : Int), arg0 = .int s₇ ∧ arg1 = .int i₈ ∧ arg2 = .int i₂₃ ∧ arg3 = .int s₂₄ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ (0 ≤ n₀) ∧ (n₀ ≤ 1000) ∧ (isSInt32 s₇) ∧ (isSInt32 i₈) ∧ (isSInt32 i₂₃) ∧ (isSInt32 s₂₄) ∧ ((s₇ = s₂₄) ∧ ((i₈ = i₂₃) ∧ ((1 ≤ i₂₃) ∧ ((i₂₃ ≤ (n₀ + 1)) ∧ ((0 ≤ s₂₄) ∧ (s₂₄ ≤ (1000 * i₂₃)))))))
        | _, _ => False
      post := fun _ μ _ μ' => μ <+: μ' ∧ True }
  | 48 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1, arg2, arg3], _ => ∃ (s₇ : Int) (i₈ : Int) (i₂₃ : Int) (s₂₄ : Int) (n₀ : Int), arg0 = .int s₇ ∧ arg1 = .int i₈ ∧ arg2 = .int i₂₃ ∧ arg3 = .int s₂₄ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ (0 ≤ n₀) ∧ (n₀ ≤ 1000) ∧ (isSInt32 s₇) ∧ (isSInt32 i₈) ∧ (isSInt32 i₂₃) ∧ (isSInt32 s₂₄) ∧ ((s₇ = s₂₄) ∧ ((i₈ = i₂₃) ∧ ((1 ≤ i₂₃) ∧ ((i₂₃ ≤ (n₀ + 1)) ∧ ((0 ≤ s₂₄) ∧ (s₂₄ ≤ (1000 * i₂₃)))))))
        | _, _ => False
      post := fun _ μ _ μ' => μ <+: μ' ∧ True }
  | _ => none

/-- The contract of `sum`. -/
def sum₁₄_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (n₀ : Int) («%result₁₅» : Int), μ <+: μ' ∧ arg0 = .int n₀ ∧ res = .int «%result₁₅» ∧ (isSInt32 «%result₁₅»)
      | _, _, _, _ => False }

/-- `let sum n = ...`, with its contract. -/
def sum₁₄_fn : RecFun where
  name := ⟨14, "sum"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "i"⟩ (.int 1) (.letrec ⟨6, "%loop"⟩ ⟨7, "s"⟩ (.lam ⟨8, "i"⟩ (.ite (.binop .le (.var ⟨8, "i"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "n"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨11, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨7, "s"⟩) (.var ⟨8, "i"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨13, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "i"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨6, "%loop"⟩) (.var ⟨11, "s"⟩)) (.var ⟨13, "i"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨3, "s"⟩ (.var ⟨7, "s"⟩) (.letin ⟨4, "i"⟩ (.var ⟨8, "i"⟩) (.var ⟨3, "s"⟩)))))) (.app (.app (.var ⟨6, "%loop"⟩) (.var ⟨1, "s"⟩)) (.var ⟨2, "i"⟩)))))
  ρ := []
  spec := sum₁₄_spec

/-- The result of `sum` is an integer. -/
theorem sum₁₄_gives : sum₁₄_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sum₁₄_spec] at h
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
theorem sum₁₄_body : sum₁₄_fn.BodyOk loopContracts [sum₁₄_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨0, "n"⟩, .int)] []
    (fun («%result₁₅_v» : Value) (μ' : Store) => ∃ («%result₁₅» : Int), «%result₁₅_v» = .int «%result₁₅» ∧ μ <+: μ' ∧ (isSInt32 «%result₁₅»))
    [(⟨14, "sum"⟩, none)] [(⟨6, "%loop"⟩, loop6_sspec)] [(⟨6, "%loop"⟩, ⟨[⟨0, "n"⟩], [.int, .int], .int⟩)] true
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.forall_ .int (.eq (.tmp 1) (.lit 1)) (.and (.forall_ .store .tt (.forall_ .int .tt (.forall_ .int .tt (.imp (.pre ⟨6, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))] (.tmp 2)) (.forall_ .int (.eq (.tmp 5) (.add (.var ⟨0, "n"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 5)) (.le (.tmp 5) (.lit 2147483647))) (.forall_ .int (.imp (.le (.tmp 4) (.tmp 5)) (.eq (.tmp 6) (.add (.tmp 3) (.tmp 4)))) (.and (.imp (.le (.tmp 4) (.tmp 5)) (.and (.le (.lit (-2147483648)) (.tmp 6)) (.le (.tmp 6) (.lit 2147483647)))) (.forall_ .int (.imp (.le (.tmp 4) (.tmp 5)) (.eq (.tmp 7) (.tmp 6))) (.forall_ .int (.imp (.le (.tmp 4) (.tmp 5)) (.eq (.tmp 8) (.add (.tmp 4) (.lit 1)))) (.and (.imp (.le (.tmp 4) (.tmp 5)) (.and (.le (.lit (-2147483648)) (.tmp 8)) (.le (.tmp 8) (.lit 2147483647)))) (.forall_ .int (.imp (.le (.tmp 4) (.tmp 5)) (.eq (.tmp 9) (.tmp 8))) (.and (.imp (.le (.tmp 4) (.tmp 5)) (.pre ⟨6, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 7)), (.int (.tmp 9))] (.tmp 2))) (.forall_ .int .tt (.forall_ .store (.imp (.le (.tmp 4) (.tmp 5)) (.postOf ⟨6, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 7)), (.int (.tmp 9))] (.tmp 2) (.int (.tmp 10)) (.tmp 11))) (.forall_ .int (.imp (.not (.le (.tmp 4) (.tmp 5))) (.eq (.tmp 12) (.tmp 3))) (.forall_ .int (.imp (.not (.le (.tmp 4) (.tmp 5))) (.eq (.tmp 13) (.tmp 4))) (.forall_ .int (.and (.imp (.le (.tmp 4) (.tmp 5)) (.eq (.tmp 14) (.tmp 10))) (.imp (.not (.le (.tmp 4) (.tmp 5))) (.eq (.tmp 14) (.tmp 12)))) (.forall_ .store (.and (.imp (.le (.tmp 4) (.tmp 5)) (.seq (.tmp 15) (.tmp 11))) (.imp (.not (.le (.tmp 4) (.tmp 5))) (.seq (.tmp 15) (.tmp 2)))) (.postOf ⟨6, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))] (.tmp 2) (.int (.tmp 14)) (.tmp 15))))))))))))))))))))) (.and (.pre ⟨6, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨6, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))] .init (.int (.tmp 2)) (.tmp 3)) (.post (.tmp 3) [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop6_link⟩, trivial⟩)
    (fun _ _ ⟨«%result₁₅», hres, hf0, h⟩ => .intro n₀ (.intro «%result₁₅» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (1 : Int)) → ((∀ t2 : Store, True → (∀ t3 : Int, True → (∀ t4 : Int, True → ((loop6_sspec.pre [(Value.int n₀), (Value.int t3), (Value.int t4)] (t2)) → (∀ t5 : Int, (t5 = (n₀ + (1 : Int))) → ((((-2147483648 : Int) ≤ t5) ∧ (t5 ≤ (2147483647 : Int))) ∧ (∀ t6 : Int, ((t4 ≤ t5) → (t6 = (t3 + t4))) → (((t4 ≤ t5) → (((-2147483648 : Int) ≤ t6) ∧ (t6 ≤ (2147483647 : Int)))) ∧ (∀ t7 : Int, ((t4 ≤ t5) → (t7 = t6)) → (∀ t8 : Int, ((t4 ≤ t5) → (t8 = (t4 + (1 : Int)))) → (((t4 ≤ t5) → (((-2147483648 : Int) ≤ t8) ∧ (t8 ≤ (2147483647 : Int)))) ∧ (∀ t9 : Int, ((t4 ≤ t5) → (t9 = t8)) → (((t4 ≤ t5) → (loop6_sspec.pre [(Value.int n₀), (Value.int t7), (Value.int t9)] (t2))) ∧ (∀ t10 : Int, True → (∀ t11 : Store, ((t4 ≤ t5) → (loop6_sspec.post [(Value.int n₀), (Value.int t7), (Value.int t9)] (t2) (Value.int t10) (t11))) → (∀ t12 : Int, ((¬ (t4 ≤ t5)) → (t12 = t3)) → (∀ t13 : Int, ((¬ (t4 ≤ t5)) → (t13 = t4)) → (∀ t14 : Int, (((t4 ≤ t5) → (t14 = t10)) ∧ ((¬ (t4 ≤ t5)) → (t14 = t12))) → (∀ t15 : Store, (((t4 ≤ t5) → (t15 = t11)) ∧ ((¬ (t4 ≤ t5)) → (t15 = t2))) → (loop6_sspec.post [(Value.int n₀), (Value.int t3), (Value.int t4)] (t2) (Value.int t14) (t15))))))))))))))))))))) ∧ ((loop6_sspec.pre [(Value.int n₀), (Value.int t0), (Value.int t1)] (μ)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (loop6_sspec.post [(Value.int n₀), (Value.int t0), (Value.int t1)] (μ) (Value.int t2) (t3)) → (∃ («%result₁₅» : Int), (Value.int t2) = .int «%result₁₅» ∧ μ <+: t3 ∧ (isSInt32 «%result₁₅»)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop6_sspec, Vc.ofContract, Vc.splitEnv, loopContracts, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Int.reduceBEq, Bool.false_and, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₁₄_correct : sum₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum₁₄_fn]) (.cons .nil sum₁₄_body) (by simp)

/-- The contract of `sum`. -/
def sum₂₉_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₆ : Int), arg0 = .int n₁₆ ∧ (isSInt32 n₁₆) ∧ ((0 ≤ n₁₆) ∧ (n₁₆ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₆ : Int) (result₃₀ : Int), arg0 = .int n₁₆ ∧ res = .int result₃₀ ∧ (isSInt32 result₃₀)
      | _, _, _, _ => False }

/-- `let sum n = ...`, with its contract. -/
def sum₂₉_fn : RecFun where
  name := ⟨29, "sum"⟩
  recursive := false
  x := ⟨16, "n"⟩
  body := (.letin ⟨17, "s"⟩ (.int 0) (.letin ⟨18, "i"⟩ (.int 1) (.letrec ⟨22, "%loop"⟩ ⟨23, "i"⟩ (.lam ⟨24, "s"⟩ (.ite (.binop .le (.var ⟨23, "i"⟩) (.var ⟨16, "n"⟩)) (.letin ⟨26, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨24, "s"⟩) (.var ⟨23, "i"⟩)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨28, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨23, "i"⟩) (.int 1)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨22, "%loop"⟩) (.var ⟨28, "i"⟩)) (.var ⟨26, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨19, "i"⟩ (.var ⟨23, "i"⟩) (.letin ⟨20, "s"⟩ (.var ⟨24, "s"⟩) (.var ⟨20, "s"⟩)))))) (.app (.app (.var ⟨22, "%loop"⟩) (.var ⟨18, "i"⟩)) (.var ⟨17, "s"⟩)))))
  ρ := [(⟨14, "sum"⟩, sum₁₄_fn.clos)]
  spec := sum₂₉_spec

/-- The result of `sum` is an integer. -/
theorem sum₂₉_gives : sum₂₉_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sum₂₉_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `sum`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop22_sspec : FunSpec := Vc.ofContract loopContracts ⟨22, "%loop"⟩ [⟨16, "n"⟩]

/-- `loop22_sspec` says what the contract of the loop says. -/
theorem loop22_link :
    Vc.LocalLink loop22_sspec loopContracts ⟨22, "%loop"⟩ [⟨16, "n"⟩] [.int, .int] .int := by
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
theorem sum₂₉_body : sum₂₉_fn.BodyOk loopContracts [sum₂₉_fn, sum₁₄_fn] := by
  intro va μ ⟨n₁₆, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨16, "n"⟩, .int)] []
    (fun (result₃₀_v : Value) (μ' : Store) => ∃ (result₃₀ : Int), result₃₀_v = .int result₃₀ ∧ (isSInt32 result₃₀))
    [(⟨29, "sum"⟩, none), (⟨14, "sum"⟩, none)] [(⟨22, "%loop"⟩, loop22_sspec)] [(⟨22, "%loop"⟩, ⟨[⟨16, "n"⟩], [.int, .int], .int⟩)] true
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.forall_ .int (.eq (.tmp 1) (.lit 1)) (.and (.forall_ .store .tt (.forall_ .int .tt (.forall_ .int .tt (.imp (.pre ⟨22, "%loop"⟩ [(.int (.var ⟨16, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))] (.tmp 2)) (.forall_ .int (.imp (.le (.tmp 3) (.var ⟨16, "n"⟩)) (.eq (.tmp 5) (.add (.tmp 4) (.tmp 3)))) (.and (.imp (.le (.tmp 3) (.var ⟨16, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 5)) (.le (.tmp 5) (.lit 2147483647)))) (.forall_ .int (.imp (.le (.tmp 3) (.var ⟨16, "n"⟩)) (.eq (.tmp 6) (.tmp 5))) (.forall_ .int (.imp (.le (.tmp 3) (.var ⟨16, "n"⟩)) (.eq (.tmp 7) (.add (.tmp 3) (.lit 1)))) (.and (.imp (.le (.tmp 3) (.var ⟨16, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647)))) (.forall_ .int (.imp (.le (.tmp 3) (.var ⟨16, "n"⟩)) (.eq (.tmp 8) (.tmp 7))) (.and (.imp (.le (.tmp 3) (.var ⟨16, "n"⟩)) (.pre ⟨22, "%loop"⟩ [(.int (.var ⟨16, "n"⟩)), (.int (.tmp 8)), (.int (.tmp 6))] (.tmp 2))) (.forall_ .int .tt (.forall_ .store (.imp (.le (.tmp 3) (.var ⟨16, "n"⟩)) (.postOf ⟨22, "%loop"⟩ [(.int (.var ⟨16, "n"⟩)), (.int (.tmp 8)), (.int (.tmp 6))] (.tmp 2) (.int (.tmp 9)) (.tmp 10))) (.forall_ .int (.imp (.not (.le (.tmp 3) (.var ⟨16, "n"⟩))) (.eq (.tmp 11) (.tmp 3))) (.forall_ .int (.imp (.not (.le (.tmp 3) (.var ⟨16, "n"⟩))) (.eq (.tmp 12) (.tmp 4))) (.forall_ .int (.and (.imp (.le (.tmp 3) (.var ⟨16, "n"⟩)) (.eq (.tmp 13) (.tmp 9))) (.imp (.not (.le (.tmp 3) (.var ⟨16, "n"⟩))) (.eq (.tmp 13) (.tmp 12)))) (.forall_ .store (.and (.imp (.le (.tmp 3) (.var ⟨16, "n"⟩)) (.seq (.tmp 14) (.tmp 10))) (.imp (.not (.le (.tmp 3) (.var ⟨16, "n"⟩))) (.seq (.tmp 14) (.tmp 2)))) (.postOf ⟨22, "%loop"⟩ [(.int (.var ⟨16, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))] (.tmp 2) (.int (.tmp 13)) (.tmp 14))))))))))))))))))) (.and (.pre ⟨22, "%loop"⟩ [(.int (.var ⟨16, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨22, "%loop"⟩ [(.int (.var ⟨16, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0))] .init (.int (.tmp 2)) (.tmp 3)) (.post (.tmp 3) [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop22_link⟩, trivial⟩)
    (fun _ _ ⟨result₃₀, hres, h⟩ => .intro n₁₆ (.intro result₃₀ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (1 : Int)) → ((∀ t2 : Store, True → (∀ t3 : Int, True → (∀ t4 : Int, True → ((loop22_sspec.pre [(Value.int n₁₆), (Value.int t3), (Value.int t4)] (t2)) → (∀ t5 : Int, ((t3 ≤ n₁₆) → (t5 = (t4 + t3))) → (((t3 ≤ n₁₆) → (((-2147483648 : Int) ≤ t5) ∧ (t5 ≤ (2147483647 : Int)))) ∧ (∀ t6 : Int, ((t3 ≤ n₁₆) → (t6 = t5)) → (∀ t7 : Int, ((t3 ≤ n₁₆) → (t7 = (t3 + (1 : Int)))) → (((t3 ≤ n₁₆) → (((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int)))) ∧ (∀ t8 : Int, ((t3 ≤ n₁₆) → (t8 = t7)) → (((t3 ≤ n₁₆) → (loop22_sspec.pre [(Value.int n₁₆), (Value.int t8), (Value.int t6)] (t2))) ∧ (∀ t9 : Int, True → (∀ t10 : Store, ((t3 ≤ n₁₆) → (loop22_sspec.post [(Value.int n₁₆), (Value.int t8), (Value.int t6)] (t2) (Value.int t9) (t10))) → (∀ t11 : Int, ((¬ (t3 ≤ n₁₆)) → (t11 = t3)) → (∀ t12 : Int, ((¬ (t3 ≤ n₁₆)) → (t12 = t4)) → (∀ t13 : Int, (((t3 ≤ n₁₆) → (t13 = t9)) ∧ ((¬ (t3 ≤ n₁₆)) → (t13 = t12))) → (∀ t14 : Store, (((t3 ≤ n₁₆) → (t14 = t10)) ∧ ((¬ (t3 ≤ n₁₆)) → (t14 = t2))) → (loop22_sspec.post [(Value.int n₁₆), (Value.int t3), (Value.int t4)] (t2) (Value.int t13) (t14))))))))))))))))))) ∧ ((loop22_sspec.pre [(Value.int n₁₆), (Value.int t1), (Value.int t0)] (μ)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (loop22_sspec.post [(Value.int n₁₆), (Value.int t1), (Value.int t0)] (μ) (Value.int t2) (t3)) → (∃ (result₃₀ : Int), (Value.int t2) = .int result₃₀ ∧ (isSInt32 result₃₀)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop22_sspec, Vc.ofContract, Vc.splitEnv, loopContracts, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Int.reduceBEq, Bool.false_and, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₂₉_correct : sum₂₉_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum₂₉_fn, sum₁₄_fn]) (.cons (.cons .nil sum₁₄_body) sum₂₉_body) (by simp)

/-- The contract of `sum_equiv`. -/
def sum_equiv₃₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (n₀ : Int) (r₃₁ : Bool), μ <+: μ' ∧ arg0 = .int n₀ ∧ res = .bool r₃₁ ∧ (r₃₁ = true)
      | _, _, _, _ => False }

/-- `let sum_equiv n = ...`, with its contract. -/
def sum_equiv₃₂_fn : RecFun where
  name := ⟨32, "sum_equiv"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "i"⟩ (.int 1) (.letin ⟨16, "n"⟩ (.var ⟨0, "n"⟩) (.letin ⟨17, "s"⟩ (.int 0) (.letin ⟨18, "i"⟩ (.int 1) (.letrec ⟨35, "%loop"⟩ ⟨7, "s"⟩ (.lam ⟨8, "i"⟩ (.lam ⟨23, "i"⟩ (.lam ⟨24, "s"⟩ (.ite (.binop .le (.var ⟨8, "i"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "n"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.ite (.binop .le (.var ⟨23, "i"⟩) (.var ⟨16, "n"⟩)) (.letin ⟨11, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨7, "s"⟩) (.var ⟨8, "i"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨13, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "i"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨36, "s"⟩ (.var ⟨11, "s"⟩) (.letin ⟨37, "i"⟩ (.var ⟨13, "i"⟩) (.letin ⟨26, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨24, "s"⟩) (.var ⟨23, "i"⟩)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨28, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨23, "i"⟩) (.int 1)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨38, "i"⟩ (.var ⟨28, "i"⟩) (.letin ⟨39, "s"⟩ (.var ⟨26, "s"⟩) (.app (.app (.app (.app (.var ⟨35, "%loop"⟩) (.var ⟨36, "s"⟩)) (.var ⟨37, "i"⟩)) (.var ⟨38, "i"⟩)) (.var ⟨39, "s"⟩)))))))))))) (.assert (.bool false))) (.ite (.binop .le (.var ⟨23, "i"⟩) (.var ⟨16, "n"⟩)) (.assert (.bool false)) (.binop .eq (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨3, "s"⟩ (.var ⟨7, "s"⟩) (.letin ⟨4, "i"⟩ (.var ⟨8, "i"⟩) (.var ⟨3, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨19, "i"⟩ (.var ⟨23, "i"⟩) (.letin ⟨20, "s"⟩ (.var ⟨24, "s"⟩) (.var ⟨20, "s"⟩)))))))))) (.app (.app (.app (.app (.var ⟨35, "%loop"⟩) (.var ⟨1, "s"⟩)) (.var ⟨2, "i"⟩)) (.var ⟨18, "i"⟩)) (.var ⟨17, "s"⟩))))))))
  ρ := [(⟨29, "sum"⟩, sum₂₉_fn.clos), (⟨14, "sum"⟩, sum₁₄_fn.clos)]
  spec := sum_equiv₃₂_spec

/-- The result of `sum_equiv` is a boolean. -/
theorem sum_equiv₃₂_gives : sum_equiv₃₂_spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [sum_equiv₃₂_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract on the store of a loop of `sum_equiv`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop35_sspec : FunSpec := Vc.ofContract loopContracts ⟨35, "%loop"⟩ [⟨0, "n"⟩]

/-- `loop35_sspec` says what the contract of the loop says. -/
theorem loop35_link :
    Vc.LocalLink loop35_sspec loopContracts ⟨35, "%loop"⟩ [⟨0, "n"⟩] [.int, .int, .int, .int] .bool := by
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
theorem sum_equiv₃₂_body : sum_equiv₃₂_fn.BodyOk loopContracts [sum_equiv₃₂_fn, sum₂₉_fn, sum₁₄_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨0, "n"⟩, .int)] []
    (fun (r₃₁_v : Value) (μ' : Store) => ∃ (r₃₁ : Bool), r₃₁_v = .bool r₃₁ ∧ μ <+: μ' ∧ (r₃₁ = true))
    [(⟨32, "sum_equiv"⟩, none), (⟨29, "sum"⟩, none), (⟨14, "sum"⟩, none)] [(⟨35, "%loop"⟩, loop35_sspec)] [(⟨35, "%loop"⟩, ⟨[⟨0, "n"⟩], [.int, .int, .int, .int], .bool⟩)] false
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.forall_ .int (.eq (.tmp 1) (.lit 1)) (.forall_ .int (.eq (.tmp 2) (.var ⟨0, "n"⟩)) (.forall_ .int (.eq (.tmp 3) (.lit 0)) (.forall_ .int (.eq (.tmp 4) (.lit 1)) (.and (.forall_ .store .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.imp (.pre ⟨35, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5)) (.forall_ .int (.eq (.tmp 10) (.add (.var ⟨0, "n"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 10)) (.le (.tmp 10) (.lit 2147483647))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 11) (.add (.tmp 6) (.tmp 7))))) (.and (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 11)) (.le (.tmp 11) (.lit 2147483647))))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 12) (.tmp 11)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 13) (.add (.tmp 7) (.lit 1))))) (.and (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 13)) (.le (.tmp 13) (.lit 2147483647))))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 14) (.tmp 13)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 15) (.tmp 12)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 16) (.tmp 14)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 17) (.add (.tmp 9) (.tmp 8))))) (.and (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 17)) (.le (.tmp 17) (.lit 2147483647))))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 18) (.tmp 17)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 19) (.add (.tmp 8) (.lit 1))))) (.and (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 19)) (.le (.tmp 19) (.lit 2147483647))))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 20) (.tmp 19)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 21) (.tmp 20)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 22) (.tmp 18)))) (.and (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.pre ⟨35, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 15)), (.int (.tmp 16)), (.int (.tmp 21)), (.int (.tmp 22))] (.tmp 5)))) (.forall_ .bool .tt (.forall_ .store (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.postOf ⟨35, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 15)), (.int (.tmp 16)), (.int (.tmp 21)), (.int (.tmp 22))] (.tmp 5) (.bool (.tmp 23)) (.tmp 24)))) (.and (.imp (.le (.tmp 7) (.tmp 10)) (.not (.not (.le (.tmp 8) (.tmp 2))))) (.forall_ .store (.imp (.le (.tmp 7) (.tmp 10)) (.and (.imp (.le (.tmp 8) (.tmp 2)) (.seq (.tmp 25) (.tmp 24))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.seq (.tmp 25) (.tmp 5))))) (.and (.imp (.not (.le (.tmp 7) (.tmp 10))) (.not (.le (.tmp 8) (.tmp 2)))) (.forall_ .int (.imp (.not (.le (.tmp 7) (.tmp 10))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 26) (.tmp 6)))) (.forall_ .int (.imp (.not (.le (.tmp 7) (.tmp 10))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 27) (.tmp 7)))) (.forall_ .int (.imp (.not (.le (.tmp 7) (.tmp 10))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 28) (.tmp 8)))) (.forall_ .int (.imp (.not (.le (.tmp 7) (.tmp 10))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 29) (.tmp 9)))) (.forall_ .store (.and (.imp (.le (.tmp 7) (.tmp 10)) (.seq (.tmp 30) (.tmp 25))) (.imp (.not (.le (.tmp 7) (.tmp 10))) (.seq (.tmp 30) (.tmp 5)))) (.and (.imp (.or (.and (.le (.tmp 7) (.tmp 10)) (.isTrue (.tmp 23))) (.and (.not (.le (.tmp 7) (.tmp 10))) (.eq (.tmp 26) (.tmp 29)))) (.postOf ⟨35, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5) (.bool (.lit true)) (.tmp 30))) (.imp (.not (.or (.and (.le (.tmp 7) (.tmp 10)) (.isTrue (.tmp 23))) (.and (.not (.le (.tmp 7) (.tmp 10))) (.eq (.tmp 26) (.tmp 29))))) (.postOf ⟨35, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5) (.bool (.lit false)) (.tmp 30))))))))))))))))))))))))))))))))))))))) (.and (.pre ⟨35, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1)), (.int (.tmp 4)), (.int (.tmp 3))] .init) (.forall_ .bool .tt (.forall_ .store (.postOf ⟨35, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1)), (.int (.tmp 4)), (.int (.tmp 3))] .init (.bool (.tmp 5)) (.tmp 6)) (.and (.imp (.isTrue (.tmp 5)) (.post (.tmp 6) [(.bool (.lit true))])) (.imp (.not (.isTrue (.tmp 5))) (.post (.tmp 6) [(.bool (.lit false))]))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop35_link⟩, trivial⟩)
    (fun _ _ ⟨r₃₁, hres, hf0, h⟩ => .intro n₀ (.intro r₃₁ (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (1 : Int)) → (∀ t2 : Int, (t2 = n₀) → (∀ t3 : Int, (t3 = (0 : Int)) → (∀ t4 : Int, (t4 = (1 : Int)) → ((∀ t5 : Store, True → (∀ t6 : Int, True → (∀ t7 : Int, True → (∀ t8 : Int, True → (∀ t9 : Int, True → ((loop35_sspec.pre [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5)) → (∀ t10 : Int, (t10 = (n₀ + (1 : Int))) → ((((-2147483648 : Int) ≤ t10) ∧ (t10 ≤ (2147483647 : Int))) ∧ (∀ t11 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t11 = (t6 + t7)))) → (((t7 ≤ t10) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t11) ∧ (t11 ≤ (2147483647 : Int))))) ∧ (∀ t12 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t12 = t11))) → (∀ t13 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t13 = (t7 + (1 : Int))))) → (((t7 ≤ t10) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t13) ∧ (t13 ≤ (2147483647 : Int))))) ∧ (∀ t14 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t14 = t13))) → (∀ t15 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t15 = t12))) → (∀ t16 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t16 = t14))) → (∀ t17 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t17 = (t9 + t8)))) → (((t7 ≤ t10) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t17) ∧ (t17 ≤ (2147483647 : Int))))) ∧ (∀ t18 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t18 = t17))) → (∀ t19 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t19 = (t8 + (1 : Int))))) → (((t7 ≤ t10) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t19) ∧ (t19 ≤ (2147483647 : Int))))) ∧ (∀ t20 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t20 = t19))) → (∀ t21 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t21 = t20))) → (∀ t22 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t22 = t18))) → (((t7 ≤ t10) → ((t8 ≤ t2) → (loop35_sspec.pre [(Value.int n₀), (Value.int t15), (Value.int t16), (Value.int t21), (Value.int t22)] (t5)))) ∧ (∀ t23 : Bool, True → (∀ t24 : Store, ((t7 ≤ t10) → ((t8 ≤ t2) → (loop35_sspec.post [(Value.int n₀), (Value.int t15), (Value.int t16), (Value.int t21), (Value.int t22)] (t5) (Value.bool t23) (t24)))) → (((t7 ≤ t10) → (¬ (¬ (t8 ≤ t2)))) ∧ (∀ t25 : Store, ((t7 ≤ t10) → (((t8 ≤ t2) → (t25 = t24)) ∧ ((¬ (t8 ≤ t2)) → (t25 = t5)))) → (((¬ (t7 ≤ t10)) → (¬ (t8 ≤ t2))) ∧ (∀ t26 : Int, ((¬ (t7 ≤ t10)) → ((¬ (t8 ≤ t2)) → (t26 = t6))) → (∀ t27 : Int, ((¬ (t7 ≤ t10)) → ((¬ (t8 ≤ t2)) → (t27 = t7))) → (∀ t28 : Int, ((¬ (t7 ≤ t10)) → ((¬ (t8 ≤ t2)) → (t28 = t8))) → (∀ t29 : Int, ((¬ (t7 ≤ t10)) → ((¬ (t8 ≤ t2)) → (t29 = t9))) → (∀ t30 : Store, (((t7 ≤ t10) → (t30 = t25)) ∧ ((¬ (t7 ≤ t10)) → (t30 = t5))) → (((((t7 ≤ t10) ∧ (t23 = true)) ∨ ((¬ (t7 ≤ t10)) ∧ (t26 = t29))) → (loop35_sspec.post [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5) (Value.bool true) (t30))) ∧ ((¬ (((t7 ≤ t10) ∧ (t23 = true)) ∨ ((¬ (t7 ≤ t10)) ∧ (t26 = t29)))) → (loop35_sspec.post [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5) (Value.bool false) (t30))))))))))))))))))))))))))))))))))))))) ∧ ((loop35_sspec.pre [(Value.int n₀), (Value.int t0), (Value.int t1), (Value.int t4), (Value.int t3)] (μ)) ∧ (∀ t5 : Bool, True → (∀ t6 : Store, (loop35_sspec.post [(Value.int n₀), (Value.int t0), (Value.int t1), (Value.int t4), (Value.int t3)] (μ) (Value.bool t5) (t6)) → (((t5 = true) → (∃ (r₃₁ : Bool), (Value.bool true) = .bool r₃₁ ∧ μ <+: t6 ∧ (r₃₁ = true))) ∧ ((¬ (t5 = true)) → (∃ (r₃₁ : Bool), (Value.bool false) = .bool r₃₁ ∧ μ <+: t6 ∧ (r₃₁ = true))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop35_sspec, Vc.ofContract, Vc.splitEnv, loopContracts, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Int.reduceBEq, Bool.false_and, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hpre ⊢
  all_goals split_omega

/-- `sum_equiv` meets its contract: every call of `sum_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_equiv₃₂_correct : sum_equiv₃₂_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum_equiv₃₂_fn, sum₂₉_fn, sum₁₄_fn]) (.cons (.cons (.cons .nil sum₁₄_body) sum₂₉_body) sum_equiv₃₂_body) (by simp)

/-- The contract of `sum_requires_a_b`. -/
def sum_requires_a_b₃₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (n₀ : Int), μ <+: μ' ∧ arg0 = .int n₀ ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _, _, _ => False }

/-- `let sum_requires_a_b n = ...`, with its contract. -/
def sum_requires_a_b₃₃_fn : RecFun where
  name := ⟨33, "sum_requires_a_b"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := .unit
  ρ := [(⟨32, "sum_equiv"⟩, sum_equiv₃₂_fn.clos), (⟨29, "sum"⟩, sum₂₉_fn.clos), (⟨14, "sum"⟩, sum₁₄_fn.clos)]
  spec := sum_requires_a_b₃₃_spec

/-- The proof obligation of `sum_requires_a_b`. If the proof fails, write one by hand. -/
theorem sum_requires_a_b₃₃_body : sum_requires_a_b₃₃_fn.BodyOk loopContracts [sum_requires_a_b₃₃_fn, sum_equiv₃₂_fn, sum₂₉_fn, sum₁₄_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [(⟨0, "n"⟩, .int)] []
    (fun μ' : Store => μ <+: μ' ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)))
    [(⟨33, "sum_requires_a_b"⟩, none), (⟨32, "sum_equiv"⟩, none), (⟨29, "sum"⟩, none), (⟨14, "sum"⟩, none)] [] []
    (.post .init [])
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨hf0, h⟩ => .intro n₀ (⟨hf0, rfl, h⟩))
  kernel_show ((μ <+: μ ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum_requires_a_b` meets its contract: every call of `sum_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_requires_a_b₃₃_correct : sum_requires_a_b₃₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum_requires_a_b₃₃_fn, sum_equiv₃₂_fn, sum₂₉_fn, sum₁₄_fn]) (.cons (.cons (.cons (.cons .nil sum₁₄_body) sum₂₉_body) sum_equiv₃₂_body) sum_requires_a_b₃₃_body) (by simp)

/-- The contract of `sum_requires_b_a`. -/
def sum_requires_b_a₃₄_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (n₀ : Int), μ <+: μ' ∧ arg0 = .int n₀ ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _, _, _ => False }

/-- `let sum_requires_b_a n = ...`, with its contract. -/
def sum_requires_b_a₃₄_fn : RecFun where
  name := ⟨34, "sum_requires_b_a"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := .unit
  ρ := [(⟨33, "sum_requires_a_b"⟩, sum_requires_a_b₃₃_fn.clos), (⟨32, "sum_equiv"⟩, sum_equiv₃₂_fn.clos), (⟨29, "sum"⟩, sum₂₉_fn.clos), (⟨14, "sum"⟩, sum₁₄_fn.clos)]
  spec := sum_requires_b_a₃₄_spec

/-- The proof obligation of `sum_requires_b_a`. If the proof fails, write one by hand. -/
theorem sum_requires_b_a₃₄_body : sum_requires_b_a₃₄_fn.BodyOk loopContracts [sum_requires_b_a₃₄_fn, sum_requires_a_b₃₃_fn, sum_equiv₃₂_fn, sum₂₉_fn, sum₁₄_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [(⟨0, "n"⟩, .int)] []
    (fun μ' : Store => μ <+: μ' ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)))
    [(⟨34, "sum_requires_b_a"⟩, none), (⟨33, "sum_requires_a_b"⟩, none), (⟨32, "sum_equiv"⟩, none), (⟨29, "sum"⟩, none), (⟨14, "sum"⟩, none)] [] []
    (.post .init [])
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨hf0, h⟩ => .intro n₀ (⟨hf0, rfl, h⟩))
  kernel_show ((μ <+: μ ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum_requires_b_a` meets its contract: every call of `sum_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_requires_b_a₃₄_correct : sum_requires_b_a₃₄_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum_requires_b_a₃₄_fn, sum_requires_a_b₃₃_fn, sum_equiv₃₂_fn, sum₂₉_fn, sum₁₄_fn]) (.cons (.cons (.cons (.cons (.cons .nil sum₁₄_body) sum₂₉_body) sum_equiv₃₂_body) sum_requires_a_b₃₃_body) sum_requires_b_a₃₄_body) (by simp)

/-- The contract of `sum_loops1`. -/
def sum_loops1₄₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (n₀ : Int), μ <+: μ' ∧ arg0 = .int n₀ ∧ True
      | _, _, _, _ => False }

/-- `let sum_loops1 n = ...`, with its contract. -/
def sum_loops1₄₁_fn : RecFun where
  name := ⟨41, "sum_loops1"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨-1, "_"⟩ (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "i"⟩ (.int 1) (.letin ⟨16, "n"⟩ (.var ⟨0, "n"⟩) (.letin ⟨17, "s"⟩ (.int 0) (.letin ⟨18, "i"⟩ (.int 1) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨7, "s"⟩ (.var ⟨1, "s"⟩) (.letin ⟨8, "i"⟩ (.var ⟨2, "i"⟩) (.letin ⟨23, "i"⟩ (.var ⟨18, "i"⟩) (.letin ⟨24, "s"⟩ (.var ⟨17, "s"⟩) (.assert (.ite (.binop .eq (.var ⟨7, "s"⟩) (.var ⟨24, "s"⟩)) (.ite (.binop .eq (.var ⟨8, "i"⟩) (.var ⟨23, "i"⟩)) (.ite (.binop .le (.int 1) (.var ⟨23, "i"⟩)) (.ite (.binop .le (.var ⟨23, "i"⟩) (.binop .add (.var ⟨0, "n"⟩) (.int 1))) (.ite (.binop .le (.int 0) (.var ⟨24, "s"⟩)) (.binop .le (.var ⟨24, "s"⟩) (.binop .mul (.int 1000) (.var ⟨23, "i"⟩))) (.bool false)) (.bool false)) (.bool false)) (.bool false)) (.bool false))))))))))))) .unit)
  ρ := [(⟨34, "sum_requires_b_a"⟩, sum_requires_b_a₃₄_fn.clos), (⟨33, "sum_requires_a_b"⟩, sum_requires_a_b₃₃_fn.clos), (⟨32, "sum_equiv"⟩, sum_equiv₃₂_fn.clos), (⟨29, "sum"⟩, sum₂₉_fn.clos), (⟨14, "sum"⟩, sum₁₄_fn.clos)]
  spec := sum_loops1₄₁_spec

/-- The proof obligation of `sum_loops1`. If the proof fails, write one by hand. -/
theorem sum_loops1₄₁_body : sum_loops1₄₁_fn.BodyOk loopContracts [sum_loops1₄₁_fn, sum_requires_b_a₃₄_fn, sum_requires_a_b₃₃_fn, sum_equiv₃₂_fn, sum₂₉_fn, sum₁₄_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [(⟨0, "n"⟩, .int)] []
    (fun μ' : Store => μ <+: μ' ∧ True)
    [(⟨41, "sum_loops1"⟩, none), (⟨34, "sum_requires_b_a"⟩, none), (⟨33, "sum_requires_a_b"⟩, none), (⟨32, "sum_equiv"⟩, none), (⟨29, "sum"⟩, none), (⟨14, "sum"⟩, none)] [] []
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.forall_ .int (.eq (.tmp 1) (.lit 1)) (.forall_ .int (.eq (.tmp 2) (.var ⟨0, "n"⟩)) (.forall_ .int (.eq (.tmp 3) (.lit 0)) (.forall_ .int (.eq (.tmp 4) (.lit 1)) (.forall_ .int (.eq (.tmp 5) (.tmp 0)) (.forall_ .int (.eq (.tmp 6) (.tmp 1)) (.forall_ .int (.eq (.tmp 7) (.tmp 4)) (.forall_ .int (.eq (.tmp 8) (.tmp 3)) (.and (.and (.eq (.tmp 5) (.tmp 8)) (.and (.eq (.tmp 6) (.tmp 7)) (.and (.le (.lit 1) (.tmp 7)) (.and (.le (.tmp 7) (.add (.var ⟨0, "n"⟩) (.lit 1))) (.and (.le (.lit 0) (.tmp 8)) (.le (.tmp 8) (.mul (.lit 1000) (.tmp 7)))))))) (.post .init [])))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨hf0, h⟩ => .intro n₀ (⟨hf0, rfl, h⟩))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (1 : Int)) → (∀ t2 : Int, (t2 = n₀) → (∀ t3 : Int, (t3 = (0 : Int)) → (∀ t4 : Int, (t4 = (1 : Int)) → (∀ t5 : Int, (t5 = t0) → (∀ t6 : Int, (t6 = t1) → (∀ t7 : Int, (t7 = t4) → (∀ t8 : Int, (t8 = t3) → (((t5 = t8) ∧ ((t6 = t7) ∧ (((1 : Int) ≤ t7) ∧ ((t7 ≤ (n₀ + (1 : Int))) ∧ (((0 : Int) ≤ t8) ∧ (t8 ≤ ((1000 : Int) * t7))))))) ∧ (μ <+: μ ∧ True))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum_loops1` meets its contract: every call of `sum_loops1` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_loops1₄₁_correct : sum_loops1₄₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum_loops1₄₁_fn, sum_requires_b_a₃₄_fn, sum_requires_a_b₃₃_fn, sum_equiv₃₂_fn, sum₂₉_fn, sum₁₄_fn]) (.cons (.cons (.cons (.cons (.cons (.cons .nil sum₁₄_body) sum₂₉_body) sum_equiv₃₂_body) sum_requires_a_b₃₃_body) sum_requires_b_a₃₄_body) sum_loops1₄₁_body) (by simp)

/-- The contract of `sum_loops2`. -/
def sum_loops2₄₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (n₀ : Int), μ <+: μ' ∧ arg0 = .int n₀ ∧ True
      | _, _, _, _ => False }

/-- `let sum_loops2 n = ...`, with its contract. -/
def sum_loops2₄₃_fn : RecFun where
  name := ⟨43, "sum_loops2"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨-1, "_"⟩ (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "i"⟩ (.int 1) (.letin ⟨16, "n"⟩ (.var ⟨0, "n"⟩) (.letin ⟨17, "s"⟩ (.int 0) (.letin ⟨18, "i"⟩ (.int 1) (.letrec ⟨44, "%loop"⟩ ⟨7, "s"⟩ (.lam ⟨8, "i"⟩ (.lam ⟨23, "i"⟩ (.lam ⟨24, "s"⟩ (.ite (.binop .le (.var ⟨8, "i"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "n"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.ite (.binop .le (.var ⟨23, "i"⟩) (.var ⟨16, "n"⟩)) (.letin ⟨11, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨7, "s"⟩) (.var ⟨8, "i"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨13, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "i"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨36, "s"⟩ (.var ⟨11, "s"⟩) (.letin ⟨37, "i"⟩ (.var ⟨13, "i"⟩) (.letin ⟨26, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨24, "s"⟩) (.var ⟨23, "i"⟩)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨28, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨23, "i"⟩) (.int 1)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨38, "i"⟩ (.var ⟨28, "i"⟩) (.letin ⟨39, "s"⟩ (.var ⟨26, "s"⟩) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨7, "s"⟩ (.var ⟨36, "s"⟩) (.letin ⟨8, "i"⟩ (.var ⟨37, "i"⟩) (.letin ⟨23, "i"⟩ (.var ⟨38, "i"⟩) (.letin ⟨24, "s"⟩ (.var ⟨39, "s"⟩) (.assert (.ite (.binop .eq (.var ⟨7, "s"⟩) (.var ⟨24, "s"⟩)) (.ite (.binop .eq (.var ⟨8, "i"⟩) (.var ⟨23, "i"⟩)) (.ite (.binop .le (.int 1) (.var ⟨23, "i"⟩)) (.ite (.binop .le (.var ⟨23, "i"⟩) (.binop .add (.var ⟨0, "n"⟩) (.int 1))) (.ite (.binop .le (.int 0) (.var ⟨24, "s"⟩)) (.binop .le (.var ⟨24, "s"⟩) (.binop .mul (.int 1000) (.var ⟨23, "i"⟩))) (.bool false)) (.bool false)) (.bool false)) (.bool false)) (.bool false)))))))))))))))))) .unit) .unit)))) .unit)))))) .unit)
  ρ := [(⟨41, "sum_loops1"⟩, sum_loops1₄₁_fn.clos), (⟨34, "sum_requires_b_a"⟩, sum_requires_b_a₃₄_fn.clos), (⟨33, "sum_requires_a_b"⟩, sum_requires_a_b₃₃_fn.clos), (⟨32, "sum_equiv"⟩, sum_equiv₃₂_fn.clos), (⟨29, "sum"⟩, sum₂₉_fn.clos), (⟨14, "sum"⟩, sum₁₄_fn.clos)]
  spec := sum_loops2₄₃_spec

/-- The contract on the store of a loop of `sum_loops2`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop44_sspec : FunSpec := Vc.ofContract loopContracts ⟨44, "%loop"⟩ [⟨0, "n"⟩]

/-- `loop44_sspec` says what the contract of the loop says. -/
theorem loop44_link :
    Vc.LocalLink loop44_sspec loopContracts ⟨44, "%loop"⟩ [⟨0, "n"⟩] [.int, .int, .int, .int] .val := by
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
theorem sum_loops2₄₃_body : sum_loops2₄₃_fn.BodyOk loopContracts [sum_loops2₄₃_fn, sum_loops1₄₁_fn, sum_requires_b_a₃₄_fn, sum_requires_a_b₃₃_fn, sum_equiv₃₂_fn, sum₂₉_fn, sum₁₄_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [(⟨0, "n"⟩, .int)] []
    (fun μ' : Store => μ <+: μ' ∧ True)
    [(⟨43, "sum_loops2"⟩, none), (⟨41, "sum_loops1"⟩, none), (⟨34, "sum_requires_b_a"⟩, none), (⟨33, "sum_requires_a_b"⟩, none), (⟨32, "sum_equiv"⟩, none), (⟨29, "sum"⟩, none), (⟨14, "sum"⟩, none)] [(⟨44, "%loop"⟩, loop44_sspec)] [(⟨44, "%loop"⟩, ⟨[⟨0, "n"⟩], [.int, .int, .int, .int], .val⟩)]
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.forall_ .int (.eq (.tmp 1) (.lit 1)) (.forall_ .int (.eq (.tmp 2) (.var ⟨0, "n"⟩)) (.forall_ .int (.eq (.tmp 3) (.lit 0)) (.forall_ .int (.eq (.tmp 4) (.lit 1)) (.and (.forall_ .store .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.imp (.pre ⟨44, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5)) (.forall_ .int (.eq (.tmp 10) (.add (.var ⟨0, "n"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 10)) (.le (.tmp 10) (.lit 2147483647))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 11) (.add (.tmp 6) (.tmp 7))))) (.and (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 11)) (.le (.tmp 11) (.lit 2147483647))))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 12) (.tmp 11)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 13) (.add (.tmp 7) (.lit 1))))) (.and (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 13)) (.le (.tmp 13) (.lit 2147483647))))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 14) (.tmp 13)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 15) (.tmp 12)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 16) (.tmp 14)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 17) (.add (.tmp 9) (.tmp 8))))) (.and (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 17)) (.le (.tmp 17) (.lit 2147483647))))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 18) (.tmp 17)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 19) (.add (.tmp 8) (.lit 1))))) (.and (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 19)) (.le (.tmp 19) (.lit 2147483647))))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 20) (.tmp 19)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 21) (.tmp 20)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 22) (.tmp 18)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 23) (.tmp 15)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 24) (.tmp 16)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 25) (.tmp 21)))) (.forall_ .int (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.eq (.tmp 26) (.tmp 22)))) (.and (.imp (.le (.tmp 7) (.tmp 10)) (.imp (.le (.tmp 8) (.tmp 2)) (.and (.eq (.tmp 23) (.tmp 26)) (.and (.eq (.tmp 24) (.tmp 25)) (.and (.le (.lit 1) (.tmp 25)) (.and (.le (.tmp 25) (.add (.var ⟨0, "n"⟩) (.lit 1))) (.and (.le (.lit 0) (.tmp 26)) (.le (.tmp 26) (.mul (.lit 1000) (.tmp 25)))))))))) (.postOf ⟨44, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5) .unit (.tmp 5))))))))))))))))))))))))))))))) (.post .init [])))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop44_link⟩, trivial⟩)
    (fun _ _ ⟨hf0, h⟩ => .intro n₀ (⟨hf0, rfl, h⟩))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (1 : Int)) → (∀ t2 : Int, (t2 = n₀) → (∀ t3 : Int, (t3 = (0 : Int)) → (∀ t4 : Int, (t4 = (1 : Int)) → ((∀ t5 : Store, True → (∀ t6 : Int, True → (∀ t7 : Int, True → (∀ t8 : Int, True → (∀ t9 : Int, True → ((loop44_sspec.pre [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5)) → (∀ t10 : Int, (t10 = (n₀ + (1 : Int))) → ((((-2147483648 : Int) ≤ t10) ∧ (t10 ≤ (2147483647 : Int))) ∧ (∀ t11 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t11 = (t6 + t7)))) → (((t7 ≤ t10) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t11) ∧ (t11 ≤ (2147483647 : Int))))) ∧ (∀ t12 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t12 = t11))) → (∀ t13 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t13 = (t7 + (1 : Int))))) → (((t7 ≤ t10) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t13) ∧ (t13 ≤ (2147483647 : Int))))) ∧ (∀ t14 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t14 = t13))) → (∀ t15 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t15 = t12))) → (∀ t16 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t16 = t14))) → (∀ t17 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t17 = (t9 + t8)))) → (((t7 ≤ t10) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t17) ∧ (t17 ≤ (2147483647 : Int))))) ∧ (∀ t18 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t18 = t17))) → (∀ t19 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t19 = (t8 + (1 : Int))))) → (((t7 ≤ t10) → ((t8 ≤ t2) → (((-2147483648 : Int) ≤ t19) ∧ (t19 ≤ (2147483647 : Int))))) ∧ (∀ t20 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t20 = t19))) → (∀ t21 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t21 = t20))) → (∀ t22 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t22 = t18))) → (∀ t23 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t23 = t15))) → (∀ t24 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t24 = t16))) → (∀ t25 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t25 = t21))) → (∀ t26 : Int, ((t7 ≤ t10) → ((t8 ≤ t2) → (t26 = t22))) → (((t7 ≤ t10) → ((t8 ≤ t2) → ((t23 = t26) ∧ ((t24 = t25) ∧ (((1 : Int) ≤ t25) ∧ ((t25 ≤ (n₀ + (1 : Int))) ∧ (((0 : Int) ≤ t26) ∧ (t26 ≤ ((1000 : Int) * t25))))))))) ∧ (loop44_sspec.post [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5) Value.unit (t5))))))))))))))))))))))))))))))) ∧ (μ <+: μ ∧ True))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop44_sspec, Vc.ofContract, Vc.splitEnv, loopContracts, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Int.reduceBEq, Bool.false_and, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum_loops2` meets its contract: every call of `sum_loops2` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_loops2₄₃_correct : sum_loops2₄₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum_loops2₄₃_fn, sum_loops1₄₁_fn, sum_requires_b_a₃₄_fn, sum_requires_a_b₃₃_fn, sum_equiv₃₂_fn, sum₂₉_fn, sum₁₄_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil sum₁₄_body) sum₂₉_body) sum_equiv₃₂_body) sum_requires_a_b₃₃_body) sum_requires_b_a₃₄_body) sum_loops1₄₁_body) sum_loops2₄₃_body) (by simp)

/-- The contract of `sum_loops3`. -/
def sum_loops3₄₅_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (n₀ : Int), μ <+: μ' ∧ arg0 = .int n₀ ∧ True
      | _, _, _, _ => False }

/-- `let sum_loops3 n = ...`, with its contract. -/
def sum_loops3₄₅_fn : RecFun where
  name := ⟨45, "sum_loops3"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨-1, "_"⟩ (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "i"⟩ (.int 1) (.letin ⟨16, "n"⟩ (.var ⟨0, "n"⟩) (.letin ⟨17, "s"⟩ (.int 0) (.letin ⟨18, "i"⟩ (.int 1) (.letrec ⟨46, "%loop"⟩ ⟨7, "s"⟩ (.lam ⟨8, "i"⟩ (.lam ⟨23, "i"⟩ (.lam ⟨24, "s"⟩ (.ite (.binop .le (.var ⟨8, "i"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "n"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.ite (.binop .le (.var ⟨23, "i"⟩) (.var ⟨16, "n"⟩)) .unit (.assert (.bool false))) (.ite (.binop .le (.var ⟨23, "i"⟩) (.var ⟨16, "n"⟩)) (.assert (.bool false)) .unit))))) .unit)))))) .unit)
  ρ := [(⟨43, "sum_loops2"⟩, sum_loops2₄₃_fn.clos), (⟨41, "sum_loops1"⟩, sum_loops1₄₁_fn.clos), (⟨34, "sum_requires_b_a"⟩, sum_requires_b_a₃₄_fn.clos), (⟨33, "sum_requires_a_b"⟩, sum_requires_a_b₃₃_fn.clos), (⟨32, "sum_equiv"⟩, sum_equiv₃₂_fn.clos), (⟨29, "sum"⟩, sum₂₉_fn.clos), (⟨14, "sum"⟩, sum₁₄_fn.clos)]
  spec := sum_loops3₄₅_spec

/-- The contract on the store of a loop of `sum_loops3`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop46_sspec : FunSpec := Vc.ofContract loopContracts ⟨46, "%loop"⟩ [⟨0, "n"⟩]

/-- `loop46_sspec` says what the contract of the loop says. -/
theorem loop46_link :
    Vc.LocalLink loop46_sspec loopContracts ⟨46, "%loop"⟩ [⟨0, "n"⟩] [.int, .int, .int, .int] .val := by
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
theorem sum_loops3₄₅_body : sum_loops3₄₅_fn.BodyOk loopContracts [sum_loops3₄₅_fn, sum_loops2₄₃_fn, sum_loops1₄₁_fn, sum_requires_b_a₃₄_fn, sum_requires_a_b₃₃_fn, sum_equiv₃₂_fn, sum₂₉_fn, sum₁₄_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [(⟨0, "n"⟩, .int)] []
    (fun μ' : Store => μ <+: μ' ∧ True)
    [(⟨45, "sum_loops3"⟩, none), (⟨43, "sum_loops2"⟩, none), (⟨41, "sum_loops1"⟩, none), (⟨34, "sum_requires_b_a"⟩, none), (⟨33, "sum_requires_a_b"⟩, none), (⟨32, "sum_equiv"⟩, none), (⟨29, "sum"⟩, none), (⟨14, "sum"⟩, none)] [(⟨46, "%loop"⟩, loop46_sspec)] [(⟨46, "%loop"⟩, ⟨[⟨0, "n"⟩], [.int, .int, .int, .int], .val⟩)]
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.forall_ .int (.eq (.tmp 1) (.lit 1)) (.forall_ .int (.eq (.tmp 2) (.var ⟨0, "n"⟩)) (.forall_ .int (.eq (.tmp 3) (.lit 0)) (.forall_ .int (.eq (.tmp 4) (.lit 1)) (.and (.forall_ .store .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.imp (.pre ⟨46, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5)) (.forall_ .int (.eq (.tmp 10) (.add (.var ⟨0, "n"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 10)) (.le (.tmp 10) (.lit 2147483647))) (.and (.imp (.le (.tmp 7) (.tmp 10)) (.not (.not (.le (.tmp 8) (.tmp 2))))) (.and (.imp (.not (.le (.tmp 7) (.tmp 10))) (.not (.le (.tmp 8) (.tmp 2)))) (.postOf ⟨46, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5) .unit (.tmp 5)))))))))))) (.post .init [])))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop46_link⟩, trivial⟩)
    (fun _ _ ⟨hf0, h⟩ => .intro n₀ (⟨hf0, rfl, h⟩))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (1 : Int)) → (∀ t2 : Int, (t2 = n₀) → (∀ t3 : Int, (t3 = (0 : Int)) → (∀ t4 : Int, (t4 = (1 : Int)) → ((∀ t5 : Store, True → (∀ t6 : Int, True → (∀ t7 : Int, True → (∀ t8 : Int, True → (∀ t9 : Int, True → ((loop46_sspec.pre [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5)) → (∀ t10 : Int, (t10 = (n₀ + (1 : Int))) → ((((-2147483648 : Int) ≤ t10) ∧ (t10 ≤ (2147483647 : Int))) ∧ (((t7 ≤ t10) → (¬ (¬ (t8 ≤ t2)))) ∧ (((¬ (t7 ≤ t10)) → (¬ (t8 ≤ t2))) ∧ (loop46_sspec.post [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5) Value.unit (t5)))))))))))) ∧ (μ <+: μ ∧ True))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop46_sspec, Vc.ofContract, Vc.splitEnv, loopContracts, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Int.reduceBEq, Bool.false_and, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum_loops3` meets its contract: every call of `sum_loops3` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_loops3₄₅_correct : sum_loops3₄₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum_loops3₄₅_fn, sum_loops2₄₃_fn, sum_loops1₄₁_fn, sum_requires_b_a₃₄_fn, sum_requires_a_b₃₃_fn, sum_equiv₃₂_fn, sum₂₉_fn, sum₁₄_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil sum₁₄_body) sum₂₉_body) sum_equiv₃₂_body) sum_requires_a_b₃₃_body) sum_requires_b_a₃₄_body) sum_loops1₄₁_body) sum_loops2₄₃_body) sum_loops3₄₅_body) (by simp)

/-- The contract of `sum_loops4`. -/
def sum_loops4₄₇_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (n₀ : Int), μ <+: μ' ∧ arg0 = .int n₀ ∧ True
      | _, _, _, _ => False }

/-- `let sum_loops4 n = ...`, with its contract. -/
def sum_loops4₄₇_fn : RecFun where
  name := ⟨47, "sum_loops4"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨-1, "_"⟩ (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "i"⟩ (.int 1) (.letin ⟨16, "n"⟩ (.var ⟨0, "n"⟩) (.letin ⟨17, "s"⟩ (.int 0) (.letin ⟨18, "i"⟩ (.int 1) (.letrec ⟨48, "%loop"⟩ ⟨7, "s"⟩ (.lam ⟨8, "i"⟩ (.lam ⟨23, "i"⟩ (.lam ⟨24, "s"⟩ (.ite (.binop .le (.var ⟨8, "i"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "n"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit (.ite (.binop .le (.var ⟨23, "i"⟩) (.var ⟨16, "n"⟩)) .unit (.assert (.binop .eq (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨3, "s"⟩ (.var ⟨7, "s"⟩) (.letin ⟨4, "i"⟩ (.var ⟨8, "i"⟩) (.var ⟨3, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨19, "i"⟩ (.var ⟨23, "i"⟩) (.letin ⟨20, "s"⟩ (.var ⟨24, "s"⟩) (.var ⟨20, "s"⟩))))))))))) .unit)))))) .unit)
  ρ := [(⟨45, "sum_loops3"⟩, sum_loops3₄₅_fn.clos), (⟨43, "sum_loops2"⟩, sum_loops2₄₃_fn.clos), (⟨41, "sum_loops1"⟩, sum_loops1₄₁_fn.clos), (⟨34, "sum_requires_b_a"⟩, sum_requires_b_a₃₄_fn.clos), (⟨33, "sum_requires_a_b"⟩, sum_requires_a_b₃₃_fn.clos), (⟨32, "sum_equiv"⟩, sum_equiv₃₂_fn.clos), (⟨29, "sum"⟩, sum₂₉_fn.clos), (⟨14, "sum"⟩, sum₁₄_fn.clos)]
  spec := sum_loops4₄₇_spec

/-- The contract on the store of a loop of `sum_loops4`, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop48_sspec : FunSpec := Vc.ofContract loopContracts ⟨48, "%loop"⟩ [⟨0, "n"⟩]

/-- `loop48_sspec` says what the contract of the loop says. -/
theorem loop48_link :
    Vc.LocalLink loop48_sspec loopContracts ⟨48, "%loop"⟩ [⟨0, "n"⟩] [.int, .int, .int, .int] .val := by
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
theorem sum_loops4₄₇_body : sum_loops4₄₇_fn.BodyOk loopContracts [sum_loops4₄₇_fn, sum_loops3₄₅_fn, sum_loops2₄₃_fn, sum_loops1₄₁_fn, sum_requires_b_a₃₄_fn, sum_requires_a_b₃₃_fn, sum_equiv₃₂_fn, sum₂₉_fn, sum₁₄_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [(⟨0, "n"⟩, .int)] []
    (fun μ' : Store => μ <+: μ' ∧ True)
    [(⟨47, "sum_loops4"⟩, none), (⟨45, "sum_loops3"⟩, none), (⟨43, "sum_loops2"⟩, none), (⟨41, "sum_loops1"⟩, none), (⟨34, "sum_requires_b_a"⟩, none), (⟨33, "sum_requires_a_b"⟩, none), (⟨32, "sum_equiv"⟩, none), (⟨29, "sum"⟩, none), (⟨14, "sum"⟩, none)] [(⟨48, "%loop"⟩, loop48_sspec)] [(⟨48, "%loop"⟩, ⟨[⟨0, "n"⟩], [.int, .int, .int, .int], .val⟩)]
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.forall_ .int (.eq (.tmp 1) (.lit 1)) (.forall_ .int (.eq (.tmp 2) (.var ⟨0, "n"⟩)) (.forall_ .int (.eq (.tmp 3) (.lit 0)) (.forall_ .int (.eq (.tmp 4) (.lit 1)) (.and (.forall_ .store .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.forall_ .int .tt (.imp (.pre ⟨48, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5)) (.forall_ .int (.eq (.tmp 10) (.add (.var ⟨0, "n"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 10)) (.le (.tmp 10) (.lit 2147483647))) (.forall_ .int (.imp (.not (.le (.tmp 7) (.tmp 10))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 11) (.tmp 6)))) (.forall_ .int (.imp (.not (.le (.tmp 7) (.tmp 10))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 12) (.tmp 7)))) (.forall_ .int (.imp (.not (.le (.tmp 7) (.tmp 10))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 13) (.tmp 8)))) (.forall_ .int (.imp (.not (.le (.tmp 7) (.tmp 10))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 14) (.tmp 9)))) (.and (.imp (.not (.le (.tmp 7) (.tmp 10))) (.imp (.not (.le (.tmp 8) (.tmp 2))) (.eq (.tmp 11) (.tmp 14)))) (.postOf ⟨48, "%loop"⟩ [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 9))] (.tmp 5) .unit (.tmp 5))))))))))))))) (.post .init [])))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, loop48_link⟩, trivial⟩)
    (fun _ _ ⟨hf0, h⟩ => .intro n₀ (⟨hf0, rfl, h⟩))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (1 : Int)) → (∀ t2 : Int, (t2 = n₀) → (∀ t3 : Int, (t3 = (0 : Int)) → (∀ t4 : Int, (t4 = (1 : Int)) → ((∀ t5 : Store, True → (∀ t6 : Int, True → (∀ t7 : Int, True → (∀ t8 : Int, True → (∀ t9 : Int, True → ((loop48_sspec.pre [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5)) → (∀ t10 : Int, (t10 = (n₀ + (1 : Int))) → ((((-2147483648 : Int) ≤ t10) ∧ (t10 ≤ (2147483647 : Int))) ∧ (∀ t11 : Int, ((¬ (t7 ≤ t10)) → ((¬ (t8 ≤ t2)) → (t11 = t6))) → (∀ t12 : Int, ((¬ (t7 ≤ t10)) → ((¬ (t8 ≤ t2)) → (t12 = t7))) → (∀ t13 : Int, ((¬ (t7 ≤ t10)) → ((¬ (t8 ≤ t2)) → (t13 = t8))) → (∀ t14 : Int, ((¬ (t7 ≤ t10)) → ((¬ (t8 ≤ t2)) → (t14 = t9))) → (((¬ (t7 ≤ t10)) → ((¬ (t8 ≤ t2)) → (t11 = t14))) ∧ (loop48_sspec.post [(Value.int n₀), (Value.int t6), (Value.int t7), (Value.int t8), (Value.int t9)] (t5) Value.unit (t5))))))))))))))) ∧ (μ <+: μ ∧ True))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop48_sspec, Vc.ofContract, Vc.splitEnv, loopContracts, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Int.reduceBEq, Bool.false_and, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum_loops4` meets its contract: every call of `sum_loops4` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum_loops4₄₇_correct : sum_loops4₄₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum_loops4₄₇_fn, sum_loops3₄₅_fn, sum_loops2₄₃_fn, sum_loops1₄₁_fn, sum_requires_b_a₃₄_fn, sum_requires_a_b₃₃_fn, sum_equiv₃₂_fn, sum₂₉_fn, sum₁₄_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil sum₁₄_body) sum₂₉_body) sum_equiv₃₂_body) sum_requires_a_b₃₃_body) sum_requires_b_a₃₄_body) sum_loops1₄₁_body) sum_loops2₄₃_body) sum_loops3₄₅_body) sum_loops4₄₇_body) (by simp)
