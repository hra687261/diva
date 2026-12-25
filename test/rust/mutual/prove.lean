import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec ping and pong`: the name, the parameter and the
    body of each one. -/
def ping₀_group : Group := [
  (⟨0, "ping"⟩, ⟨2, "n"⟩, (.ite (.binop .eq (.var ⟨2, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨1, "pong"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨2, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))),
  (⟨1, "pong"⟩, ⟨5, "n"⟩, (.ite (.binop .eq (.var ⟨5, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨0, "ping"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "n"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))))))]

/-- The contract of `ping`. -/
def ping₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₂ : Int), arg0 = .int n₂ ∧ (isSInt64 n₂) ∧ (n₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (n₂ : Int) («%result₄» : Int), μ <+: μ' ∧ arg0 = .int n₂ ∧ res = .int «%result₄» ∧ (isSInt64 «%result₄») ∧ ((«%result₄» ≥ 0) ∧ («%result₄» ≤ 1))
      | _, _, _, _ => False }

/-- `let rec ping n = ...`, with its contract. -/
def ping₀_fn : RecFun where
  name := ⟨0, "ping"⟩
  recursive := true
  x := ⟨2, "n"⟩
  body := (.ite (.binop .eq (.var ⟨2, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨1, "pong"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨2, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := []
  spec := ping₀_spec
  group := ping₀_group

/-- The result of `ping` is an integer. -/
theorem ping₀_gives : ping₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [ping₀_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The contract of `pong`. -/
def pong₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₅ : Int), arg0 = .int n₅ ∧ (isSInt64 n₅) ∧ (n₅ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (n₅ : Int) («%result₇» : Int), μ <+: μ' ∧ arg0 = .int n₅ ∧ res = .int «%result₇» ∧ (isSInt64 «%result₇») ∧ ((«%result₇» ≥ 0) ∧ («%result₇» ≤ 1))
      | _, _, _, _ => False }

/-- `let rec pong n = ...`, with its contract. -/
def pong₁_fn : RecFun where
  name := ⟨1, "pong"⟩
  recursive := true
  x := ⟨5, "n"⟩
  body := (.ite (.binop .eq (.var ⟨5, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨0, "ping"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "n"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := []
  spec := pong₁_spec
  group := ping₀_group

/-- The result of `pong` is an integer. -/
theorem pong₁_gives : pong₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [pong₁_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `ping`. If the proof fails, write one by hand. -/
theorem ping₀_body : ping₀_fn.BodyOk .none [ping₀_fn, pong₁_fn] := by
  intro va μ ⟨n₂, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨2, "n"⟩, .int)] []
    (fun («%result₄_v» : Value) (μ' : Store) => ∃ («%result₄» : Int), «%result₄_v» = .int «%result₄» ∧ μ <+: μ' ∧ (isSInt64 «%result₄») ∧ ((«%result₄» ≥ 0) ∧ («%result₄» ≤ 1)))
    [(⟨0, "ping"⟩, none), (⟨1, "pong"⟩, some ⟨1, [], .int⟩)] [] [] true
    (.forall_ .int (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨2, "n"⟩) (.lit 1)))) (.and (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.and (.le (.lit (-9223372036854775808)) (.tmp 0)) (.le (.tmp 0) (.lit 9223372036854775807)))) (.and (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.pre ⟨1, "pong"⟩ [(.int (.tmp 0))] .init)) (.forall_ .int .tt (.forall_ .store (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.postOf ⟨1, "pong"⟩ [(.int (.tmp 0))] .init (.int (.tmp 1)) (.tmp 2))) (.forall_ .int (.and (.imp (.eq (.var ⟨2, "n"⟩) (.lit 0)) (.eq (.tmp 3) (.lit 0))) (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.eq (.tmp 3) (.tmp 1)))) (.forall_ .store (.and (.imp (.eq (.var ⟨2, "n"⟩) (.lit 0)) (.seq (.tmp 4) .init)) (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.seq (.tmp 4) (.tmp 2)))) (.post (.tmp 4) [(.int (.tmp 3))]))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl, rfl, pong₁_gives⟩, trivial⟩) trivial
    (fun _ _ ⟨«%result₄», hres, hf0, h⟩ => .intro n₂ (.intro «%result₄» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₂ = (0 : Int))) → (t0 = (n₂ - (1 : Int)))) → (((¬ (n₂ = (0 : Int))) → (((-9223372036854775808 : Int) ≤ t0) ∧ (t0 ≤ (9223372036854775807 : Int)))) ∧ (((¬ (n₂ = (0 : Int))) → (pong₁_spec.pre [(Value.int t0)] (μ))) ∧ (∀ t1 : Int, True → (∀ t2 : Store, ((¬ (n₂ = (0 : Int))) → (pong₁_spec.post [(Value.int t0)] (μ) (Value.int t1) (t2))) → (∀ t3 : Int, (((n₂ = (0 : Int)) → (t3 = (0 : Int))) ∧ ((¬ (n₂ = (0 : Int))) → (t3 = t1))) → (∀ t4 : Store, (((n₂ = (0 : Int)) → (t4 = μ)) ∧ ((¬ (n₂ = (0 : Int))) → (t4 = t2))) → (∃ («%result₄» : Int), (Value.int t3) = .int «%result₄» ∧ μ <+: t4 ∧ (isSInt64 «%result₄») ∧ ((«%result₄» ≥ 0) ∧ («%result₄» ≤ 1)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, pong₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `pong`. If the proof fails, write one by hand. -/
theorem pong₁_body : pong₁_fn.BodyOk .none [ping₀_fn, pong₁_fn] := by
  intro va μ ⟨n₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨5, "n"⟩, .int)] []
    (fun («%result₇_v» : Value) (μ' : Store) => ∃ («%result₇» : Int), «%result₇_v» = .int «%result₇» ∧ μ <+: μ' ∧ (isSInt64 «%result₇») ∧ ((«%result₇» ≥ 0) ∧ («%result₇» ≤ 1)))
    [(⟨0, "ping"⟩, some ⟨1, [], .int⟩), (⟨1, "pong"⟩, none)] [] [] true
    (.forall_ .int (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨5, "n"⟩) (.lit 1)))) (.and (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.and (.le (.lit (-9223372036854775808)) (.tmp 0)) (.le (.tmp 0) (.lit 9223372036854775807)))) (.and (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.pre ⟨0, "ping"⟩ [(.int (.tmp 0))] .init)) (.forall_ .int .tt (.forall_ .store (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.postOf ⟨0, "ping"⟩ [(.int (.tmp 0))] .init (.int (.tmp 1)) (.tmp 2))) (.forall_ .int (.and (.imp (.eq (.var ⟨5, "n"⟩) (.lit 0)) (.eq (.tmp 3) (.lit 1))) (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.eq (.tmp 3) (.tmp 1)))) (.forall_ .store (.and (.imp (.eq (.var ⟨5, "n"⟩) (.lit 0)) (.seq (.tmp 4) .init)) (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.seq (.tmp 4) (.tmp 2)))) (.post (.tmp 4) [(.int (.tmp 3))]))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, ping₀_gives⟩, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₇», hres, hf0, h⟩ => .intro n₅ (.intro «%result₇» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₅ = (0 : Int))) → (t0 = (n₅ - (1 : Int)))) → (((¬ (n₅ = (0 : Int))) → (((-9223372036854775808 : Int) ≤ t0) ∧ (t0 ≤ (9223372036854775807 : Int)))) ∧ (((¬ (n₅ = (0 : Int))) → (ping₀_spec.pre [(Value.int t0)] (μ))) ∧ (∀ t1 : Int, True → (∀ t2 : Store, ((¬ (n₅ = (0 : Int))) → (ping₀_spec.post [(Value.int t0)] (μ) (Value.int t1) (t2))) → (∀ t3 : Int, (((n₅ = (0 : Int)) → (t3 = (1 : Int))) ∧ ((¬ (n₅ = (0 : Int))) → (t3 = t1))) → (∀ t4 : Store, (((n₅ = (0 : Int)) → (t4 = μ)) ∧ ((¬ (n₅ = (0 : Int))) → (t4 = t2))) → (∃ («%result₇» : Int), (Value.int t3) = .int «%result₇» ∧ μ <+: t4 ∧ (isSInt64 «%result₇») ∧ ((«%result₇» ≥ 0) ∧ («%result₇» ≤ 1)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ping₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `ping` meets its contract: every call of `ping` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ping₀_correct : ping₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ping₀_fn, pong₁_fn]) (.group [ping₀_fn, pong₁_fn] [] .nil ⟨ping₀_body, pong₁_body, trivial⟩) (by simp)

/-- `pong` meets its contract: every call of `pong` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pong₁_correct : pong₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ping₀_fn, pong₁_fn]) (.group [ping₀_fn, pong₁_fn] [] .nil ⟨ping₀_body, pong₁_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (assert ((ping 4) <= 1)) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ping₀_fn, pong₁_fn] (.letin ⟨8, "_"⟩ (.assert (.binop .le (.app (.var ⟨0, "ping"⟩) (.int 4)) (.int 1))) .unit) (fun _ _ => True) [(⟨0, "ping"⟩, ping₀_fn.clos), (⟨1, "pong"⟩, pong₁_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨0, "ping"⟩, some ⟨1, [], .int⟩), (⟨1, "pong"⟩, none)] [] []
    (.and (.pre ⟨0, "ping"⟩ [(.int (.lit 4))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨0, "ping"⟩ [(.int (.lit 4))] .init (.int (.tmp 0)) (.tmp 1)) (.and (.le (.tmp 0) (.lit 1)) (.post (.tmp 1) [])))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, ping₀_gives⟩, rfl, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((ping₀_spec.pre [(Value.int (4 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (ping₀_spec.post [(Value.int (4 : Int))] (μ) (Value.int t0) (t1)) → ((t0 ≤ (1 : Int)) ∧ True))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ping₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (assert ((ping 4) <= 1)) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨8, "_"⟩ (.assert (.binop .le (.app (.var ⟨0, "ping"⟩) (.int 4)) (.int 1))) .unit) (fun _ _ => True) [(⟨0, "ping"⟩, ping₀_fn.clos), (⟨1, "pong"⟩, pong₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ping₀_fn, pong₁_fn]) (.group [ping₀_fn, pong₁_fn] [] .nil ⟨ping₀_body, pong₁_body, trivial⟩) (top1_wp μ)
