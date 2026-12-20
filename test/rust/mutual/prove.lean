import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec ping and pong`: the name, the parameter and the
    body of each one. -/
def ping₀_group : Group := [
  (⟨0, "ping"⟩, ⟨2, "n"⟩, (.ite (.binop .eq (.var ⟨2, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨1, "pong"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨2, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))),
  (⟨1, "pong"⟩, ⟨5, "n"⟩, (.ite (.binop .eq (.var ⟨5, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨0, "ping"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "n"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))))))]

/-- `let rec ping n = ...`, with its contract. -/
def ping₀_fn : RecFun where
  name := ⟨0, "ping"⟩
  recursive := true
  x := ⟨2, "n"⟩
  body := (.ite (.binop .eq (.var ⟨2, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨1, "pong"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨2, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂ : Int), arg0 = .int n₂ ∧ (isSInt64 n₂) ∧ (n₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂ : Int) («%result₄» : Int), arg0 = .int n₂ ∧ res = .int «%result₄» ∧ (isSInt64 «%result₄») ∧ ((«%result₄» ≥ 0) ∧ («%result₄» ≤ 1))
      | _, _, _, _ => False }
  group := ping₀_group

/-- `let rec pong n = ...`, with its contract. -/
def pong₁_fn : RecFun where
  name := ⟨1, "pong"⟩
  recursive := true
  x := ⟨5, "n"⟩
  body := (.ite (.binop .eq (.var ⟨5, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨0, "ping"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "n"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₅ : Int), arg0 = .int n₅ ∧ (isSInt64 n₅) ∧ (n₅ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅ : Int) («%result₇» : Int), arg0 = .int n₅ ∧ res = .int «%result₇» ∧ (isSInt64 «%result₇») ∧ ((«%result₇» ≥ 0) ∧ («%result₇» ≤ 1))
      | _, _, _, _ => False }
  group := ping₀_group

/-- The contract of `pong` on integers and lists, for the calls in the proofs by `vc`. -/
def pong₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₅] => (isSInt64 n₅) ∧ (n₅ ≥ 0)
    | _ => False
  post := fun
    | [.int n₅, .int «%result₇»] => (isSInt64 «%result₇») ∧ ((«%result₇» ≥ 0) ∧ («%result₇» ≤ 1))
    | _ => False

/-- `pong₁_ispec` says what the contract of `pong` says. -/
theorem pong₁_link : pong₁_ispec.Link pong₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [pong₁_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [pong₁_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `ping` on integers and lists, for the calls in the proofs by `vc`. -/
def ping₀_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₂] => (isSInt64 n₂) ∧ (n₂ ≥ 0)
    | _ => False
  post := fun
    | [.int n₂, .int «%result₄»] => (isSInt64 «%result₄») ∧ ((«%result₄» ≥ 0) ∧ («%result₄» ≤ 1))
    | _ => False

/-- `ping₀_ispec` says what the contract of `ping` says. -/
theorem ping₀_link : ping₀_ispec.Link ping₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [ping₀_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [ping₀_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `ping`. If the proof fails, write one by hand. -/
theorem ping₀_body : ping₀_fn.BodyOk .none [ping₀_fn, pong₁_fn] := by
  intro va μ ⟨n₂, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨2, "n"⟩] [] []
    (fun «%result₄» : Int => (isSInt64 «%result₄») ∧ ((«%result₄» ≥ 0) ∧ («%result₄» ≤ 1)))
    [(⟨0, "ping"⟩, none), (⟨1, "pong"⟩, some 1)] [none, some pong₁_ispec] []
    (.allTmp (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨2, "n"⟩) (.lit 1)))) (.allTmp (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.and (.imp (.le (.lit (-9223372036854775808)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 9223372036854775807)))) (.imp (.not (.le (.lit (-9223372036854775808)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff)))) (.and (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.not (.eq (.tmp 1) (.lit 0)))) (.and (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.app 3 [(.int (.tmp 0))])) (.allTmp (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.app 4 [(.int (.tmp 0)), (.int (.tmp 2))])) (.allTmp (.and (.imp (.eq (.var ⟨2, "n"⟩) (.lit 0)) (.eq (.tmp 3) (.lit 0))) (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.eq (.tmp 3) (.tmp 2)))) (.app 0 [(.int (.tmp 3))])))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, pong₁_link, trivial⟩) trivial
    (fun r _ h => .intro n₂ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₂ = (0 : Int))) → (t0 = (n₂ - (1 : Int)))) → (∀ t1 : Int, ((¬ (n₂ = (0 : Int))) → ((((-9223372036854775808 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (9223372036854775807 : Int)))) ∧ ((¬ ((-9223372036854775808 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False)))) → (((¬ (n₂ = (0 : Int))) → (¬ (t1 = (0 : Int)))) ∧ (((¬ (n₂ = (0 : Int))) → ((isSInt64 t0) ∧ (t0 ≥ 0))) ∧ (∀ t2 : Int, ((¬ (n₂ = (0 : Int))) → ((isSInt64 t2) ∧ ((t2 ≥ 0) ∧ (t2 ≤ 1)))) → (∀ t3 : Int, (((n₂ = (0 : Int)) → (t3 = (0 : Int))) ∧ ((¬ (n₂ = (0 : Int))) → (t3 = t2))) → ((isSInt64 t3) ∧ ((t3 ≥ 0) ∧ (t3 ≤ 1))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `pong`. If the proof fails, write one by hand. -/
theorem pong₁_body : pong₁_fn.BodyOk .none [ping₀_fn, pong₁_fn] := by
  intro va μ ⟨n₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨5, "n"⟩] [] []
    (fun «%result₇» : Int => (isSInt64 «%result₇») ∧ ((«%result₇» ≥ 0) ∧ («%result₇» ≤ 1)))
    [(⟨0, "ping"⟩, some 1), (⟨1, "pong"⟩, none)] [some ping₀_ispec, none] []
    (.allTmp (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨5, "n"⟩) (.lit 1)))) (.allTmp (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.and (.imp (.le (.lit (-9223372036854775808)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 9223372036854775807)))) (.imp (.not (.le (.lit (-9223372036854775808)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff)))) (.and (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.not (.eq (.tmp 1) (.lit 0)))) (.and (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.app 1 [(.int (.tmp 0))])) (.allTmp (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.app 2 [(.int (.tmp 0)), (.int (.tmp 2))])) (.allTmp (.and (.imp (.eq (.var ⟨5, "n"⟩) (.lit 0)) (.eq (.tmp 3) (.lit 1))) (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.eq (.tmp 3) (.tmp 2)))) (.app 0 [(.int (.tmp 3))])))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨ping₀_link, trivial, trivial⟩) trivial
    (fun r _ h => .intro n₅ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₅ = (0 : Int))) → (t0 = (n₅ - (1 : Int)))) → (∀ t1 : Int, ((¬ (n₅ = (0 : Int))) → ((((-9223372036854775808 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (9223372036854775807 : Int)))) ∧ ((¬ ((-9223372036854775808 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False)))) → (((¬ (n₅ = (0 : Int))) → (¬ (t1 = (0 : Int)))) ∧ (((¬ (n₅ = (0 : Int))) → ((isSInt64 t0) ∧ (t0 ≥ 0))) ∧ (∀ t2 : Int, ((¬ (n₅ = (0 : Int))) → ((isSInt64 t2) ∧ ((t2 ≥ 0) ∧ (t2 ≤ 1)))) → (∀ t3 : Int, (((n₅ = (0 : Int)) → (t3 = (1 : Int))) ∧ ((¬ (n₅ = (0 : Int))) → (t3 = t2))) → ((isSInt64 t3) ∧ ((t3 ≥ 0) ∧ (t3 ≤ 1))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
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
  apply Vc.vc_top [(⟨0, "ping"⟩, some 1), (⟨1, "pong"⟩, none)] [some ping₀_ispec, none]
    (.and (.app 1 [(.int (.lit 4))]) (.allTmp (.app 2 [(.int (.lit 4)), (.int (.tmp 0))]) (.le (.tmp 0) (.lit 1))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨ping₀_link, trivial, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isSInt64 (4 : Int)) ∧ ((4 : Int) ≥ 0)) ∧ (∀ t0 : Int, ((isSInt64 t0) ∧ ((t0 ≥ 0) ∧ (t0 ≤ 1))) → (t0 ≤ (1 : Int))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let _ = (assert ((ping 4) <= 1)) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨8, "_"⟩ (.assert (.binop .le (.app (.var ⟨0, "ping"⟩) (.int 4)) (.int 1))) .unit) (fun _ _ => True) [(⟨0, "ping"⟩, ping₀_fn.clos), (⟨1, "pong"⟩, pong₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ping₀_fn, pong₁_fn]) (.group [ping₀_fn, pong₁_fn] [] .nil ⟨ping₀_body, pong₁_body, trivial⟩) (top1_wp μ)
