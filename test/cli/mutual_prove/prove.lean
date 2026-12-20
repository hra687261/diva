import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec ping and pong`: the name, the parameter and the
    body of each one. -/
def ping₀_group : Group := [
  (⟨0, "ping"⟩, ⟨2, "n"⟩, (.ite (.binop .le (.var ⟨2, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 1) (.app (.var ⟨1, "pong"⟩) (.binop .sub (.var ⟨2, "n"⟩) (.int 1)))))),
  (⟨1, "pong"⟩, ⟨4, "n"⟩, (.ite (.binop .le (.var ⟨4, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 2) (.app (.var ⟨0, "ping"⟩) (.binop .sub (.var ⟨4, "n"⟩) (.int 1))))))]

/-- `let rec ping n = ...`, with its contract. -/
def ping₀_fn : RecFun where
  name := ⟨0, "ping"⟩
  recursive := true
  x := ⟨2, "n"⟩
  body := (.ite (.binop .le (.var ⟨2, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 1) (.app (.var ⟨1, "pong"⟩) (.binop .sub (.var ⟨2, "n"⟩) (.int 1)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂ : Int), arg0 = .int n₂ ∧ (n₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂ : Int) (r₃ : Int), arg0 = .int n₂ ∧ res = .int r₃ ∧ (r₃ ≥ 0) ∧ (r₃ ≤ (2 * n₂))
      | _, _, _, _ => False }
  group := ping₀_group

/-- `let rec pong n = ...`, with its contract. -/
def pong₁_fn : RecFun where
  name := ⟨1, "pong"⟩
  recursive := true
  x := ⟨4, "n"⟩
  body := (.ite (.binop .le (.var ⟨4, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 2) (.app (.var ⟨0, "ping"⟩) (.binop .sub (.var ⟨4, "n"⟩) (.int 1)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₄ : Int), arg0 = .int n₄ ∧ (n₄ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₄ : Int) (r₅ : Int), arg0 = .int n₄ ∧ res = .int r₅ ∧ (r₅ ≥ 0) ∧ (r₅ ≤ (2 * n₄))
      | _, _, _, _ => False }
  group := ping₀_group

/-- The contract of `pong` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def pong₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₄] => (n₄ ≥ 0)
    | _ => False
  post := fun
    | [.int n₄, .int r₅] => (r₅ ≥ 0) ∧ (r₅ ≤ (2 * n₄))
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

/-- The contract of `ping` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def ping₀_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₂] => (n₂ ≥ 0)
    | _ => False
  post := fun
    | [.int n₂, .int r₃] => (r₃ ≥ 0) ∧ (r₃ ≤ (2 * n₂))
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
    (fun r₃ : Int => (r₃ ≥ 0) ∧ (r₃ ≤ (2 * n₂)))
    [(⟨0, "ping"⟩, none), (⟨1, "pong"⟩, some 1)] [none, some pong₁_ispec] [] []
    (.and (.imp (.not (.le (.var ⟨2, "n"⟩) (.lit 0))) (.app 3 [(.int (.sub (.var ⟨2, "n"⟩) (.lit 1)))])) (.forallInt (.imp (.not (.le (.var ⟨2, "n"⟩) (.lit 0))) (.app 4 [(.int (.sub (.var ⟨2, "n"⟩) (.lit 1))), (.int (.tmp 0))])) (.forallInt (.and (.imp (.le (.var ⟨2, "n"⟩) (.lit 0)) (.eq (.tmp 1) (.lit 0))) (.imp (.not (.le (.var ⟨2, "n"⟩) (.lit 0))) (.eq (.tmp 1) (.add (.lit 1) (.tmp 0))))) (.app 0 [(.int (.tmp 1))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, pong₁_link, trivial⟩) trivial
    (fun r _ h => .intro n₂ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((((¬ (n₂ ≤ (0 : Int))) → (((n₂ - (1 : Int)) ≥ 0))) ∧ (∀ t0 : Int, ((¬ (n₂ ≤ (0 : Int))) → ((t0 ≥ 0) ∧ (t0 ≤ (2 * (n₂ - (1 : Int)))))) → (∀ t1 : Int, (((n₂ ≤ (0 : Int)) → (t1 = (0 : Int))) ∧ ((¬ (n₂ ≤ (0 : Int))) → (t1 = ((1 : Int) + t0)))) → ((t1 ≥ 0) ∧ (t1 ≤ (2 * n₂)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `pong`. If the proof fails, write one by hand. -/
theorem pong₁_body : pong₁_fn.BodyOk .none [ping₀_fn, pong₁_fn] := by
  intro va μ ⟨n₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨4, "n"⟩] [] []
    (fun r₅ : Int => (r₅ ≥ 0) ∧ (r₅ ≤ (2 * n₄)))
    [(⟨0, "ping"⟩, some 1), (⟨1, "pong"⟩, none)] [some ping₀_ispec, none] [] []
    (.and (.imp (.not (.le (.var ⟨4, "n"⟩) (.lit 0))) (.app 1 [(.int (.sub (.var ⟨4, "n"⟩) (.lit 1)))])) (.forallInt (.imp (.not (.le (.var ⟨4, "n"⟩) (.lit 0))) (.app 2 [(.int (.sub (.var ⟨4, "n"⟩) (.lit 1))), (.int (.tmp 0))])) (.forallInt (.and (.imp (.le (.var ⟨4, "n"⟩) (.lit 0)) (.eq (.tmp 1) (.lit 0))) (.imp (.not (.le (.var ⟨4, "n"⟩) (.lit 0))) (.eq (.tmp 1) (.add (.lit 2) (.tmp 0))))) (.app 0 [(.int (.tmp 1))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨ping₀_link, trivial, trivial⟩) trivial
    (fun r _ h => .intro n₄ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((((¬ (n₄ ≤ (0 : Int))) → (((n₄ - (1 : Int)) ≥ 0))) ∧ (∀ t0 : Int, ((¬ (n₄ ≤ (0 : Int))) → ((t0 ≥ 0) ∧ (t0 ≤ (2 * (n₄ - (1 : Int)))))) → (∀ t1 : Int, (((n₄ ≤ (0 : Int)) → (t1 = (0 : Int))) ∧ ((¬ (n₄ ≤ (0 : Int))) → (t1 = ((2 : Int) + t0)))) → ((t1 ≥ 0) ∧ (t1 ≤ (2 * n₄)))))))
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

/-- The proof obligation of the top-level expression `(assert ((ping 4) <= 8))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ping₀_fn, pong₁_fn] (.assert (.binop .le (.app (.var ⟨0, "ping"⟩) (.int 4)) (.int 8))) (fun _ _ => True) [(⟨0, "ping"⟩, ping₀_fn.clos), (⟨1, "pong"⟩, pong₁_fn.clos)] μ := by
  apply Vc.vc_top [(⟨0, "ping"⟩, some 1), (⟨1, "pong"⟩, none)] [some ping₀_ispec, none]
    (.and (.app 1 [(.int (.lit 4))]) (.forallInt (.app 2 [(.int (.lit 4)), (.int (.tmp 0))]) (.le (.tmp 0) (.lit 8))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨ping₀_link, trivial, trivial⟩) (fun _ _ => trivial)
  kernel_show ((((4 : Int) ≥ 0)) ∧ (∀ t0 : Int, ((t0 ≥ 0) ∧ (t0 ≤ (2 * (4 : Int)))) → (t0 ≤ (8 : Int))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(assert ((ping 4) <= 8))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.assert (.binop .le (.app (.var ⟨0, "ping"⟩) (.int 4)) (.int 8))) (fun _ _ => True) [(⟨0, "ping"⟩, ping₀_fn.clos), (⟨1, "pong"⟩, pong₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ping₀_fn, pong₁_fn]) (.group [ping₀_fn, pong₁_fn] [] .nil ⟨ping₀_body, pong₁_body, trivial⟩) (top1_wp μ)
