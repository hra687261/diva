import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec even and odd`: the name, the parameter and the
    body of each one. -/
def even₀_group : Group := [
  (⟨0, "even"⟩, ⟨2, "n"⟩, (.ite (.binop .eq (.var ⟨2, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨1, "odd"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨2, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))),
  (⟨1, "odd"⟩, ⟨5, "n"⟩, (.ite (.binop .eq (.var ⟨5, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨0, "even"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "n"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))))]

/-- `let rec even n = ...`, with its contract. -/
def even₀_fn : RecFun where
  name := ⟨0, "even"⟩
  recursive := true
  x := ⟨2, "n"⟩
  body := (.ite (.binop .eq (.var ⟨2, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨1, "odd"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨2, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂ : Int), arg0 = .int n₂ ∧ ((-4611686018427387904) ≤ n₂) ∧ (n₂ ≤ 4611686018427387903) ∧ (n₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂ : Int) (result₄ : Bool), arg0 = .int n₂ ∧ res = .bool result₄ ∧ True
      | _, _, _, _ => False }
  group := even₀_group

/-- The result of `even` is a boolean. -/
theorem even₀_gives : even₀_fn.spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [even₀_fn, Vc.ResKind.Fits] at h ⊢
  split at h <;> grind

/-- `let rec odd n = ...`, with its contract. -/
def odd₁_fn : RecFun where
  name := ⟨1, "odd"⟩
  recursive := true
  x := ⟨5, "n"⟩
  body := (.ite (.binop .eq (.var ⟨5, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨0, "even"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "n"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₅ : Int), arg0 = .int n₅ ∧ ((-4611686018427387904) ≤ n₅) ∧ (n₅ ≤ 4611686018427387903) ∧ (n₅ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅ : Int) (result₇ : Bool), arg0 = .int n₅ ∧ res = .bool result₇ ∧ True
      | _, _, _, _ => False }
  group := even₀_group

/-- The result of `odd` is a boolean. -/
theorem odd₁_gives : odd₁_fn.spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [odd₁_fn, Vc.ResKind.Fits] at h ⊢
  split at h <;> grind

/-- The contract of `odd` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def odd₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₅] => ((-4611686018427387904) ≤ n₅) ∧ (n₅ ≤ 4611686018427387903) ∧ (n₅ ≥ 0)
    | _ => False
  post := fun
    | [.int n₅, .bool result₇] => True
    | _ => False
  res := .bool

/-- `odd₁_ispec` says what the contract of `odd` says. -/
theorem odd₁_link : odd₁_ispec.Link odd₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [odd₁_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [odd₁_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `even` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def even₀_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₂] => ((-4611686018427387904) ≤ n₂) ∧ (n₂ ≤ 4611686018427387903) ∧ (n₂ ≥ 0)
    | _ => False
  post := fun
    | [.int n₂, .bool result₄] => True
    | _ => False
  res := .bool

/-- `even₀_ispec` says what the contract of `even` says. -/
theorem even₀_link : even₀_ispec.Link even₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [even₀_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [even₀_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `even`. If the proof fails, write one by hand. -/
theorem even₀_body : even₀_fn.BodyOk .none [even₀_fn, odd₁_fn] := by
  intro va μ ⟨n₂, hva, hpre⟩
  subst hva
  apply Vc.vc_body_bool [⟨2, "n"⟩] [] []
    (fun result₄ : Bool => True)
    [(⟨0, "even"⟩, none), (⟨1, "odd"⟩, some 1)] [none, some odd₁_ispec] [] []
    (.forallInt (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨2, "n"⟩) (.lit 1)))) (.and (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903)))) (.and (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.app 3 [(.int (.tmp 0))])) (.forallInt (.imp (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.app 4 [(.int (.tmp 0)), (.bool (.tmp 1))])) (.and (.imp (.or (.eq (.var ⟨2, "n"⟩) (.lit 0)) (.and (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.not (.eq (.tmp 1) (.lit 0))))) (.app 0 [(.int (.lit 1))])) (.imp (.not (.or (.eq (.var ⟨2, "n"⟩) (.lit 0)) (.and (.not (.eq (.var ⟨2, "n"⟩) (.lit 0))) (.not (.eq (.tmp 1) (.lit 0)))))) (.app 0 [(.int (.lit 0))])))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, odd₁_link, trivial⟩) trivial
    (fun r _ h => .intro n₂ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₂ = (0 : Int))) → (t0 = (n₂ - (1 : Int)))) → (((¬ (n₂ = (0 : Int))) → (((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int)))) ∧ (((¬ (n₂ = (0 : Int))) → (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 ≥ 0))) ∧ (∀ t1 : Int, ((¬ (n₂ = (0 : Int))) → (True)) → ((((n₂ = (0 : Int)) ∨ ((¬ (n₂ = (0 : Int))) ∧ (¬ (t1 = (0 : Int))))) → (True)) ∧ ((¬ ((n₂ = (0 : Int)) ∨ ((¬ (n₂ = (0 : Int))) ∧ (¬ (t1 = (0 : Int)))))) → (True))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `odd`. If the proof fails, write one by hand. -/
theorem odd₁_body : odd₁_fn.BodyOk .none [even₀_fn, odd₁_fn] := by
  intro va μ ⟨n₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body_bool [⟨5, "n"⟩] [] []
    (fun result₇ : Bool => True)
    [(⟨0, "even"⟩, some 1), (⟨1, "odd"⟩, none)] [some even₀_ispec, none] [] []
    (.forallInt (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨5, "n"⟩) (.lit 1)))) (.and (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903)))) (.and (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.app 1 [(.int (.tmp 0))])) (.forallInt (.imp (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.app 2 [(.int (.tmp 0)), (.bool (.tmp 1))])) (.and (.imp (.and (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.not (.eq (.tmp 1) (.lit 0)))) (.app 0 [(.int (.lit 1))])) (.imp (.not (.and (.not (.eq (.var ⟨5, "n"⟩) (.lit 0))) (.not (.eq (.tmp 1) (.lit 0))))) (.app 0 [(.int (.lit 0))])))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨even₀_link, trivial, trivial⟩) trivial
    (fun r _ h => .intro n₅ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₅ = (0 : Int))) → (t0 = (n₅ - (1 : Int)))) → (((¬ (n₅ = (0 : Int))) → (((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int)))) ∧ (((¬ (n₅ = (0 : Int))) → (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 ≥ 0))) ∧ (∀ t1 : Int, ((¬ (n₅ = (0 : Int))) → (True)) → ((((¬ (n₅ = (0 : Int))) ∧ (¬ (t1 = (0 : Int)))) → (True)) ∧ ((¬ ((¬ (n₅ = (0 : Int))) ∧ (¬ (t1 = (0 : Int))))) → (True))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hpre ⊢
  all_goals split_omega

/-- `even` meets its contract: every call of `even` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem even₀_correct : even₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₀_fn, odd₁_fn]) (.group [even₀_fn, odd₁_fn] [] .nil ⟨even₀_body, odd₁_body, trivial⟩) (by simp)

/-- `odd` meets its contract: every call of `odd` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem odd₁_correct : odd₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₀_fn, odd₁_fn]) (.group [even₀_fn, odd₁_fn] [] .nil ⟨even₀_body, odd₁_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(let rec ping n = (if (n <= 0) then 0 else (let %r = (1 + (pong (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) and pong n = (if (n <= 0) then 0 else (let %r = (2 + (ping (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in (assert (if (even 10) then (if (odd 7) then ((ping 4) = 6) else false) else false)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [even₀_fn, odd₁_fn] (.letand ⟨8, "ping"⟩ ⟨10, "n"⟩ (.ite (.binop .le (.var ⟨10, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨9, "pong"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨10, "n"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letrec ⟨9, "pong"⟩ ⟨13, "n"⟩ (.ite (.binop .le (.var ⟨13, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.int 2) (.app (.var ⟨8, "ping"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨13, "n"⟩) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.assert (.ite (.app (.var ⟨0, "even"⟩) (.int 10)) (.ite (.app (.var ⟨1, "odd"⟩) (.int 7)) (.binop .eq (.app (.var ⟨8, "ping"⟩) (.int 4)) (.int 6)) (.bool false)) (.bool false))))) (fun _ _ => True) [(⟨0, "even"⟩, even₀_fn.clos), (⟨1, "odd"⟩, odd₁_fn.clos)] μ := by
  vc_unsupported

/-- The top-level expression `(let rec ping n = (if (n <= 0) then 0 else (let %r = (1 + (pong (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) and pong n = (if (n <= 0) then 0 else (let %r = (2 + (ping (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in (assert (if (even 10) then (if (odd 7) then ((ping 4) = 6) else false) else false)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letand ⟨8, "ping"⟩ ⟨10, "n"⟩ (.ite (.binop .le (.var ⟨10, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨9, "pong"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨10, "n"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letrec ⟨9, "pong"⟩ ⟨13, "n"⟩ (.ite (.binop .le (.var ⟨13, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.int 2) (.app (.var ⟨8, "ping"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨13, "n"⟩) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.assert (.ite (.app (.var ⟨0, "even"⟩) (.int 10)) (.ite (.app (.var ⟨1, "odd"⟩) (.int 7)) (.binop .eq (.app (.var ⟨8, "ping"⟩) (.int 4)) (.int 6)) (.bool false)) (.bool false))))) (fun _ _ => True) [(⟨0, "even"⟩, even₀_fn.clos), (⟨1, "odd"⟩, odd₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [even₀_fn, odd₁_fn]) (.group [even₀_fn, odd₁_fn] [] .nil ⟨even₀_body, odd₁_body, trivial⟩) (top1_wp μ)
