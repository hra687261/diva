import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec sum n = ...`, with its contract. -/
def sum₀_fn : RecFun where
  name := ⟨0, "sum"⟩
  recursive := true
  x := ⟨1, "n"⟩
  body := (.ite (.binop .le (.var ⟨1, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "n"⟩) (.app (.var ⟨0, "sum"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨1, "n"⟩) (.int 1)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁ : Int), arg0 = .int n₁ ∧ ((-4611686018427387904) ≤ n₁) ∧ (n₁ ≤ 4611686018427387903) ∧ ((0 ≤ n₁) ∧ (n₁ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁ : Int) (r₄ : Int), arg0 = .int n₁ ∧ res = .int r₄ ∧ ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ ((0 ≤ r₄) ∧ (r₄ ≤ (1000 * n₁)))
      | _, _, _, _ => False }

/-- The contract of `sum` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def sum₀_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₁] => ((-4611686018427387904) ≤ n₁) ∧ (n₁ ≤ 4611686018427387903) ∧ ((0 ≤ n₁) ∧ (n₁ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₁, .int r₄] => ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ ((0 ≤ r₄) ∧ (r₄ ≤ (1000 * n₁)))
    | _ => False

/-- `sum₀_ispec` says what the contract of `sum` says. -/
theorem sum₀_link : sum₀_ispec.Link sum₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [sum₀_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [sum₀_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₀_body : sum₀_fn.BodyOk .none [sum₀_fn] := by
  intro va μ ⟨n₁, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨1, "n"⟩] [] []
    (fun r₄ : Int => ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ ((0 ≤ r₄) ∧ (r₄ ≤ (1000 * n₁))))
    [(⟨0, "sum"⟩, some 1)] [some sum₀_ispec] [] []
    (.forallInt (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨1, "n"⟩) (.lit 1)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.app 1 [(.int (.tmp 0))])) (.forallInt (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.app 2 [(.int (.tmp 0)), (.int (.tmp 1))])) (.forallInt (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 2) (.add (.var ⟨1, "n"⟩) (.tmp 1)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.and (.le (.lit (-4611686018427387904)) (.tmp 2)) (.le (.tmp 2) (.lit 4611686018427387903)))) (.forallInt (.and (.imp (.le (.var ⟨1, "n"⟩) (.lit 0)) (.eq (.tmp 3) (.lit 0))) (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 3) (.tmp 2)))) (.app 0 [(.int (.tmp 3))]))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨sum₀_link, trivial⟩) trivial
    (fun r _ h => .intro n₁ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₁ ≤ (0 : Int))) → (t0 = (n₁ - (1 : Int)))) → (((¬ (n₁ ≤ (0 : Int))) → (((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int)))) ∧ (((¬ (n₁ ≤ (0 : Int))) → (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ ((0 ≤ t0) ∧ (t0 ≤ 1000)))) ∧ (∀ t1 : Int, ((¬ (n₁ ≤ (0 : Int))) → (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903) ∧ ((0 ≤ t1) ∧ (t1 ≤ (1000 * t0))))) → (∀ t2 : Int, ((¬ (n₁ ≤ (0 : Int))) → (t2 = (n₁ + t1))) → (((¬ (n₁ ≤ (0 : Int))) → (((-4611686018427387904 : Int) ≤ t2) ∧ (t2 ≤ (4611686018427387903 : Int)))) ∧ (∀ t3 : Int, (((n₁ ≤ (0 : Int)) → (t3 = (0 : Int))) ∧ ((¬ (n₁ ≤ (0 : Int))) → (t3 = t2))) → (((-4611686018427387904) ≤ t3) ∧ (t3 ≤ 4611686018427387903) ∧ ((0 ≤ t3) ∧ (t3 ≤ (1000 * n₁))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₀_correct : sum₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₀_fn]) (.cons .nil sum₀_body) (by simp)

/-- `let next32 x = ...`, without a contract: it gets the empty contract. Its proof
    says that `next32` doesn't fail on integers. -/
def next32₇_fn : RecFun where
  name := ⟨7, "next32"⟩
  recursive := false
  x := ⟨5, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨5, "x"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "sum"⟩, sum₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₅ : Int), arg0 = .int x₅ ∧ ((-2147483648) ≤ x₅) ∧ (x₅ ≤ 2147483647)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₅ : Int) (result : Int), arg0 = .int x₅ ∧ res = .int result ∧ ((-2147483648) ≤ result) ∧ (result ≤ 2147483647)
      | _, _, _, _ => False }

/-- The proof obligation of `next32`. If the proof fails, write one by hand. -/
theorem next32₇_body : next32₇_fn.BodyOk .none [next32₇_fn, sum₀_fn] := by
  intro va μ ⟨x₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨5, "x"⟩] [] []
    (fun result : Int => ((-2147483648) ≤ result) ∧ (result ≤ 2147483647))
    [(⟨7, "next32"⟩, none), (⟨0, "sum"⟩, none)] [none, none] [] []
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨5, "x"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.app 0 [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₅ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₅ + (1 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (((-2147483648) ≤ t0) ∧ (t0 ≤ 2147483647)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `next32` meets its contract: every call of `next32` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next32₇_correct : next32₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next32₇_fn, sum₀_fn]) (.cons (.cons .nil sum₀_body) next32₇_body) (by simp)

/-- The contract of `next32` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def next32₇_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₅] => ((-2147483648) ≤ x₅) ∧ (x₅ ≤ 2147483647)
    | _ => False
  post := fun
    | [.int x₅, .int result] => ((-2147483648) ≤ result) ∧ (result ≤ 2147483647)
    | _ => False

/-- `next32₇_ispec` says what the contract of `next32` says. -/
theorem next32₇_link : next32₇_ispec.Link next32₇_fn.spec := by
  constructor
  · intro vs _ h
    simp only [next32₇_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [next32₇_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let %t2 = (next32 2147483647) in (let %t1 = (sum 10) in (let %r = (%t1 + %t2) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next32₇_fn, sum₀_fn] (.letin ⟨8, "%t2"⟩ (.app (.var ⟨7, "next32"⟩) (.int 2147483647)) (.letin ⟨9, "%t1"⟩ (.app (.var ⟨0, "sum"⟩) (.int 10)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨9, "%t1"⟩) (.var ⟨8, "%t2"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨7, "next32"⟩, next32₇_fn.clos), (⟨0, "sum"⟩, sum₀_fn.clos)] μ := by
  apply Vc.vc_top [(⟨7, "next32"⟩, some 1), (⟨0, "sum"⟩, some 1)] [some next32₇_ispec, some sum₀_ispec]
    (.and (.app 1 [(.int (.lit 2147483647))]) (.forallInt (.app 2 [(.int (.lit 2147483647)), (.int (.tmp 0))]) (.forallInt (.eq (.tmp 1) (.tmp 0)) (.and (.app 3 [(.int (.lit 10))]) (.forallInt (.app 4 [(.int (.lit 10)), (.int (.tmp 2))]) (.forallInt (.eq (.tmp 3) (.tmp 2)) (.forallInt (.eq (.tmp 4) (.add (.tmp 3) (.tmp 1))) (.and (.le (.lit (-4611686018427387904)) (.tmp 4)) (.le (.tmp 4) (.lit 4611686018427387903))))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨next32₇_link, sum₀_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((((-2147483648) ≤ (2147483647 : Int)) ∧ ((2147483647 : Int) ≤ 2147483647)) ∧ (∀ t0 : Int, (((-2147483648) ≤ t0) ∧ (t0 ≤ 2147483647)) → (∀ t1 : Int, (t1 = t0) → ((((-4611686018427387904) ≤ (10 : Int)) ∧ ((10 : Int) ≤ 4611686018427387903) ∧ ((0 ≤ (10 : Int)) ∧ ((10 : Int) ≤ 1000))) ∧ (∀ t2 : Int, (((-4611686018427387904) ≤ t2) ∧ (t2 ≤ 4611686018427387903) ∧ ((0 ≤ t2) ∧ (t2 ≤ (1000 * (10 : Int))))) → (∀ t3 : Int, (t3 = t2) → (∀ t4 : Int, (t4 = (t3 + t1)) → (((-4611686018427387904 : Int) ≤ t4) ∧ (t4 ≤ (4611686018427387903 : Int))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let %t2 = (next32 2147483647) in (let %t1 = (sum 10) in (let %r = (%t1 + %t2) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨8, "%t2"⟩ (.app (.var ⟨7, "next32"⟩) (.int 2147483647)) (.letin ⟨9, "%t1"⟩ (.app (.var ⟨0, "sum"⟩) (.int 10)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨9, "%t1"⟩) (.var ⟨8, "%t2"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨7, "next32"⟩, next32₇_fn.clos), (⟨0, "sum"⟩, sum₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next32₇_fn, sum₀_fn]) (.cons (.cons .nil sum₀_body) next32₇_body) (top1_wp μ)
