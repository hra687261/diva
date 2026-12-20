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

/-- The contract of `sum` on integers and lists, for the calls in the proofs by `vc`. -/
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
    [(⟨0, "sum"⟩, some 1)] [some sum₀_ispec] []
    (.allTmp (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨1, "n"⟩) (.lit 1)))) (.allTmp (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 4611686018427387903)))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.not (.eq (.tmp 1) (.lit 0)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.app 1 [(.int (.tmp 0))])) (.allTmp (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.app 2 [(.int (.tmp 0)), (.int (.tmp 2))])) (.allTmp (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 3) (.add (.var ⟨1, "n"⟩) (.tmp 2)))) (.allTmp (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 3)) (.iff (.not (.eq (.tmp 4) (.lit 0))) (.le (.tmp 3) (.lit 4611686018427387903)))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 3))) (.iff (.not (.eq (.tmp 4) (.lit 0))) .ff)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.not (.eq (.tmp 4) (.lit 0)))) (.allTmp (.and (.imp (.le (.var ⟨1, "n"⟩) (.lit 0)) (.eq (.tmp 5) (.lit 0))) (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 5) (.tmp 3)))) (.app 0 [(.int (.tmp 5))]))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨sum₀_link, trivial⟩) trivial
    (fun r _ h => .intro n₁ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₁ ≤ (0 : Int))) → (t0 = (n₁ - (1 : Int)))) → (∀ t1 : Int, ((¬ (n₁ ≤ (0 : Int))) → ((((-4611686018427387904 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (4611686018427387903 : Int)))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False)))) → (((¬ (n₁ ≤ (0 : Int))) → (¬ (t1 = (0 : Int)))) ∧ (((¬ (n₁ ≤ (0 : Int))) → (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ ((0 ≤ t0) ∧ (t0 ≤ 1000)))) ∧ (∀ t2 : Int, ((¬ (n₁ ≤ (0 : Int))) → (((-4611686018427387904) ≤ t2) ∧ (t2 ≤ 4611686018427387903) ∧ ((0 ≤ t2) ∧ (t2 ≤ (1000 * t0))))) → (∀ t3 : Int, ((¬ (n₁ ≤ (0 : Int))) → (t3 = (n₁ + t2))) → (∀ t4 : Int, ((¬ (n₁ ≤ (0 : Int))) → ((((-4611686018427387904 : Int) ≤ t3) → ((¬ (t4 = (0 : Int))) ↔ (t3 ≤ (4611686018427387903 : Int)))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t3)) → ((¬ (t4 = (0 : Int))) ↔ False)))) → (((¬ (n₁ ≤ (0 : Int))) → (¬ (t4 = (0 : Int)))) ∧ (∀ t5 : Int, (((n₁ ≤ (0 : Int)) → (t5 = (0 : Int))) ∧ ((¬ (n₁ ≤ (0 : Int))) → (t5 = t3))) → (((-4611686018427387904) ≤ t5) ∧ (t5 ≤ 4611686018427387903) ∧ ((0 ≤ t5) ∧ (t5 ≤ (1000 * n₁))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₀_correct : sum₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₀_fn]) (.cons .nil sum₀_body) (by simp)

/-- `next32`, which has no contract. -/
def next32₇_val : Value := .clos [] ⟨5, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨5, "x"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) [(⟨0, "sum"⟩, sum₀_fn.clos)]

/-- The proof obligation of the top-level expression `(let %t2 = (next32 2147483647) in (let %t1 = (sum 10) in (let %r = (%t1 + %t2) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum₀_fn] (.letin ⟨8, "%t2"⟩ (.app (.var ⟨7, "next32"⟩) (.int 2147483647)) (.letin ⟨9, "%t1"⟩ (.app (.var ⟨0, "sum"⟩) (.int 10)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨9, "%t1"⟩) (.var ⟨8, "%t2"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨7, "next32"⟩, next32₇_val), (⟨0, "sum"⟩, sum₀_fn.clos)] μ := by
  simp [next32₇_val, sum₀_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %t2 = (next32 2147483647) in (let %t1 = (sum 10) in (let %r = (%t1 + %t2) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨8, "%t2"⟩ (.app (.var ⟨7, "next32"⟩) (.int 2147483647)) (.letin ⟨9, "%t1"⟩ (.app (.var ⟨0, "sum"⟩) (.int 10)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨9, "%t1"⟩) (.var ⟨8, "%t2"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨7, "next32"⟩, next32₇_val), (⟨0, "sum"⟩, sum₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₀_fn]) (.cons .nil sum₀_body) (top1_wp μ)
