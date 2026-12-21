import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `second`. -/
def second₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₄ : Int), arg0 = .int x₀ ∧ res = .int result₄ ∧ (result₄ = (x₀ + 4))
      | _, _, _, _ => False }

/-- `let second x = ...`, with its contract. -/
def second₃_fn : RecFun where
  name := ⟨3, "second"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨1, "a"⟩ (.alloc 0 (.int 3) (.var ⟨0, "x"⟩)) (.letin ⟨2, "_"⟩ (.set (.var ⟨1, "a"⟩) (.int 1) (.binop .add (.var ⟨0, "x"⟩) (.int 1))) (.binop .add (.get (.var ⟨1, "a"⟩) (.int 1)) (.len (.var ⟨1, "a"⟩)))))
  ρ := []
  spec := second₃_spec

/-- The result of `second` is an integer. -/
theorem second₃_gives : second₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [second₃_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `second`. If the proof fails, write one by hand. -/
theorem second₃_body : second₃_fn.BodyOk .none [second₃_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] [] []
    (fun (result₄_v : Value) (μ' : Store) => ∃ (result₄ : Int), result₄_v = .int result₄ ∧ (result₄ = (x₀ + 4)))
    [(⟨3, "second"⟩, none)] [.value] [] [] true
    (.and (.ok .init (.alloc (.int (.lit 3)) (.int (.var ⟨0, "x"⟩)))) (.forall_ .val (.gives .init (.alloc (.int (.lit 3)) (.int (.var ⟨0, "x"⟩))) (.tmp 0)) (.and (.ok (.after .init (.alloc (.int (.lit 3)) (.int (.var ⟨0, "x"⟩)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.add (.var ⟨0, "x"⟩) (.lit 1))))) (.and (.ok (.after (.after .init (.alloc (.int (.lit 3)) (.int (.var ⟨0, "x"⟩)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.add (.var ⟨0, "x"⟩) (.lit 1))))) (.get (.tmp 0) (.int (.lit 1)))) (.forall_ .val (.gives (.after (.after .init (.alloc (.int (.lit 3)) (.int (.var ⟨0, "x"⟩)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.add (.var ⟨0, "x"⟩) (.lit 1))))) (.get (.tmp 0) (.int (.lit 1))) (.tmp 1)) (.and (.ok (.after (.after .init (.alloc (.int (.lit 3)) (.int (.var ⟨0, "x"⟩)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.add (.var ⟨0, "x"⟩) (.lit 1))))) (.len (.tmp 0))) (.forall_ .val (.gives (.after (.after .init (.alloc (.int (.lit 3)) (.int (.var ⟨0, "x"⟩)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.add (.var ⟨0, "x"⟩) (.lit 1))))) (.len (.tmp 0)) (.tmp 2)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 3))) (.and (.isInt (.tmp 2)) (.forall_ .int (.veq (.tmp 2) (.int (.tmp 4))) (.post (.after (.after .init (.alloc (.int (.lit 3)) (.int (.var ⟨0, "x"⟩)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.add (.var ⟨0, "x"⟩) (.lit 1))))) [(.int (.add (.tmp 3) (.tmp 4)))]))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₄, hres, h⟩ => .intro x₀ (.intro result₄ (⟨rfl, hres, h⟩)))
  kernel_show (((Outcome.isOk (allocV μ (Value.int (3 : Int)) (Value.int x₀)).1 = true) ∧ (∀ t0 : Value, ((allocV μ (Value.int (3 : Int)) (Value.int x₀)).1 = .ok t0) → ((Outcome.isOk (setV (allocV μ (Value.int (3 : Int)) (Value.int x₀)).2 t0 (Value.int (1 : Int)) (Value.int (x₀ + (1 : Int)))).1 = true) ∧ ((Outcome.isOk (getV (setV (allocV μ (Value.int (3 : Int)) (Value.int x₀)).2 t0 (Value.int (1 : Int)) (Value.int (x₀ + (1 : Int)))).2 t0 (Value.int (1 : Int))) = true) ∧ (∀ t1 : Value, ((getV (setV (allocV μ (Value.int (3 : Int)) (Value.int x₀)).2 t0 (Value.int (1 : Int)) (Value.int (x₀ + (1 : Int)))).2 t0 (Value.int (1 : Int))) = .ok t1) → ((Outcome.isOk (lenV (setV (allocV μ (Value.int (3 : Int)) (Value.int x₀)).2 t0 (Value.int (1 : Int)) (Value.int (x₀ + (1 : Int)))).2 t0) = true) ∧ (∀ t2 : Value, ((lenV (setV (allocV μ (Value.int (3 : Int)) (Value.int x₀)).2 t0 (Value.int (1 : Int)) (Value.int (x₀ + (1 : Int)))).2 t0) = .ok t2) → ((Value.isInt t1 = true) ∧ (∀ t3 : Int, (t1 = (Value.int t3)) → ((Value.isInt t2 = true) ∧ (∀ t4 : Int, (t2 = (Value.int t4)) → (∃ (result₄ : Int), (Value.int (t3 + t4)) = .int result₄ ∧ (result₄ = (x₀ + 4)))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `second` meets its contract: every call of `second` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem second₃_correct : second₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [second₃_fn]) (.cons .nil second₃_body) (by simp)
