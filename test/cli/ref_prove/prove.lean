import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `add`. -/
def add₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₄ : Int), arg0 = .int x₀ ∧ res = .int result₄ ∧ (result₄ = (x₀ + 1))
      | _, _, _, _ => False }

/-- `let add x = ...`, with its contract. -/
def add₃_fn : RecFun where
  name := ⟨3, "add"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨1, "r"⟩ (.ref 0 (.int 1)) (.letin ⟨2, "_"⟩ (.assign (.var ⟨1, "r"⟩) (.binop .add (.deref (.var ⟨1, "r"⟩)) (.var ⟨0, "x"⟩))) (.deref (.var ⟨1, "r"⟩))))
  ρ := []
  spec := add₃_spec

/-- The result of `add` is an integer. -/
theorem add₃_gives : add₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [add₃_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₃_body : add₃_fn.BodyOk .none [add₃_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] [] []
    (fun (result₄_v : Value) (μ' : Store) => ∃ (result₄ : Int), result₄_v = .int result₄ ∧ (result₄ = (x₀ + 1)))
    [(⟨3, "add"⟩, none)] [.value] [] [] true
    (.and (.ok .init (.ref (.int (.lit 1)))) (.forall_ .val (.gives .init (.ref (.int (.lit 1))) (.tmp 0)) (.and (.ok (.after .init (.ref (.int (.lit 1)))) (.deref (.tmp 0))) (.forall_ .val (.gives (.after .init (.ref (.int (.lit 1)))) (.deref (.tmp 0)) (.tmp 1)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 2))) (.and (.ok (.after .init (.ref (.int (.lit 1)))) (.assign (.tmp 0) (.int (.add (.tmp 2) (.var ⟨0, "x"⟩))))) (.and (.ok (.after (.after .init (.ref (.int (.lit 1)))) (.assign (.tmp 0) (.int (.add (.tmp 2) (.var ⟨0, "x"⟩))))) (.deref (.tmp 0))) (.forall_ .val (.gives (.after (.after .init (.ref (.int (.lit 1)))) (.assign (.tmp 0) (.int (.add (.tmp 2) (.var ⟨0, "x"⟩))))) (.deref (.tmp 0)) (.tmp 3)) (.and (.isInt (.tmp 3)) (.forall_ .int (.veq (.tmp 3) (.int (.tmp 4))) (.post (.after (.after .init (.ref (.int (.lit 1)))) (.assign (.tmp 0) (.int (.add (.tmp 2) (.var ⟨0, "x"⟩))))) [(.int (.tmp 4))]))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₄, hres, h⟩ => .intro x₀ (.intro result₄ (⟨rfl, hres, h⟩)))
  kernel_show (((Outcome.isOk (refV μ (Value.int (1 : Int))).1 = true) ∧ (∀ t0 : Value, ((refV μ (Value.int (1 : Int))).1 = .ok t0) → ((Outcome.isOk (derefV (μ ++ [[(Value.int (1 : Int))]]) t0) = true) ∧ (∀ t1 : Value, ((derefV (μ ++ [[(Value.int (1 : Int))]]) t0) = .ok t1) → ((Value.isInt t1 = true) ∧ (∀ t2 : Int, (t1 = (Value.int t2)) → ((Outcome.isOk (assignV (μ ++ [[(Value.int (1 : Int))]]) t0 (Value.int (t2 + x₀))).1 = true) ∧ ((Outcome.isOk (derefV (assignV (μ ++ [[(Value.int (1 : Int))]]) t0 (Value.int (t2 + x₀))).2 t0) = true) ∧ (∀ t3 : Value, ((derefV (assignV (μ ++ [[(Value.int (1 : Int))]]) t0 (Value.int (t2 + x₀))).2 t0) = .ok t3) → ((Value.isInt t3 = true) ∧ (∀ t4 : Int, (t3 = (Value.int t4)) → (∃ (result₄ : Int), (Value.int t4) = .int result₄ ∧ (result₄ = (x₀ + 1)))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₃_correct : add₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add₃_fn]) (.cons .nil add₃_body) (by simp)
