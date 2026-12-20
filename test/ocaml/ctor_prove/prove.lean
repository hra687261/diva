import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let succ_opt x = ...`, with its contract. -/
def succ_opt₅_fn : RecFun where
  name := ⟨5, "succ_opt"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨2, "o"⟩ (.ctor ⟨1, "Some"⟩ (.var ⟨0, "x"⟩)) (.ctorCase (.var ⟨2, "o"⟩) ⟨1, "Some"⟩ ⟨3, "y"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨3, "y"⟩) (.int 1)) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 0)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₆ : Int), arg0 = .int x₀ ∧ res = .int result₆ ∧ ((-4611686018427387904) ≤ result₆) ∧ (result₆ ≤ 4611686018427387903) ∧ (result₆ = (x₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `succ_opt`. If the proof fails, write one by hand. -/
theorem succ_opt₅_body : succ_opt₅_fn.BodyOk .none [succ_opt₅_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun result₆ : Int => ((-4611686018427387904) ≤ result₆) ∧ (result₆ ≤ 4611686018427387903) ∧ (result₆ = (x₀ + 1)))
    [(⟨5, "succ_opt"⟩, none)] [none] []
    (.allVal (.vgives (.ctor ⟨1, "Some"⟩ (.int (.var ⟨0, "x"⟩))) (.tmp 0)) (.and (.isCtor (.tmp 0)) (.allVal (.imp (.vok (.payload ⟨1, "Some"⟩ (.tmp 0))) (.vgives (.payload ⟨1, "Some"⟩ (.tmp 0)) (.tmp 1))) (.and (.imp (.vok (.payload ⟨1, "Some"⟩ (.tmp 0))) (.isInt (.tmp 1))) (.allTmp (.imp (.vok (.payload ⟨1, "Some"⟩ (.tmp 0))) (.veq (.tmp 1) (.int (.tmp 2)))) (.allTmp (.imp (.vok (.payload ⟨1, "Some"⟩ (.tmp 0))) (.eq (.tmp 3) (.add (.tmp 2) (.lit 1)))) (.allTmp (.imp (.vok (.payload ⟨1, "Some"⟩ (.tmp 0))) (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 3)) (.iff (.not (.eq (.tmp 4) (.lit 0))) (.le (.tmp 3) (.lit 4611686018427387903)))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 3))) (.iff (.not (.eq (.tmp 4) (.lit 0))) .ff)))) (.and (.imp (.vok (.payload ⟨1, "Some"⟩ (.tmp 0))) (.not (.eq (.tmp 4) (.lit 0)))) (.allTmp (.and (.imp (.vok (.payload ⟨1, "Some"⟩ (.tmp 0))) (.eq (.tmp 5) (.tmp 3))) (.imp (.not (.vok (.payload ⟨1, "Some"⟩ (.tmp 0)))) (.eq (.tmp 5) (.lit 0)))) (.app 0 [(.int (.tmp 5))]))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.ctor ⟨1, "Some"⟩ (Value.int x₀))) = .ok t0) → ((Value.isCtor t0 = true) ∧ (∀ t1 : Value, ((Outcome.isOk (payloadV ⟨1, "Some"⟩ t0) = true) → ((payloadV ⟨1, "Some"⟩ t0) = .ok t1)) → (((Outcome.isOk (payloadV ⟨1, "Some"⟩ t0) = true) → (Value.isInt t1 = true)) ∧ (∀ t2 : Int, ((Outcome.isOk (payloadV ⟨1, "Some"⟩ t0) = true) → (t1 = (Value.int t2))) → (∀ t3 : Int, ((Outcome.isOk (payloadV ⟨1, "Some"⟩ t0) = true) → (t3 = (t2 + (1 : Int)))) → (∀ t4 : Int, ((Outcome.isOk (payloadV ⟨1, "Some"⟩ t0) = true) → ((((-4611686018427387904 : Int) ≤ t3) → ((¬ (t4 = (0 : Int))) ↔ (t3 ≤ (4611686018427387903 : Int)))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t3)) → ((¬ (t4 = (0 : Int))) ↔ False)))) → (((Outcome.isOk (payloadV ⟨1, "Some"⟩ t0) = true) → (¬ (t4 = (0 : Int)))) ∧ (∀ t5 : Int, (((Outcome.isOk (payloadV ⟨1, "Some"⟩ t0) = true) → (t5 = t3)) ∧ ((¬ (Outcome.isOk (payloadV ⟨1, "Some"⟩ t0) = true)) → (t5 = (0 : Int)))) → (((-4611686018427387904) ≤ t5) ∧ (t5 ≤ 4611686018427387903) ∧ (t5 = (x₀ + 1)))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `succ_opt` meets its contract: every call of `succ_opt` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem succ_opt₅_correct : succ_opt₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [succ_opt₅_fn]) (.cons .nil succ_opt₅_body) (by simp)
