import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let sum a = ...`, with its contract. -/
def sum₄_fn : RecFun where
  name := ⟨4, "sum"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.letin ⟨1, "p"⟩ (.record [(.var ⟨0, "a"⟩), (.int 2)]) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨1, "p"⟩) 0) (.field (.var ⟨1, "p"⟩) 0)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨1, "p"⟩) 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ (isSInt32 a₀) ∧ ((a₀ > 0) ∧ (a₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₀ : Int) («%result₅» : Int), arg0 = .int a₀ ∧ res = .int «%result₅» ∧ (isSInt32 «%result₅») ∧ («%result₅» = ((2 * a₀) + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₄_body : sum₄_fn.BodyOk .none [sum₄_fn] := by
  intro va μ ⟨a₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "a"⟩] [] []
    (fun «%result₅» : Int => (isSInt32 «%result₅») ∧ («%result₅» = ((2 * a₀) + 2)))
    [(⟨4, "sum"⟩, none)] [none] []
    (.allVal (.vgives (.record (.cons (.int (.var ⟨0, "a"⟩)) (.cons (.int (.lit 2)) .nil))) (.tmp 0)) (.and (.vok (.field 0 (.tmp 0))) (.allVal (.vgives (.field 0 (.tmp 0)) (.tmp 1)) (.and (.vok (.field 0 (.tmp 0))) (.allVal (.vgives (.field 0 (.tmp 0)) (.tmp 2)) (.and (.isInt (.tmp 1)) (.allTmp (.veq (.tmp 1) (.int (.tmp 3))) (.and (.isInt (.tmp 2)) (.allTmp (.veq (.tmp 2) (.int (.tmp 4))) (.allTmp (.eq (.tmp 5) (.add (.tmp 3) (.tmp 4))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 5)) (.iff (.not (.eq (.tmp 6) (.lit 0))) (.le (.tmp 5) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 5))) (.iff (.not (.eq (.tmp 6) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 6) (.lit 0))) (.and (.vok (.field 1 (.tmp 0))) (.allVal (.vgives (.field 1 (.tmp 0)) (.tmp 7)) (.and (.isInt (.tmp 7)) (.allTmp (.veq (.tmp 7) (.int (.tmp 8))) (.allTmp (.eq (.tmp 9) (.add (.tmp 5) (.tmp 8))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 9)) (.iff (.not (.eq (.tmp 10) (.lit 0))) (.le (.tmp 9) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 9))) (.iff (.not (.eq (.tmp 10) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 10) (.lit 0))) (.app 0 [(.int (.tmp 9))]))))))))))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro a₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int a₀) (Value.cons (Value.int (2 : Int)) Value.nil))))) = .ok t0) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t1 : Value, ((fieldV t0 0) = .ok t1) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t2 : Value, ((fieldV t0 0) = .ok t2) → ((Value.isInt t1 = true) ∧ (∀ t3 : Int, (t1 = (Value.int t3)) → ((Value.isInt t2 = true) ∧ (∀ t4 : Int, (t2 = (Value.int t4)) → (∀ t5 : Int, (t5 = (t3 + t4)) → (∀ t6 : Int, ((((-2147483648 : Int) ≤ t5) → ((¬ (t6 = (0 : Int))) ↔ (t5 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t5)) → ((¬ (t6 = (0 : Int))) ↔ False))) → ((¬ (t6 = (0 : Int))) ∧ ((Outcome.isOk (fieldV t0 1) = true) ∧ (∀ t7 : Value, ((fieldV t0 1) = .ok t7) → ((Value.isInt t7 = true) ∧ (∀ t8 : Int, (t7 = (Value.int t8)) → (∀ t9 : Int, (t9 = (t5 + t8)) → (∀ t10 : Int, ((((-2147483648 : Int) ≤ t9) → ((¬ (t10 = (0 : Int))) ↔ (t9 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t9)) → ((¬ (t10 = (0 : Int))) ↔ False))) → ((¬ (t10 = (0 : Int))) ∧ ((isSInt32 t9) ∧ (t9 = ((2 * a₀) + 2)))))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₄_correct : sum₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₄_fn]) (.cons .nil sum₄_body) (by simp)

/-- `let bump a = ...`, with its contract. -/
def bump₁₀_fn : RecFun where
  name := ⟨10, "bump"⟩
  recursive := false
  x := ⟨6, "a"⟩
  body := (.letin ⟨7, "q"⟩ (.record [(.var ⟨6, "a"⟩), (.int 1)]) (.letin ⟨9, "q"⟩ (.setField (.var ⟨7, "q"⟩) 0 (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨7, "q"⟩) 0) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.field (.var ⟨9, "q"⟩) 0)))
  ρ := [(⟨4, "sum"⟩, sum₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₆ : Int), arg0 = .int a₆ ∧ (isSInt32 a₆) ∧ ((a₆ > 0) ∧ (a₆ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₆ : Int) («%result₁₁» : Int), arg0 = .int a₆ ∧ res = .int «%result₁₁» ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = (a₆ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₁₀_body : bump₁₀_fn.BodyOk .none [bump₁₀_fn, sum₄_fn] := by
  intro va μ ⟨a₆, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨6, "a"⟩] [] []
    (fun «%result₁₁» : Int => (isSInt32 «%result₁₁») ∧ («%result₁₁» = (a₆ + 1)))
    [(⟨10, "bump"⟩, none), (⟨4, "sum"⟩, none)] [none, none] []
    (.allVal (.vgives (.record (.cons (.int (.var ⟨6, "a"⟩)) (.cons (.int (.lit 1)) .nil))) (.tmp 0)) (.and (.vok (.field 0 (.tmp 0))) (.allVal (.vgives (.field 0 (.tmp 0)) (.tmp 1)) (.and (.isInt (.tmp 1)) (.allTmp (.veq (.tmp 1) (.int (.tmp 2))) (.allTmp (.eq (.tmp 3) (.add (.tmp 2) (.lit 1))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 3)) (.iff (.not (.eq (.tmp 4) (.lit 0))) (.le (.tmp 3) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 3))) (.iff (.not (.eq (.tmp 4) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 4) (.lit 0))) (.and (.vok (.setField 0 (.tmp 0) (.int (.tmp 3)))) (.allVal (.vgives (.setField 0 (.tmp 0) (.int (.tmp 3))) (.tmp 5)) (.and (.vok (.field 0 (.tmp 5))) (.allVal (.vgives (.field 0 (.tmp 5)) (.tmp 6)) (.and (.isInt (.tmp 6)) (.allTmp (.veq (.tmp 6) (.int (.tmp 7))) (.app 0 [(.int (.tmp 7))])))))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro a₆ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int a₆) (Value.cons (Value.int (1 : Int)) Value.nil))))) = .ok t0) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t1 : Value, ((fieldV t0 0) = .ok t1) → ((Value.isInt t1 = true) ∧ (∀ t2 : Int, (t1 = (Value.int t2)) → (∀ t3 : Int, (t3 = (t2 + (1 : Int))) → (∀ t4 : Int, ((((-2147483648 : Int) ≤ t3) → ((¬ (t4 = (0 : Int))) ↔ (t3 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t3)) → ((¬ (t4 = (0 : Int))) ↔ False))) → ((¬ (t4 = (0 : Int))) ∧ ((Outcome.isOk (setFieldV t0 0 (Value.int t3)) = true) ∧ (∀ t5 : Value, ((setFieldV t0 0 (Value.int t3)) = .ok t5) → ((Outcome.isOk (fieldV t5 0) = true) ∧ (∀ t6 : Value, ((fieldV t5 0) = .ok t6) → ((Value.isInt t6 = true) ∧ (∀ t7 : Int, (t6 = (Value.int t7)) → ((isSInt32 t7) ∧ (t7 = (a₆ + 1))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₁₀_correct : bump₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump₁₀_fn, sum₄_fn]) (.cons (.cons .nil sum₄_body) bump₁₀_body) (by simp)

/-- The contract of `bump` on integers and lists, for the calls in the proofs by `vc`. -/
def bump₁₀_ispec : Vc.IntSpec where
  pre := fun
    | [.int a₆] => (isSInt32 a₆) ∧ ((a₆ > 0) ∧ (a₆ < 100))
    | _ => False
  post := fun
    | [.int a₆, .int «%result₁₁»] => (isSInt32 «%result₁₁») ∧ («%result₁₁» = (a₆ + 1))
    | _ => False

/-- `bump₁₀_ispec` says what the contract of `bump` says. -/
theorem bump₁₀_link : bump₁₀_ispec.Link bump₁₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [bump₁₀_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [bump₁₀_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `sum` on integers and lists, for the calls in the proofs by `vc`. -/
def sum₄_ispec : Vc.IntSpec where
  pre := fun
    | [.int a₀] => (isSInt32 a₀) ∧ ((a₀ > 0) ∧ (a₀ < 100))
    | _ => False
  post := fun
    | [.int a₀, .int «%result₅»] => (isSInt32 «%result₅») ∧ («%result₅» = ((2 * a₀) + 2))
    | _ => False

/-- `sum₄_ispec` says what the contract of `sum` says. -/
theorem sum₄_link : sum₄_ispec.Link sum₄_fn.spec := by
  constructor
  · intro vs _ h
    simp only [sum₄_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [sum₄_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let %r = ((sum 10) + (bump 1)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [bump₁₀_fn, sum₄_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨4, "sum"⟩) (.int 10)) (.app (.var ⟨10, "bump"⟩) (.int 1))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨10, "bump"⟩, bump₁₀_fn.clos), (⟨4, "sum"⟩, sum₄_fn.clos)] μ := by
  apply Vc.vc_top [(⟨10, "bump"⟩, some 1), (⟨4, "sum"⟩, some 1)] [some bump₁₀_ispec, some sum₄_ispec]
    (.and (.app 3 [(.int (.lit 10))]) (.allTmp (.app 4 [(.int (.lit 10)), (.int (.tmp 0))]) (.and (.app 1 [(.int (.lit 1))]) (.allTmp (.app 2 [(.int (.lit 1)), (.int (.tmp 1))]) (.allTmp (.eq (.tmp 2) (.add (.tmp 0) (.tmp 1))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 2)) (.iff (.not (.eq (.tmp 3) (.lit 0))) (.le (.tmp 2) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 2))) (.iff (.not (.eq (.tmp 3) (.lit 0))) .ff))) (.not (.eq (.tmp 3) (.lit 0)))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨bump₁₀_link, sum₄_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isSInt32 (10 : Int)) ∧ (((10 : Int) > 0) ∧ ((10 : Int) < 100))) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ (t0 = ((2 * (10 : Int)) + 2))) → (((isSInt32 (1 : Int)) ∧ (((1 : Int) > 0) ∧ ((1 : Int) < 100))) ∧ (∀ t1 : Int, ((isSInt32 t1) ∧ (t1 = ((1 : Int) + 1))) → (∀ t2 : Int, (t2 = (t0 + t1)) → (∀ t3 : Int, ((((-2147483648 : Int) ≤ t2) → ((¬ (t3 = (0 : Int))) ↔ (t2 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t2)) → ((¬ (t3 = (0 : Int))) ↔ False))) → (¬ (t3 = (0 : Int)))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let %r = ((sum 10) + (bump 1)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨4, "sum"⟩) (.int 10)) (.app (.var ⟨10, "bump"⟩) (.int 1))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨10, "bump"⟩, bump₁₀_fn.clos), (⟨4, "sum"⟩, sum₄_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [bump₁₀_fn, sum₄_fn]) (.cons (.cons .nil sum₄_body) bump₁₀_body) (top1_wp μ)
