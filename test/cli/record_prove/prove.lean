import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let sum a = ...`, with its contract. -/
def sum₂_fn : RecFun where
  name := ⟨2, "sum"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.letin ⟨1, "p"⟩ (.record [(.var ⟨0, "a"⟩), (.int 2)]) (.binop .add (.field (.var ⟨1, "p"⟩) 0) (.field (.var ⟨1, "p"⟩) 1)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₀ : Int) (result₃ : Int), arg0 = .int a₀ ∧ res = .int result₃ ∧ (result₃ = (a₀ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₂_body : sum₂_fn.BodyOk .none [sum₂_fn] := by
  intro va μ ⟨a₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "a"⟩] [] []
    (fun result₃ : Int => (result₃ = (a₀ + 2)))
    [(⟨2, "sum"⟩, none)] [none] [] []
    (.forallVal (.vgives (.record (.cons (.int (.var ⟨0, "a"⟩)) (.cons (.int (.lit 2)) .nil))) (.tmp 0)) (.and (.vok (.field 0 (.tmp 0))) (.forallVal (.vgives (.field 0 (.tmp 0)) (.tmp 1)) (.and (.vok (.field 1 (.tmp 0))) (.forallVal (.vgives (.field 1 (.tmp 0)) (.tmp 2)) (.and (.isInt (.tmp 1)) (.forallInt (.veq (.tmp 1) (.int (.tmp 3))) (.and (.isInt (.tmp 2)) (.forallInt (.veq (.tmp 2) (.int (.tmp 4))) (.app 0 [(.int (.add (.tmp 3) (.tmp 4)))]))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro a₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int a₀) (Value.cons (Value.int (2 : Int)) Value.nil))))) = .ok t0) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t1 : Value, ((fieldV t0 0) = .ok t1) → ((Outcome.isOk (fieldV t0 1) = true) ∧ (∀ t2 : Value, ((fieldV t0 1) = .ok t2) → ((Value.isInt t1 = true) ∧ (∀ t3 : Int, (t1 = (Value.int t3)) → ((Value.isInt t2 = true) ∧ (∀ t4 : Int, (t2 = (Value.int t4)) → (((t3 + t4) = (a₀ + 2)))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₂_correct : sum₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₂_fn]) (.cons .nil sum₂_body) (by simp)

/-- `let bump a = ...`, with its contract. -/
def bump₇_fn : RecFun where
  name := ⟨7, "bump"⟩
  recursive := false
  x := ⟨4, "a"⟩
  body := (.letin ⟨5, "q"⟩ (.record [(.var ⟨4, "a"⟩), (.int 1)]) (.letin ⟨6, "q"⟩ (.setField (.var ⟨5, "q"⟩) 0 (.binop .add (.field (.var ⟨5, "q"⟩) 0) (.field (.var ⟨5, "q"⟩) 1))) (.field (.var ⟨6, "q"⟩) 0)))
  ρ := [(⟨2, "sum"⟩, sum₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₄ : Int), arg0 = .int a₄ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₄ : Int) (result₈ : Int), arg0 = .int a₄ ∧ res = .int result₈ ∧ (result₈ = (a₄ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₇_body : bump₇_fn.BodyOk .none [bump₇_fn, sum₂_fn] := by
  intro va μ ⟨a₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨4, "a"⟩] [] []
    (fun result₈ : Int => (result₈ = (a₄ + 1)))
    [(⟨7, "bump"⟩, none), (⟨2, "sum"⟩, none)] [none, none] [] []
    (.forallVal (.vgives (.record (.cons (.int (.var ⟨4, "a"⟩)) (.cons (.int (.lit 1)) .nil))) (.tmp 0)) (.and (.vok (.field 0 (.tmp 0))) (.forallVal (.vgives (.field 0 (.tmp 0)) (.tmp 1)) (.and (.vok (.field 1 (.tmp 0))) (.forallVal (.vgives (.field 1 (.tmp 0)) (.tmp 2)) (.and (.isInt (.tmp 1)) (.forallInt (.veq (.tmp 1) (.int (.tmp 3))) (.and (.isInt (.tmp 2)) (.forallInt (.veq (.tmp 2) (.int (.tmp 4))) (.and (.vok (.setField 0 (.tmp 0) (.int (.add (.tmp 3) (.tmp 4))))) (.forallVal (.vgives (.setField 0 (.tmp 0) (.int (.add (.tmp 3) (.tmp 4)))) (.tmp 5)) (.and (.vok (.field 0 (.tmp 5))) (.forallVal (.vgives (.field 0 (.tmp 5)) (.tmp 6)) (.and (.isInt (.tmp 6)) (.forallInt (.veq (.tmp 6) (.int (.tmp 7))) (.app 0 [(.int (.tmp 7))]))))))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro a₄ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int a₄) (Value.cons (Value.int (1 : Int)) Value.nil))))) = .ok t0) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t1 : Value, ((fieldV t0 0) = .ok t1) → ((Outcome.isOk (fieldV t0 1) = true) ∧ (∀ t2 : Value, ((fieldV t0 1) = .ok t2) → ((Value.isInt t1 = true) ∧ (∀ t3 : Int, (t1 = (Value.int t3)) → ((Value.isInt t2 = true) ∧ (∀ t4 : Int, (t2 = (Value.int t4)) → ((Outcome.isOk (setFieldV t0 0 (Value.int (t3 + t4))) = true) ∧ (∀ t5 : Value, ((setFieldV t0 0 (Value.int (t3 + t4))) = .ok t5) → ((Outcome.isOk (fieldV t5 0) = true) ∧ (∀ t6 : Value, ((fieldV t5 0) = .ok t6) → ((Value.isInt t6 = true) ∧ (∀ t7 : Int, (t6 = (Value.int t7)) → ((t7 = (a₄ + 1)))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₇_correct : bump₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump₇_fn, sum₂_fn]) (.cons (.cons .nil sum₂_body) bump₇_body) (by simp)

/-- `let wrong a = ...`, with its contract. -/
def wrong₁₁_fn : RecFun where
  name := ⟨11, "wrong"⟩
  recursive := false
  x := ⟨9, "a"⟩
  body := (.letin ⟨10, "p"⟩ (.record [(.var ⟨9, "a"⟩), (.var ⟨9, "a"⟩)]) (.field (.var ⟨10, "p"⟩) 2))
  ρ := [(⟨7, "bump"⟩, bump₇_fn.clos), (⟨2, "sum"⟩, sum₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₉ : Int), arg0 = .int a₉ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₉ : Int) (result₁₂ : Int), arg0 = .int a₉ ∧ res = .int result₁₂ ∧ (result₁₂ = a₉)
      | _, _, _, _ => False }

/-- The proof obligation of `wrong`. If the proof fails, write one by hand. -/
theorem wrong₁₁_body : wrong₁₁_fn.BodyOk .none [wrong₁₁_fn, bump₇_fn, sum₂_fn] := by
  intro va μ ⟨a₉, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨9, "a"⟩] [] []
    (fun result₁₂ : Int => (result₁₂ = a₉))
    [(⟨11, "wrong"⟩, none), (⟨7, "bump"⟩, none), (⟨2, "sum"⟩, none)] [none, none, none] [] []
    (.forallVal (.vgives (.record (.cons (.int (.var ⟨9, "a"⟩)) (.cons (.int (.var ⟨9, "a"⟩)) .nil))) (.tmp 0)) (.and (.vok (.field 2 (.tmp 0))) (.forallVal (.vgives (.field 2 (.tmp 0)) (.tmp 1)) (.and (.isInt (.tmp 1)) (.forallInt (.veq (.tmp 1) (.int (.tmp 2))) (.app 0 [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro a₉ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int a₉) (Value.cons (Value.int a₉) Value.nil))))) = .ok t0) → ((Outcome.isOk (fieldV t0 2) = true) ∧ (∀ t1 : Value, ((fieldV t0 2) = .ok t1) → ((Value.isInt t1 = true) ∧ (∀ t2 : Int, (t1 = (Value.int t2)) → ((t2 = a₉))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `wrong` meets its contract: every call of `wrong` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem wrong₁₁_correct : wrong₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [wrong₁₁_fn, bump₇_fn, sum₂_fn]) (.cons (.cons (.cons .nil sum₂_body) bump₇_body) wrong₁₁_body) (by simp)

/-- The contract of `bump` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def bump₇_ispec : Vc.IntSpec where
  pre := fun
    | [.int a₄] => True
    | _ => False
  post := fun
    | [.int a₄, .int result₈] => (result₈ = (a₄ + 1))
    | _ => False

/-- `bump₇_ispec` says what the contract of `bump` says. -/
theorem bump₇_link : bump₇_ispec.Link bump₇_fn.spec := by
  constructor
  · intro vs _ h
    simp only [bump₇_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [bump₇_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `sum` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def sum₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int a₀] => True
    | _ => False
  post := fun
    | [.int a₀, .int result₃] => (result₃ = (a₀ + 2))
    | _ => False

/-- `sum₂_ispec` says what the contract of `sum` says. -/
theorem sum₂_link : sum₂_ispec.Link sum₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [sum₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [sum₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `((sum 1) + (bump 2))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [wrong₁₁_fn, bump₇_fn, sum₂_fn] (.binop .add (.app (.var ⟨2, "sum"⟩) (.int 1)) (.app (.var ⟨7, "bump"⟩) (.int 2))) (fun _ _ => True) [(⟨11, "wrong"⟩, wrong₁₁_fn.clos), (⟨7, "bump"⟩, bump₇_fn.clos), (⟨2, "sum"⟩, sum₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨11, "wrong"⟩, none), (⟨7, "bump"⟩, some 1), (⟨2, "sum"⟩, some 1)] [none, some bump₇_ispec, some sum₂_ispec]
    (.and (.app 5 [(.int (.lit 1))]) (.forallInt (.app 6 [(.int (.lit 1)), (.int (.tmp 0))]) (.app 3 [(.int (.lit 2))])))
    (by decide +kernel) (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, bump₇_link, sum₂_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((True) ∧ (∀ t0 : Int, ((t0 = ((1 : Int) + 2))) → (True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `((sum 1) + (bump 2))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.binop .add (.app (.var ⟨2, "sum"⟩) (.int 1)) (.app (.var ⟨7, "bump"⟩) (.int 2))) (fun _ _ => True) [(⟨11, "wrong"⟩, wrong₁₁_fn.clos), (⟨7, "bump"⟩, bump₇_fn.clos), (⟨2, "sum"⟩, sum₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [wrong₁₁_fn, bump₇_fn, sum₂_fn]) (.cons (.cons (.cons .nil sum₂_body) bump₇_body) wrong₁₁_body) (top1_wp μ)
