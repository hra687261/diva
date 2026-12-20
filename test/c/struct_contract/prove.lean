import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let nextX p = ...`, with its contract. -/
def nextX₂_fn : RecFun where
  name := ⟨2, "nextX"⟩
  recursive := false
  x := ⟨0, "p"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨0, "p"⟩) 0) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₀_0 : Int) (p₀_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ ((0 ≤ p₀_0) ∧ (p₀_0 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₀_0 : Int) (p₀_1 : Int) (result₃ : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ res = .int result₃ ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ (isSInt32 result₃) ∧ (result₃ = (p₀_0 + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `nextX`. If the proof fails, write one by hand. -/
theorem nextX₂_body : nextX₂_fn.BodyOk .none [nextX₂_fn] := by
  intro p₀ μ ⟨p₀_0, p₀_1, hva, hr0, hr1, hpre⟩
  apply Vc.vc_body [] [⟨0, "p"⟩] []
    (fun result₃ : Int => (isSInt32 result₃) ∧ (result₃ = (p₀_0 + 1)))
    [(⟨2, "nextX"⟩, none)] [none] [] []
    (.and (.vok (.field 0 (.var ⟨0, "p"⟩))) (.forallVal (.vgives (.field 0 (.var ⟨0, "p"⟩)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.forallInt (.eq (.tmp 2) (.add (.tmp 1) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.app 0 [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro p₀_0 (.intro p₀_1 (.intro r (⟨hva, rfl, hr0, hr1, h⟩))))
  kernel_show (((Outcome.isOk (fieldV p₀ 0) = true) ∧ (∀ t0 : Value, ((fieldV p₀ 0) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 + (1 : Int))) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ ((isSInt32 t2) ∧ (t2 = (p₀_0 + 1))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `nextX` meets its contract: every call of `nextX` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem nextX₂_correct : nextX₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [nextX₂_fn]) (.cons .nil nextX₂_body) (by simp)

/-- `let withY p d = ...`, with its contract. -/
def withY₇_fn : RecFun where
  name := ⟨7, "withY"⟩
  recursive := false
  x := ⟨4, "p"⟩
  rest := [⟨5, "d"⟩]
  body := (.letin ⟨6, "p"⟩ (.setField (.var ⟨4, "p"⟩) 1 (.var ⟨5, "d"⟩)) (.var ⟨6, "p"⟩))
  ρ := [(⟨2, "nextX"⟩, nextX₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (p₄_0 : Int) (p₄_1 : Int) (d₅ : Int), arg0 = .record [.int p₄_0, .int p₄_1] ∧ arg1 = .int d₅ ∧ isSInt32 p₄_0 ∧ isSInt32 p₄_1 ∧ (isSInt32 d₅) ∧ ((0 ≤ d₅) ∧ (d₅ ≤ 10))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (p₄_0 : Int) (p₄_1 : Int) (d₅ : Int) (result₈_0 : Int) (result₈_1 : Int), arg0 = .record [.int p₄_0, .int p₄_1] ∧ arg1 = .int d₅ ∧ res = .record [.int result₈_0, .int result₈_1] ∧ isSInt32 p₄_0 ∧ isSInt32 p₄_1 ∧ isSInt32 result₈_0 ∧ isSInt32 result₈_1 ∧ ((result₈_0 = p₄_0) ∧ (result₈_1 = d₅))
      | _, _, _, _ => False }

/-- The proof obligation of `withY`. If the proof fails, write one by hand. -/
theorem withY₇_body : withY₇_fn.BodyOk .none [withY₇_fn, nextX₂_fn] := by
  intro p₄ va1 μ ⟨p₄_0, p₄_1, d₅, hva0, hva1, hr0, hr1, hpre⟩
  subst hva1
  apply Vc.vc_body_val [⟨5, "d"⟩] [⟨4, "p"⟩] []
    (fun (result₈ : Value) => ∃ (result₈_0 : Int) (result₈_1 : Int), result₈ = .record [.int result₈_0, .int result₈_1] ∧ isSInt32 result₈_0 ∧ isSInt32 result₈_1 ∧ ((result₈_0 = p₄_0) ∧ (result₈_1 = d₅)))
    [(⟨7, "withY"⟩, none), (⟨2, "nextX"⟩, none)] [none, none] [] []
    (.and (.vok (.setField 1 (.var ⟨4, "p"⟩) (.int (.var ⟨5, "d"⟩)))) (.forallVal (.vgives (.setField 1 (.var ⟨4, "p"⟩) (.int (.var ⟨5, "d"⟩))) (.tmp 0)) (.app 0 [(.tmp 0)])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₈_0, result₈_1, hres, hq0, hq1, h⟩ => .intro p₄_0 (.intro p₄_1 (.intro d₅ (.intro result₈_0 (.intro result₈_1 (⟨hva0, rfl, hres, hr0, hr1, hq0, hq1, h⟩))))))
  kernel_show (((Outcome.isOk (setFieldV p₄ 1 (Value.int d₅)) = true) ∧ (∀ t0 : Value, ((setFieldV p₄ 1 (Value.int d₅)) = .ok t0) → (∃ (result₈_0 : Int) (result₈_1 : Int), t0 = .record [.int result₈_0, .int result₈_1] ∧ isSInt32 result₈_0 ∧ isSInt32 result₈_1 ∧ ((result₈_0 = p₄_0) ∧ (result₈_1 = d₅))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `withY` meets its contract: every call of `withY` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem withY₇_correct : withY₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [withY₇_fn, nextX₂_fn]) (.cons (.cons .nil nextX₂_body) withY₇_body) (by simp)

/-- `let width s = ...`, with its contract. -/
def width₁₁_fn : RecFun where
  name := ⟨11, "width"⟩
  recursive := false
  x := ⟨9, "s"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .sub (.field (.field (.var ⟨9, "s"⟩) 1) 0) (.field (.field (.var ⟨9, "s"⟩) 0) 0)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨7, "withY"⟩, withY₇_fn.clos), (⟨2, "nextX"⟩, nextX₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (s₉_0_0 : Int) (s₉_0_1 : Int) (s₉_1_0 : Int) (s₉_1_1 : Int), arg0 = .record [.record [.int s₉_0_0, .int s₉_0_1], .record [.int s₉_1_0, .int s₉_1_1]] ∧ isSInt32 s₉_0_0 ∧ isSInt32 s₉_0_1 ∧ isSInt32 s₉_1_0 ∧ isSInt32 s₉_1_1 ∧ ((s₉_0_0 ≤ s₉_1_0) ∧ ((0 ≤ s₉_0_0) ∧ (s₉_1_0 ≤ 1000)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₉_0_0 : Int) (s₉_0_1 : Int) (s₉_1_0 : Int) (s₉_1_1 : Int) (result₁₂ : Int), arg0 = .record [.record [.int s₉_0_0, .int s₉_0_1], .record [.int s₉_1_0, .int s₉_1_1]] ∧ res = .int result₁₂ ∧ isSInt32 s₉_0_0 ∧ isSInt32 s₉_0_1 ∧ isSInt32 s₉_1_0 ∧ isSInt32 s₉_1_1 ∧ (isSInt32 result₁₂) ∧ ((0 ≤ result₁₂) ∧ (result₁₂ ≤ 1000))
      | _, _, _, _ => False }

/-- The proof obligation of `width`. If the proof fails, write one by hand. -/
theorem width₁₁_body : width₁₁_fn.BodyOk .none [width₁₁_fn, withY₇_fn, nextX₂_fn] := by
  intro s₉ μ ⟨s₉_0_0, s₉_0_1, s₉_1_0, s₉_1_1, hva, hr0, hr1, hr2, hr3, hpre⟩
  apply Vc.vc_body [] [⟨9, "s"⟩] []
    (fun result₁₂ : Int => (isSInt32 result₁₂) ∧ ((0 ≤ result₁₂) ∧ (result₁₂ ≤ 1000)))
    [(⟨11, "width"⟩, none), (⟨7, "withY"⟩, none), (⟨2, "nextX"⟩, none)] [none, none, none] [] []
    (.and (.vok (.field 1 (.var ⟨9, "s"⟩))) (.forallVal (.vgives (.field 1 (.var ⟨9, "s"⟩)) (.tmp 0)) (.and (.vok (.field 0 (.tmp 0))) (.forallVal (.vgives (.field 0 (.tmp 0)) (.tmp 1)) (.and (.vok (.field 0 (.var ⟨9, "s"⟩))) (.forallVal (.vgives (.field 0 (.var ⟨9, "s"⟩)) (.tmp 2)) (.and (.vok (.field 0 (.tmp 2))) (.forallVal (.vgives (.field 0 (.tmp 2)) (.tmp 3)) (.and (.isInt (.tmp 1)) (.forallInt (.veq (.tmp 1) (.int (.tmp 4))) (.and (.isInt (.tmp 3)) (.forallInt (.veq (.tmp 3) (.int (.tmp 5))) (.forallInt (.eq (.tmp 6) (.sub (.tmp 4) (.tmp 5))) (.and (.and (.le (.lit (-2147483648)) (.tmp 6)) (.le (.tmp 6) (.lit 2147483647))) (.app 0 [(.int (.tmp 6))])))))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro s₉_0_0 (.intro s₉_0_1 (.intro s₉_1_0 (.intro s₉_1_1 (.intro r (⟨hva, rfl, hr0, hr1, hr2, hr3, h⟩))))))
  kernel_show (((Outcome.isOk (fieldV s₉ 1) = true) ∧ (∀ t0 : Value, ((fieldV s₉ 1) = .ok t0) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t1 : Value, ((fieldV t0 0) = .ok t1) → ((Outcome.isOk (fieldV s₉ 0) = true) ∧ (∀ t2 : Value, ((fieldV s₉ 0) = .ok t2) → ((Outcome.isOk (fieldV t2 0) = true) ∧ (∀ t3 : Value, ((fieldV t2 0) = .ok t3) → ((Value.isInt t1 = true) ∧ (∀ t4 : Int, (t1 = (Value.int t4)) → ((Value.isInt t3 = true) ∧ (∀ t5 : Int, (t3 = (Value.int t5)) → (∀ t6 : Int, (t6 = (t4 - t5)) → ((((-2147483648 : Int) ≤ t6) ∧ (t6 ≤ (2147483647 : Int))) ∧ ((isSInt32 t6) ∧ ((0 ≤ t6) ∧ (t6 ≤ 1000))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre hr0 hr1 hr2 hr3 ⊢
  all_goals split_omega

/-- `width` meets its contract: every call of `width` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem width₁₁_correct : width₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [width₁₁_fn, withY₇_fn, nextX₂_fn]) (.cons (.cons (.cons .nil nextX₂_body) withY₇_body) width₁₁_body) (by simp)

/-- `let getY p = ...`, with its contract. -/
def getY₁₄_fn : RecFun where
  name := ⟨14, "getY"⟩
  recursive := false
  x := ⟨13, "p"⟩
  body := (.field (.var ⟨13, "p"⟩) 1)
  ρ := [(⟨11, "width"⟩, width₁₁_fn.clos), (⟨7, "withY"⟩, withY₇_fn.clos), (⟨2, "nextX"⟩, nextX₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₁₃_0 : Int) (p₁₃_1 : Int), arg0 = .record [.int p₁₃_0, .int p₁₃_1] ∧ isSInt32 p₁₃_0 ∧ isSInt32 p₁₃_1 ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₁₃_0 : Int) (p₁₃_1 : Int) (result₁₅ : Int), arg0 = .record [.int p₁₃_0, .int p₁₃_1] ∧ res = .int result₁₅ ∧ isSInt32 p₁₃_0 ∧ isSInt32 p₁₃_1 ∧ (isSInt32 result₁₅) ∧ (result₁₅ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `getY`. If the proof fails, write one by hand. -/
theorem getY₁₄_body : getY₁₄_fn.BodyOk .none [getY₁₄_fn, width₁₁_fn, withY₇_fn, nextX₂_fn] := by
  intro p₁₃ μ ⟨p₁₃_0, p₁₃_1, hva, hr0, hr1, hpre⟩
  apply Vc.vc_body [] [⟨13, "p"⟩] []
    (fun result₁₅ : Int => (isSInt32 result₁₅) ∧ (result₁₅ ≥ 0))
    [(⟨14, "getY"⟩, none), (⟨11, "width"⟩, none), (⟨7, "withY"⟩, none), (⟨2, "nextX"⟩, none)] [none, none, none, none] [] []
    (.and (.vok (.field 1 (.var ⟨13, "p"⟩))) (.forallVal (.vgives (.field 1 (.var ⟨13, "p"⟩)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro p₁₃_0 (.intro p₁₃_1 (.intro r (⟨hva, rfl, hr0, hr1, h⟩))))
  kernel_show (((Outcome.isOk (fieldV p₁₃ 1) = true) ∧ (∀ t0 : Value, ((fieldV p₁₃ 1) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → ((isSInt32 t1) ∧ (t1 ≥ 0)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `getY` meets its contract: every call of `getY` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem getY₁₄_correct : getY₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [getY₁₄_fn, width₁₁_fn, withY₇_fn, nextX₂_fn]) (.cons (.cons (.cons (.cons .nil nextX₂_body) withY₇_body) width₁₁_body) getY₁₄_body) (by simp)

/-- The contract of `getY` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def getY₁₄_ispec : Vc.IntSpec where
  pre := fun
    | [p₁₃] => ∃ (p₁₃_0 : Int) (p₁₃_1 : Int), p₁₃ = .record [.int p₁₃_0, .int p₁₃_1] ∧ isSInt32 p₁₃_0 ∧ isSInt32 p₁₃_1 ∧ True
    | _ => False
  post := fun
    | [p₁₃, .int result₁₅] => ∃ (p₁₃_0 : Int) (p₁₃_1 : Int), p₁₃ = .record [.int p₁₃_0, .int p₁₃_1] ∧ isSInt32 p₁₃_0 ∧ isSInt32 p₁₃_1 ∧ (isSInt32 result₁₅) ∧ (result₁₅ ≥ 0)
    | _ => False

/-- `getY₁₄_ispec` says what the contract of `getY` says. -/
theorem getY₁₄_link : getY₁₄_ispec.Link getY₁₄_fn.spec := by
  constructor
  · intro vs _ h
    simp only [getY₁₄_ispec] at h
    split at h
    · obtain ⟨_, _, hr0, h⟩ := h
      exact ⟨_, _, hr0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [getY₁₄_ispec] at hp
    split at hp
    · obtain ⟨_, _, r, h0, hv, h⟩ := h
      exact ⟨r, hv, _, _, h0, h⟩
    · exact hp.elim

/-- The contract of `width` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def width₁₁_ispec : Vc.IntSpec where
  pre := fun
    | [s₉] => ∃ (s₉_0_0 : Int) (s₉_0_1 : Int) (s₉_1_0 : Int) (s₉_1_1 : Int), s₉ = .record [.record [.int s₉_0_0, .int s₉_0_1], .record [.int s₉_1_0, .int s₉_1_1]] ∧ isSInt32 s₉_0_0 ∧ isSInt32 s₉_0_1 ∧ isSInt32 s₉_1_0 ∧ isSInt32 s₉_1_1 ∧ ((s₉_0_0 ≤ s₉_1_0) ∧ ((0 ≤ s₉_0_0) ∧ (s₉_1_0 ≤ 1000)))
    | _ => False
  post := fun
    | [s₉, .int result₁₂] => ∃ (s₉_0_0 : Int) (s₉_0_1 : Int) (s₉_1_0 : Int) (s₉_1_1 : Int), s₉ = .record [.record [.int s₉_0_0, .int s₉_0_1], .record [.int s₉_1_0, .int s₉_1_1]] ∧ isSInt32 s₉_0_0 ∧ isSInt32 s₉_0_1 ∧ isSInt32 s₉_1_0 ∧ isSInt32 s₉_1_1 ∧ (isSInt32 result₁₂) ∧ ((0 ≤ result₁₂) ∧ (result₁₂ ≤ 1000))
    | _ => False

/-- `width₁₁_ispec` says what the contract of `width` says. -/
theorem width₁₁_link : width₁₁_ispec.Link width₁₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [width₁₁_ispec] at h
    split at h
    · obtain ⟨_, _, _, _, hr0, h⟩ := h
      exact ⟨_, _, _, _, hr0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [width₁₁_ispec] at hp
    split at hp
    · obtain ⟨_, _, _, _, r, h0, hv, h⟩ := h
      exact ⟨r, hv, _, _, _, _, h0, h⟩
    · exact hp.elim

/-- The contract of `withY` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def withY₇_ispec : Vc.IntSpec where
  pre := fun
    | [p₄, .int d₅] => ∃ (p₄_0 : Int) (p₄_1 : Int), p₄ = .record [.int p₄_0, .int p₄_1] ∧ isSInt32 p₄_0 ∧ isSInt32 p₄_1 ∧ (isSInt32 d₅) ∧ ((0 ≤ d₅) ∧ (d₅ ≤ 10))
    | _ => False
  post := fun
    | [p₄, .int d₅, result₈] => ∃ (p₄_0 : Int) (p₄_1 : Int) (result₈_0 : Int) (result₈_1 : Int), p₄ = .record [.int p₄_0, .int p₄_1] ∧ result₈ = .record [.int result₈_0, .int result₈_1] ∧ isSInt32 p₄_0 ∧ isSInt32 p₄_1 ∧ isSInt32 result₈_0 ∧ isSInt32 result₈_1 ∧ ((result₈_0 = p₄_0) ∧ (result₈_1 = d₅))
    | _ => False
  res := .value

/-- `withY₇_ispec` says what the contract of `withY` says. -/
theorem withY₇_link : withY₇_ispec.Link withY₇_fn.spec := by
  constructor
  · intro vs _ h
    simp only [withY₇_ispec] at h
    split at h
    · obtain ⟨_, _, hr0, h⟩ := h
      exact ⟨_, _, _, hr0, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [withY₇_ispec] at hp
    split at hp
    · obtain ⟨_, _, _, _, _, h0, h1, hv, h⟩ := h
      cases h1
      exact ⟨_, _, _, _, h0, hv, h⟩
    · exact hp.elim

/-- The contract of `nextX` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def nextX₂_ispec : Vc.IntSpec where
  pre := fun
    | [p₀] => ∃ (p₀_0 : Int) (p₀_1 : Int), p₀ = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ ((0 ≤ p₀_0) ∧ (p₀_0 ≤ 100))
    | _ => False
  post := fun
    | [p₀, .int result₃] => ∃ (p₀_0 : Int) (p₀_1 : Int), p₀ = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ (isSInt32 result₃) ∧ (result₃ = (p₀_0 + 1))
    | _ => False

/-- `nextX₂_ispec` says what the contract of `nextX` says. -/
theorem nextX₂_link : nextX₂_ispec.Link nextX₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [nextX₂_ispec] at h
    split at h
    · obtain ⟨_, _, hr0, h⟩ := h
      exact ⟨_, _, hr0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [nextX₂_ispec] at hp
    split at hp
    · obtain ⟨_, _, r, h0, hv, h⟩ := h
      exact ⟨r, hv, _, _, h0, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let p = {3; 4} in (let s = {p; {10; 0}} in (let q = ((withY p) 7) in (let _ = (getY q) in (let %r = ((let %r = ((nextX p) + (width s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [getY₁₄_fn, width₁₁_fn, withY₇_fn, nextX₂_fn] (.letin ⟨16, "p"⟩ (.record [(.int 3), (.int 4)]) (.letin ⟨17, "s"⟩ (.record [(.var ⟨16, "p"⟩), (.record [(.int 10), (.int 0)])]) (.letin ⟨18, "q"⟩ (.app (.app (.var ⟨7, "withY"⟩) (.var ⟨16, "p"⟩)) (.int 7)) (.letin ⟨19, "_"⟩ (.app (.var ⟨14, "getY"⟩) (.var ⟨18, "q"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨2, "nextX"⟩) (.var ⟨16, "p"⟩)) (.app (.var ⟨11, "width"⟩) (.var ⟨17, "s"⟩))) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨18, "q"⟩) 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))) (fun _ _ => True) [(⟨14, "getY"⟩, getY₁₄_fn.clos), (⟨11, "width"⟩, width₁₁_fn.clos), (⟨7, "withY"⟩, withY₇_fn.clos), (⟨2, "nextX"⟩, nextX₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨14, "getY"⟩, some 1), (⟨11, "width"⟩, some 1), (⟨7, "withY"⟩, some 2), (⟨2, "nextX"⟩, some 1)] [some getY₁₄_ispec, some width₁₁_ispec, some withY₇_ispec, some nextX₂_ispec]
    (.forallVal (.vgives (.record (.cons (.int (.lit 3)) (.cons (.int (.lit 4)) .nil))) (.tmp 0)) (.forallVal (.vgives (.record (.cons (.int (.lit 10)) (.cons (.int (.lit 0)) .nil))) (.tmp 1)) (.forallVal (.vgives (.record (.cons (.tmp 0) (.cons (.tmp 1) .nil))) (.tmp 2)) (.and (.app 5 [(.tmp 0), (.int (.lit 7))]) (.forallVal (.app 6 [(.tmp 0), (.int (.lit 7)), (.tmp 3)]) (.and (.app 1 [(.tmp 3)]) (.forallInt (.app 2 [(.tmp 3), (.int (.tmp 4))]) (.forallInt (.eq (.tmp 5) (.tmp 4)) (.and (.app 7 [(.tmp 0)]) (.forallInt (.app 8 [(.tmp 0), (.int (.tmp 6))]) (.and (.app 3 [(.tmp 2)]) (.forallInt (.app 4 [(.tmp 2), (.int (.tmp 7))]) (.forallInt (.eq (.tmp 8) (.add (.tmp 6) (.tmp 7))) (.and (.and (.le (.lit (-2147483648)) (.tmp 8)) (.le (.tmp 8) (.lit 2147483647))) (.and (.vok (.field 1 (.tmp 3))) (.forallVal (.vgives (.field 1 (.tmp 3)) (.tmp 9)) (.and (.isInt (.tmp 9)) (.forallInt (.veq (.tmp 9) (.int (.tmp 10))) (.forallInt (.eq (.tmp 11) (.add (.tmp 8) (.tmp 10))) (.and (.le (.lit (-2147483648)) (.tmp 11)) (.le (.tmp 11) (.lit 2147483647))))))))))))))))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨getY₁₄_link, width₁₁_link, withY₇_link, nextX₂_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (3 : Int)) (Value.cons (Value.int (4 : Int)) Value.nil))))) = .ok t0) → (∀ t1 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int (10 : Int)) (Value.cons (Value.int (0 : Int)) Value.nil))))) = .ok t1) → (∀ t2 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons t1 Value.nil))))) = .ok t2) → ((∃ (p₄_0 : Int) (p₄_1 : Int), t0 = .record [.int p₄_0, .int p₄_1] ∧ isSInt32 p₄_0 ∧ isSInt32 p₄_1 ∧ (isSInt32 (7 : Int)) ∧ ((0 ≤ (7 : Int)) ∧ ((7 : Int) ≤ 10))) ∧ (∀ t3 : Value, (∃ (p₄_0 : Int) (p₄_1 : Int) (result₈_0 : Int) (result₈_1 : Int), t0 = .record [.int p₄_0, .int p₄_1] ∧ t3 = .record [.int result₈_0, .int result₈_1] ∧ isSInt32 p₄_0 ∧ isSInt32 p₄_1 ∧ isSInt32 result₈_0 ∧ isSInt32 result₈_1 ∧ ((result₈_0 = p₄_0) ∧ (result₈_1 = (7 : Int)))) → ((∃ (p₁₃_0 : Int) (p₁₃_1 : Int), t3 = .record [.int p₁₃_0, .int p₁₃_1] ∧ isSInt32 p₁₃_0 ∧ isSInt32 p₁₃_1 ∧ True) ∧ (∀ t4 : Int, (∃ (p₁₃_0 : Int) (p₁₃_1 : Int), t3 = .record [.int p₁₃_0, .int p₁₃_1] ∧ isSInt32 p₁₃_0 ∧ isSInt32 p₁₃_1 ∧ (isSInt32 t4) ∧ (t4 ≥ 0)) → (∀ t5 : Int, (t5 = t4) → ((∃ (p₀_0 : Int) (p₀_1 : Int), t0 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ ((0 ≤ p₀_0) ∧ (p₀_0 ≤ 100))) ∧ (∀ t6 : Int, (∃ (p₀_0 : Int) (p₀_1 : Int), t0 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ (isSInt32 t6) ∧ (t6 = (p₀_0 + 1))) → ((∃ (s₉_0_0 : Int) (s₉_0_1 : Int) (s₉_1_0 : Int) (s₉_1_1 : Int), t2 = .record [.record [.int s₉_0_0, .int s₉_0_1], .record [.int s₉_1_0, .int s₉_1_1]] ∧ isSInt32 s₉_0_0 ∧ isSInt32 s₉_0_1 ∧ isSInt32 s₉_1_0 ∧ isSInt32 s₉_1_1 ∧ ((s₉_0_0 ≤ s₉_1_0) ∧ ((0 ≤ s₉_0_0) ∧ (s₉_1_0 ≤ 1000)))) ∧ (∀ t7 : Int, (∃ (s₉_0_0 : Int) (s₉_0_1 : Int) (s₉_1_0 : Int) (s₉_1_1 : Int), t2 = .record [.record [.int s₉_0_0, .int s₉_0_1], .record [.int s₉_1_0, .int s₉_1_1]] ∧ isSInt32 s₉_0_0 ∧ isSInt32 s₉_0_1 ∧ isSInt32 s₉_1_0 ∧ isSInt32 s₉_1_1 ∧ (isSInt32 t7) ∧ ((0 ≤ t7) ∧ (t7 ≤ 1000))) → (∀ t8 : Int, (t8 = (t6 + t7)) → ((((-2147483648 : Int) ≤ t8) ∧ (t8 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (fieldV t3 1) = true) ∧ (∀ t9 : Value, ((fieldV t3 1) = .ok t9) → ((Value.isInt t9 = true) ∧ (∀ t10 : Int, (t9 = (Value.int t10)) → (∀ t11 : Int, (t11 = (t8 + t10)) → (((-2147483648 : Int) ≤ t11) ∧ (t11 ≤ (2147483647 : Int))))))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let p = {3; 4} in (let s = {p; {10; 0}} in (let q = ((withY p) 7) in (let _ = (getY q) in (let %r = ((let %r = ((nextX p) + (width s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨16, "p"⟩ (.record [(.int 3), (.int 4)]) (.letin ⟨17, "s"⟩ (.record [(.var ⟨16, "p"⟩), (.record [(.int 10), (.int 0)])]) (.letin ⟨18, "q"⟩ (.app (.app (.var ⟨7, "withY"⟩) (.var ⟨16, "p"⟩)) (.int 7)) (.letin ⟨19, "_"⟩ (.app (.var ⟨14, "getY"⟩) (.var ⟨18, "q"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨2, "nextX"⟩) (.var ⟨16, "p"⟩)) (.app (.var ⟨11, "width"⟩) (.var ⟨17, "s"⟩))) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨18, "q"⟩) 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))) (fun _ _ => True) [(⟨14, "getY"⟩, getY₁₄_fn.clos), (⟨11, "width"⟩, width₁₁_fn.clos), (⟨7, "withY"⟩, withY₇_fn.clos), (⟨2, "nextX"⟩, nextX₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [getY₁₄_fn, width₁₁_fn, withY₇_fn, nextX₂_fn]) (.cons (.cons (.cons (.cons .nil nextX₂_body) withY₇_body) width₁₁_body) getY₁₄_body) (top1_wp μ)
