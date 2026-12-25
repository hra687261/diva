import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `first`. -/
def first₅_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (s₀_0 : Diva.Value) (s₀_1 : Int) (s₀_2 : Int), arg0 = .record [s₀_0, .int s₀_1, .int s₀_2] ∧ isUInt64 s₀_1 ∧ isUInt64 s₀_2 ∧ Diva.Store.elemsIn μ s₀_0 (fun x => isSInt32 x) ∧ ((s₀_1 + s₀_2) ≤ (Diva.Store.alen μ s₀_0)) ∧ (s₀_2 > 0)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (s₀_0 : Diva.Value) (s₀_1 : Int) (s₀_2 : Int) («%result₆» : Int), μ <+: μ' ∧ arg0 = .record [s₀_0, .int s₀_1, .int s₀_2] ∧ res = .int «%result₆» ∧ isUInt64 s₀_1 ∧ isUInt64 s₀_2 ∧ (isSInt32 «%result₆») ∧ ((0 ≤ 0) ∧ (0 < s₀_2)) ∧ («%result₆» = (Diva.Store.elem μ' s₀_0 (s₀_1 + 0)))
      | _, _, _, _ => False }

/-- `let first s = ...`, with its contract. -/
def first₅_fn : RecFun where
  name := ⟨5, "first"⟩
  recursive := false
  x := ⟨0, "s"⟩
  body := (.letin ⟨1, "%s"⟩ (.var ⟨0, "s"⟩) (.letin ⟨2, "%i"⟩ (.int 0) (.letin ⟨3, "%l"⟩ (.field (.var ⟨1, "%s"⟩) 2) (.letin ⟨4, "_"⟩ (.assert (.binop .lt (.var ⟨2, "%i"⟩) (.var ⟨3, "%l"⟩))) (.get (.field (.var ⟨1, "%s"⟩) 0) (.binop .add (.field (.var ⟨1, "%s"⟩) 1) (.var ⟨2, "%i"⟩)))))))
  ρ := []
  spec := first₅_spec

/-- The result of `first` is an integer. -/
theorem first₅_gives : first₅_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [first₅_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `first`. If the proof fails, write one by hand. -/
theorem first₅_body : first₅_fn.BodyOk .none [first₅_fn] := by
  intro s₀ μ ⟨s₀_0, s₀_1, s₀_2, hva, hr0, hr1, he0, hpre⟩
  apply Vc.vc_body [(⟨0, "s"⟩, .val)] []
    (fun («%result₆_v» : Value) (μ' : Store) => ∃ («%result₆» : Int), «%result₆_v» = .int «%result₆» ∧ μ <+: μ' ∧ (isSInt32 «%result₆») ∧ ((0 ≤ 0) ∧ (0 < s₀_2)) ∧ («%result₆» = (Diva.Store.elem μ' s₀_0 (s₀_1 + 0))))
    [(⟨5, "first"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.and (.vok (.field 2 (.var ⟨0, "s"⟩))) (.forall_ .val (.vgives (.field 2 (.var ⟨0, "s"⟩)) (.tmp 1)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 2))) (.and (.lt (.tmp 0) (.tmp 2)) (.and (.vok (.field 0 (.var ⟨0, "s"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨0, "s"⟩)) (.tmp 3)) (.and (.vok (.field 1 (.var ⟨0, "s"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨0, "s"⟩)) (.tmp 4)) (.and (.isInt (.tmp 4)) (.forall_ .int (.veq (.tmp 4) (.int (.tmp 5))) (.and (.ok .init (.get (.tmp 3) (.int (.add (.tmp 5) (.tmp 0))))) (.forall_ .val (.gives .init (.get (.tmp 3) (.int (.add (.tmp 5) (.tmp 0)))) (.tmp 6)) (.and (.isInt (.tmp 6)) (.forall_ .int (.veq (.tmp 6) (.int (.tmp 7))) (.post .init [(.int (.tmp 7))])))))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₆», hres, hf0, h⟩ => .intro s₀_0 (.intro s₀_1 (.intro s₀_2 (.intro «%result₆» (⟨hf0, hva, hres, hr0, hr1, h⟩)))))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → ((Outcome.isOk (fieldV s₀ 2) = true) ∧ (∀ t1 : Value, ((fieldV s₀ 2) = .ok t1) → ((Value.isInt t1 = true) ∧ (∀ t2 : Int, (t1 = (Value.int t2)) → ((t0 < t2) ∧ ((Outcome.isOk (fieldV s₀ 0) = true) ∧ (∀ t3 : Value, ((fieldV s₀ 0) = .ok t3) → ((Outcome.isOk (fieldV s₀ 1) = true) ∧ (∀ t4 : Value, ((fieldV s₀ 1) = .ok t4) → ((Value.isInt t4 = true) ∧ (∀ t5 : Int, (t4 = (Value.int t5)) → ((Outcome.isOk (getV μ t3 (Value.int (t5 + t0))) = true) ∧ (∀ t6 : Value, ((getV μ t3 (Value.int (t5 + t0))) = .ok t6) → ((Value.isInt t6 = true) ∧ (∀ t7 : Int, (t6 = (Value.int t7)) → (∃ («%result₆» : Int), (Value.int t7) = .int «%result₆» ∧ μ <+: μ ∧ (isSInt32 «%result₆») ∧ ((0 ≤ 0) ∧ (0 < s₀_2)) ∧ («%result₆» = (Diva.Store.elem μ s₀_0 (s₀_1 + 0)))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `first` meets its contract: every call of `first` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem first₅_correct : first₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [first₅_fn]) (.cons .nil first₅_body) (by simp)

/-- The contract of `last`. -/
def last₁₃_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (s₇_0 : Diva.Value) (s₇_1 : Int) (s₇_2 : Int), arg0 = .record [s₇_0, .int s₇_1, .int s₇_2] ∧ isUInt64 s₇_1 ∧ isUInt64 s₇_2 ∧ Diva.Store.elemsIn μ s₇_0 (fun x => isSInt32 x) ∧ ((s₇_1 + s₇_2) ≤ (Diva.Store.alen μ s₇_0)) ∧ (¬ (s₇_2 = 0))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (s₇_0 : Diva.Value) (s₇_1 : Int) (s₇_2 : Int) («%result₁₄» : Int), μ <+: μ' ∧ arg0 = .record [s₇_0, .int s₇_1, .int s₇_2] ∧ res = .int «%result₁₄» ∧ isUInt64 s₇_1 ∧ isUInt64 s₇_2 ∧ (isSInt32 «%result₁₄») ∧ ((0 ≤ (s₇_2 - 1)) ∧ ((s₇_2 - 1) < s₇_2)) ∧ («%result₁₄» = (Diva.Store.elem μ' s₇_0 (s₇_1 + (s₇_2 - 1))))
      | _, _, _, _ => False }

/-- `let last s = ...`, with its contract. -/
def last₁₃_fn : RecFun where
  name := ⟨13, "last"⟩
  recursive := false
  x := ⟨7, "s"⟩
  body := (.letin ⟨8, "%s"⟩ (.var ⟨7, "s"⟩) (.letin ⟨10, "%i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .sub (.field (.var ⟨7, "s"⟩) 2) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨11, "%l"⟩ (.field (.var ⟨8, "%s"⟩) 2) (.letin ⟨12, "_"⟩ (.assert (.binop .lt (.var ⟨10, "%i"⟩) (.var ⟨11, "%l"⟩))) (.get (.field (.var ⟨8, "%s"⟩) 0) (.binop .add (.field (.var ⟨8, "%s"⟩) 1) (.var ⟨10, "%i"⟩)))))))
  ρ := [(⟨5, "first"⟩, first₅_fn.clos)]
  spec := last₁₃_spec

/-- The result of `last` is an integer. -/
theorem last₁₃_gives : last₁₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [last₁₃_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `last`. If the proof fails, write one by hand. -/
theorem last₁₃_body : last₁₃_fn.BodyOk .none [last₁₃_fn, first₅_fn] := by
  intro s₇ μ ⟨s₇_0, s₇_1, s₇_2, hva, hr0, hr1, he0, hpre⟩
  apply Vc.vc_body [(⟨7, "s"⟩, .val)] []
    (fun («%result₁₄_v» : Value) (μ' : Store) => ∃ («%result₁₄» : Int), «%result₁₄_v» = .int «%result₁₄» ∧ μ <+: μ' ∧ (isSInt32 «%result₁₄») ∧ ((0 ≤ (s₇_2 - 1)) ∧ ((s₇_2 - 1) < s₇_2)) ∧ («%result₁₄» = (Diva.Store.elem μ' s₇_0 (s₇_1 + (s₇_2 - 1)))))
    [(⟨13, "last"⟩, none), (⟨5, "first"⟩, none)] [] [] true
    (.and (.vok (.field 2 (.var ⟨7, "s"⟩))) (.forall_ .val (.vgives (.field 2 (.var ⟨7, "s"⟩)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forall_ .int (.veq (.tmp 0) (.int (.tmp 1))) (.forall_ .int (.eq (.tmp 2) (.sub (.tmp 1) (.lit 1))) (.and (.and (.le (.lit 0) (.tmp 2)) (.le (.tmp 2) (.lit 18446744073709551615))) (.forall_ .int (.eq (.tmp 3) (.tmp 2)) (.and (.vok (.field 2 (.var ⟨7, "s"⟩))) (.forall_ .val (.vgives (.field 2 (.var ⟨7, "s"⟩)) (.tmp 4)) (.and (.isInt (.tmp 4)) (.forall_ .int (.veq (.tmp 4) (.int (.tmp 5))) (.and (.lt (.tmp 3) (.tmp 5)) (.and (.vok (.field 0 (.var ⟨7, "s"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨7, "s"⟩)) (.tmp 6)) (.and (.vok (.field 1 (.var ⟨7, "s"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨7, "s"⟩)) (.tmp 7)) (.and (.isInt (.tmp 7)) (.forall_ .int (.veq (.tmp 7) (.int (.tmp 8))) (.and (.ok .init (.get (.tmp 6) (.int (.add (.tmp 8) (.tmp 3))))) (.forall_ .val (.gives .init (.get (.tmp 6) (.int (.add (.tmp 8) (.tmp 3)))) (.tmp 9)) (.and (.isInt (.tmp 9)) (.forall_ .int (.veq (.tmp 9) (.int (.tmp 10))) (.post .init [(.int (.tmp 10))])))))))))))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₁₄», hres, hf0, h⟩ => .intro s₇_0 (.intro s₇_1 (.intro s₇_2 (.intro «%result₁₄» (⟨hf0, hva, hres, hr0, hr1, h⟩)))))
  kernel_show (((Outcome.isOk (fieldV s₇ 2) = true) ∧ (∀ t0 : Value, ((fieldV s₇ 2) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 - (1 : Int))) → ((((0 : Int) ≤ t2) ∧ (t2 ≤ (18446744073709551615 : Int))) ∧ (∀ t3 : Int, (t3 = t2) → ((Outcome.isOk (fieldV s₇ 2) = true) ∧ (∀ t4 : Value, ((fieldV s₇ 2) = .ok t4) → ((Value.isInt t4 = true) ∧ (∀ t5 : Int, (t4 = (Value.int t5)) → ((t3 < t5) ∧ ((Outcome.isOk (fieldV s₇ 0) = true) ∧ (∀ t6 : Value, ((fieldV s₇ 0) = .ok t6) → ((Outcome.isOk (fieldV s₇ 1) = true) ∧ (∀ t7 : Value, ((fieldV s₇ 1) = .ok t7) → ((Value.isInt t7 = true) ∧ (∀ t8 : Int, (t7 = (Value.int t8)) → ((Outcome.isOk (getV μ t6 (Value.int (t8 + t3))) = true) ∧ (∀ t9 : Value, ((getV μ t6 (Value.int (t8 + t3))) = .ok t9) → ((Value.isInt t9 = true) ∧ (∀ t10 : Int, (t9 = (Value.int t10)) → (∃ («%result₁₄» : Int), (Value.int t10) = .int «%result₁₄» ∧ μ <+: μ ∧ (isSInt32 «%result₁₄») ∧ ((0 ≤ (s₇_2 - 1)) ∧ ((s₇_2 - 1) < s₇_2)) ∧ («%result₁₄» = (Diva.Store.elem μ s₇_0 (s₇_1 + (s₇_2 - 1))))))))))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `last` meets its contract: every call of `last` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem last₁₃_correct : last₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [last₁₃_fn, first₅_fn]) (.cons (.cons .nil first₅_body) last₁₃_body) (by simp)

/-- The contract of `get`. -/
def get₂₁_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], μ => ∃ (s₁₅_0 : Diva.Value) (s₁₅_1 : Int) (s₁₅_2 : Int) (i₁₆ : Int), arg0 = .record [s₁₅_0, .int s₁₅_1, .int s₁₅_2] ∧ arg1 = .int i₁₆ ∧ isUInt64 s₁₅_1 ∧ isUInt64 s₁₅_2 ∧ Diva.Store.elemsIn μ s₁₅_0 (fun x => isSInt8 x) ∧ (isUInt64 i₁₆) ∧ ((s₁₅_1 + s₁₅_2) ≤ (Diva.Store.alen μ s₁₅_0)) ∧ (i₁₆ < s₁₅_2)
      | _, _ => False
    post := fun
      | [arg0, arg1], μ, res, μ' => ∃ (s₁₅_0 : Diva.Value) (s₁₅_1 : Int) (s₁₅_2 : Int) (i₁₆ : Int) («%result₂₂» : Int), μ <+: μ' ∧ arg0 = .record [s₁₅_0, .int s₁₅_1, .int s₁₅_2] ∧ arg1 = .int i₁₆ ∧ res = .int «%result₂₂» ∧ isUInt64 s₁₅_1 ∧ isUInt64 s₁₅_2 ∧ (isSInt8 «%result₂₂») ∧ ((0 ≤ i₁₆) ∧ (i₁₆ < s₁₅_2)) ∧ («%result₂₂» = (Diva.Store.elem μ' s₁₅_0 (s₁₅_1 + i₁₆)))
      | _, _, _, _ => False }

/-- `let get s i = ...`, with its contract. -/
def get₂₁_fn : RecFun where
  name := ⟨21, "get"⟩
  recursive := false
  x := ⟨15, "s"⟩
  rest := [⟨16, "i"⟩]
  body := (.letin ⟨17, "%s"⟩ (.var ⟨15, "s"⟩) (.letin ⟨18, "%i"⟩ (.var ⟨16, "i"⟩) (.letin ⟨19, "%l"⟩ (.field (.var ⟨17, "%s"⟩) 2) (.letin ⟨20, "_"⟩ (.assert (.binop .lt (.var ⟨18, "%i"⟩) (.var ⟨19, "%l"⟩))) (.get (.field (.var ⟨17, "%s"⟩) 0) (.binop .add (.field (.var ⟨17, "%s"⟩) 1) (.var ⟨18, "%i"⟩)))))))
  ρ := [(⟨13, "last"⟩, last₁₃_fn.clos), (⟨5, "first"⟩, first₅_fn.clos)]
  spec := get₂₁_spec

/-- The result of `get` is an integer. -/
theorem get₂₁_gives : get₂₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [get₂₁_spec] at h
  split at h
  · obtain ⟨_, _, _, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `get`. If the proof fails, write one by hand. -/
theorem get₂₁_body : get₂₁_fn.BodyOk .none [get₂₁_fn, last₁₃_fn, first₅_fn] := by
  intro s₁₅ va1 μ ⟨s₁₅_0, s₁₅_1, s₁₅_2, i₁₆, hva0, hva1, hr0, hr1, he0, hpre⟩
  subst hva1
  apply Vc.vc_body [(⟨16, "i"⟩, .int), (⟨15, "s"⟩, .val)] []
    (fun («%result₂₂_v» : Value) (μ' : Store) => ∃ («%result₂₂» : Int), «%result₂₂_v» = .int «%result₂₂» ∧ μ <+: μ' ∧ (isSInt8 «%result₂₂») ∧ ((0 ≤ i₁₆) ∧ (i₁₆ < s₁₅_2)) ∧ («%result₂₂» = (Diva.Store.elem μ' s₁₅_0 (s₁₅_1 + i₁₆))))
    [(⟨21, "get"⟩, none), (⟨13, "last"⟩, none), (⟨5, "first"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.var ⟨16, "i"⟩)) (.and (.vok (.field 2 (.var ⟨15, "s"⟩))) (.forall_ .val (.vgives (.field 2 (.var ⟨15, "s"⟩)) (.tmp 1)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 2))) (.and (.lt (.tmp 0) (.tmp 2)) (.and (.vok (.field 0 (.var ⟨15, "s"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨15, "s"⟩)) (.tmp 3)) (.and (.vok (.field 1 (.var ⟨15, "s"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨15, "s"⟩)) (.tmp 4)) (.and (.isInt (.tmp 4)) (.forall_ .int (.veq (.tmp 4) (.int (.tmp 5))) (.and (.ok .init (.get (.tmp 3) (.int (.add (.tmp 5) (.tmp 0))))) (.forall_ .val (.gives .init (.get (.tmp 3) (.int (.add (.tmp 5) (.tmp 0)))) (.tmp 6)) (.and (.isInt (.tmp 6)) (.forall_ .int (.veq (.tmp 6) (.int (.tmp 7))) (.post .init [(.int (.tmp 7))])))))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₂₂», hres, hf0, h⟩ => .intro s₁₅_0 (.intro s₁₅_1 (.intro s₁₅_2 (.intro i₁₆ (.intro «%result₂₂» (⟨hf0, hva0, rfl, hres, hr0, hr1, h⟩))))))
  kernel_show ((∀ t0 : Int, (t0 = i₁₆) → ((Outcome.isOk (fieldV s₁₅ 2) = true) ∧ (∀ t1 : Value, ((fieldV s₁₅ 2) = .ok t1) → ((Value.isInt t1 = true) ∧ (∀ t2 : Int, (t1 = (Value.int t2)) → ((t0 < t2) ∧ ((Outcome.isOk (fieldV s₁₅ 0) = true) ∧ (∀ t3 : Value, ((fieldV s₁₅ 0) = .ok t3) → ((Outcome.isOk (fieldV s₁₅ 1) = true) ∧ (∀ t4 : Value, ((fieldV s₁₅ 1) = .ok t4) → ((Value.isInt t4 = true) ∧ (∀ t5 : Int, (t4 = (Value.int t5)) → ((Outcome.isOk (getV μ t3 (Value.int (t5 + t0))) = true) ∧ (∀ t6 : Value, ((getV μ t3 (Value.int (t5 + t0))) = .ok t6) → ((Value.isInt t6 = true) ∧ (∀ t7 : Int, (t6 = (Value.int t7)) → (∃ («%result₂₂» : Int), (Value.int t7) = .int «%result₂₂» ∧ μ <+: μ ∧ (isSInt8 «%result₂₂») ∧ ((0 ≤ i₁₆) ∧ (i₁₆ < s₁₅_2)) ∧ («%result₂₂» = (Diva.Store.elem μ s₁₅_0 (s₁₅_1 + i₁₆)))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `get` meets its contract: every call of `get` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem get₂₁_correct : get₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [get₂₁_fn, last₁₃_fn, first₅_fn]) (.cons (.cons (.cons .nil first₅_body) last₁₃_body) get₂₁_body) (by simp)

/-- The contract of `middle`. -/
def middle₃₉_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (s₂₃_0 : Diva.Value) (s₂₃_1 : Int) (s₂₃_2 : Int), arg0 = .record [s₂₃_0, .int s₂₃_1, .int s₂₃_2] ∧ isUInt64 s₂₃_1 ∧ isUInt64 s₂₃_2 ∧ Diva.Store.elemsIn μ s₂₃_0 (fun x => isSInt16 x) ∧ ((s₂₃_1 + s₂₃_2) ≤ (Diva.Store.alen μ s₂₃_0)) ∧ (s₂₃_2 ≥ 3)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (s₂₃_0 : Diva.Value) (s₂₃_1 : Int) (s₂₃_2 : Int) («%result₄₀» : Int), μ <+: μ' ∧ arg0 = .record [s₂₃_0, .int s₂₃_1, .int s₂₃_2] ∧ res = .int «%result₄₀» ∧ isUInt64 s₂₃_1 ∧ isUInt64 s₂₃_2 ∧ (isSInt32 «%result₄₀») ∧ (((0 ≤ 1) ∧ (1 < s₂₃_2)) ∧ ((0 ≤ 2) ∧ (2 < s₂₃_2))) ∧ («%result₄₀» = ((Diva.Store.elem μ' s₂₃_0 (s₂₃_1 + 1)) + (Diva.Store.elem μ' s₂₃_0 (s₂₃_1 + 2))))
      | _, _, _, _ => False }

/-- `let middle s = ...`, with its contract. -/
def middle₃₉_fn : RecFun where
  name := ⟨39, "middle"⟩
  recursive := false
  x := ⟨23, "s"⟩
  body := (.letin ⟨29, "t"⟩ (.letin ⟨24, "%s"⟩ (.var ⟨23, "s"⟩) (.letin ⟨25, "%lo"⟩ (.int 1) (.letin ⟨26, "%hi"⟩ (.int 3) (.letin ⟨27, "_"⟩ (.assert (.binop .le (.var ⟨25, "%lo"⟩) (.var ⟨26, "%hi"⟩))) (.letin ⟨28, "_"⟩ (.assert (.binop .le (.var ⟨26, "%hi"⟩) (.field (.var ⟨24, "%s"⟩) 2))) (.record [(.field (.var ⟨24, "%s"⟩) 0), (.binop .add (.field (.var ⟨24, "%s"⟩) 1) (.var ⟨25, "%lo"⟩)), (.binop .sub (.var ⟨26, "%hi"⟩) (.var ⟨25, "%lo"⟩))])))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨30, "%s"⟩ (.var ⟨29, "t"⟩) (.letin ⟨31, "%i"⟩ (.int 0) (.letin ⟨32, "%l"⟩ (.field (.var ⟨30, "%s"⟩) 2) (.letin ⟨33, "_"⟩ (.assert (.binop .lt (.var ⟨31, "%i"⟩) (.var ⟨32, "%l"⟩))) (.get (.field (.var ⟨30, "%s"⟩) 0) (.binop .add (.field (.var ⟨30, "%s"⟩) 1) (.var ⟨31, "%i"⟩))))))) (.letin ⟨34, "%s"⟩ (.var ⟨29, "t"⟩) (.letin ⟨35, "%i"⟩ (.int 1) (.letin ⟨36, "%l"⟩ (.field (.var ⟨34, "%s"⟩) 2) (.letin ⟨37, "_"⟩ (.assert (.binop .lt (.var ⟨35, "%i"⟩) (.var ⟨36, "%l"⟩))) (.get (.field (.var ⟨34, "%s"⟩) 0) (.binop .add (.field (.var ⟨34, "%s"⟩) 1) (.var ⟨35, "%i"⟩)))))))) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨21, "get"⟩, get₂₁_fn.clos), (⟨13, "last"⟩, last₁₃_fn.clos), (⟨5, "first"⟩, first₅_fn.clos)]
  spec := middle₃₉_spec

/-- The result of `middle` is an integer. -/
theorem middle₃₉_gives : middle₃₉_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [middle₃₉_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `middle`. If the proof fails, write one by hand. -/
theorem middle₃₉_body : middle₃₉_fn.BodyOk .none [middle₃₉_fn, get₂₁_fn, last₁₃_fn, first₅_fn] := by
  intro s₂₃ μ ⟨s₂₃_0, s₂₃_1, s₂₃_2, hva, hr0, hr1, he0, hpre⟩
  apply Vc.vc_body [(⟨23, "s"⟩, .val)] []
    (fun («%result₄₀_v» : Value) (μ' : Store) => ∃ («%result₄₀» : Int), «%result₄₀_v» = .int «%result₄₀» ∧ μ <+: μ' ∧ (isSInt32 «%result₄₀») ∧ (((0 ≤ 1) ∧ (1 < s₂₃_2)) ∧ ((0 ≤ 2) ∧ (2 < s₂₃_2))) ∧ («%result₄₀» = ((Diva.Store.elem μ' s₂₃_0 (s₂₃_1 + 1)) + (Diva.Store.elem μ' s₂₃_0 (s₂₃_1 + 2)))))
    [(⟨39, "middle"⟩, none), (⟨21, "get"⟩, none), (⟨13, "last"⟩, none), (⟨5, "first"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.lit 1)) (.forall_ .int (.eq (.tmp 1) (.lit 3)) (.and (.le (.tmp 0) (.tmp 1)) (.and (.vok (.field 2 (.var ⟨23, "s"⟩))) (.forall_ .val (.vgives (.field 2 (.var ⟨23, "s"⟩)) (.tmp 2)) (.and (.isInt (.tmp 2)) (.forall_ .int (.veq (.tmp 2) (.int (.tmp 3))) (.and (.le (.tmp 1) (.tmp 3)) (.and (.vok (.field 0 (.var ⟨23, "s"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨23, "s"⟩)) (.tmp 4)) (.and (.vok (.field 1 (.var ⟨23, "s"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨23, "s"⟩)) (.tmp 5)) (.and (.isInt (.tmp 5)) (.forall_ .int (.veq (.tmp 5) (.int (.tmp 6))) (.forall_ .val (.vgives (.record (.cons (.tmp 4) (.cons (.int (.add (.tmp 6) (.tmp 0))) (.cons (.int (.sub (.tmp 1) (.tmp 0))) .nil)))) (.tmp 7)) (.forall_ .int (.eq (.tmp 8) (.lit 0)) (.and (.vok (.field 2 (.tmp 7))) (.forall_ .val (.vgives (.field 2 (.tmp 7)) (.tmp 9)) (.and (.isInt (.tmp 9)) (.forall_ .int (.veq (.tmp 9) (.int (.tmp 10))) (.and (.lt (.tmp 8) (.tmp 10)) (.and (.vok (.field 0 (.tmp 7))) (.forall_ .val (.vgives (.field 0 (.tmp 7)) (.tmp 11)) (.and (.vok (.field 1 (.tmp 7))) (.forall_ .val (.vgives (.field 1 (.tmp 7)) (.tmp 12)) (.and (.isInt (.tmp 12)) (.forall_ .int (.veq (.tmp 12) (.int (.tmp 13))) (.and (.ok .init (.get (.tmp 11) (.int (.add (.tmp 13) (.tmp 8))))) (.forall_ .val (.gives .init (.get (.tmp 11) (.int (.add (.tmp 13) (.tmp 8)))) (.tmp 14)) (.forall_ .int (.eq (.tmp 15) (.lit 1)) (.and (.vok (.field 2 (.tmp 7))) (.forall_ .val (.vgives (.field 2 (.tmp 7)) (.tmp 16)) (.and (.isInt (.tmp 16)) (.forall_ .int (.veq (.tmp 16) (.int (.tmp 17))) (.and (.lt (.tmp 15) (.tmp 17)) (.and (.vok (.field 0 (.tmp 7))) (.forall_ .val (.vgives (.field 0 (.tmp 7)) (.tmp 18)) (.and (.vok (.field 1 (.tmp 7))) (.forall_ .val (.vgives (.field 1 (.tmp 7)) (.tmp 19)) (.and (.isInt (.tmp 19)) (.forall_ .int (.veq (.tmp 19) (.int (.tmp 20))) (.and (.ok .init (.get (.tmp 18) (.int (.add (.tmp 20) (.tmp 15))))) (.forall_ .val (.gives .init (.get (.tmp 18) (.int (.add (.tmp 20) (.tmp 15)))) (.tmp 21)) (.and (.isInt (.tmp 14)) (.forall_ .int (.veq (.tmp 14) (.int (.tmp 22))) (.and (.isInt (.tmp 21)) (.forall_ .int (.veq (.tmp 21) (.int (.tmp 23))) (.forall_ .int (.eq (.tmp 24) (.add (.tmp 22) (.tmp 23))) (.and (.and (.le (.lit (-2147483648)) (.tmp 24)) (.le (.tmp 24) (.lit 2147483647))) (.post .init [(.int (.tmp 24))]))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₄₀», hres, hf0, h⟩ => .intro s₂₃_0 (.intro s₂₃_1 (.intro s₂₃_2 (.intro «%result₄₀» (⟨hf0, hva, hres, hr0, hr1, h⟩)))))
  kernel_show ((∀ t0 : Int, (t0 = (1 : Int)) → (∀ t1 : Int, (t1 = (3 : Int)) → ((t0 ≤ t1) ∧ ((Outcome.isOk (fieldV s₂₃ 2) = true) ∧ (∀ t2 : Value, ((fieldV s₂₃ 2) = .ok t2) → ((Value.isInt t2 = true) ∧ (∀ t3 : Int, (t2 = (Value.int t3)) → ((t1 ≤ t3) ∧ ((Outcome.isOk (fieldV s₂₃ 0) = true) ∧ (∀ t4 : Value, ((fieldV s₂₃ 0) = .ok t4) → ((Outcome.isOk (fieldV s₂₃ 1) = true) ∧ (∀ t5 : Value, ((fieldV s₂₃ 1) = .ok t5) → ((Value.isInt t5 = true) ∧ (∀ t6 : Int, (t5 = (Value.int t6)) → (∀ t7 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t4 (Value.cons (Value.int (t6 + t0)) (Value.cons (Value.int (t1 - t0)) Value.nil)))))) = .ok t7) → (∀ t8 : Int, (t8 = (0 : Int)) → ((Outcome.isOk (fieldV t7 2) = true) ∧ (∀ t9 : Value, ((fieldV t7 2) = .ok t9) → ((Value.isInt t9 = true) ∧ (∀ t10 : Int, (t9 = (Value.int t10)) → ((t8 < t10) ∧ ((Outcome.isOk (fieldV t7 0) = true) ∧ (∀ t11 : Value, ((fieldV t7 0) = .ok t11) → ((Outcome.isOk (fieldV t7 1) = true) ∧ (∀ t12 : Value, ((fieldV t7 1) = .ok t12) → ((Value.isInt t12 = true) ∧ (∀ t13 : Int, (t12 = (Value.int t13)) → ((Outcome.isOk (getV μ t11 (Value.int (t13 + t8))) = true) ∧ (∀ t14 : Value, ((getV μ t11 (Value.int (t13 + t8))) = .ok t14) → (∀ t15 : Int, (t15 = (1 : Int)) → ((Outcome.isOk (fieldV t7 2) = true) ∧ (∀ t16 : Value, ((fieldV t7 2) = .ok t16) → ((Value.isInt t16 = true) ∧ (∀ t17 : Int, (t16 = (Value.int t17)) → ((t15 < t17) ∧ ((Outcome.isOk (fieldV t7 0) = true) ∧ (∀ t18 : Value, ((fieldV t7 0) = .ok t18) → ((Outcome.isOk (fieldV t7 1) = true) ∧ (∀ t19 : Value, ((fieldV t7 1) = .ok t19) → ((Value.isInt t19 = true) ∧ (∀ t20 : Int, (t19 = (Value.int t20)) → ((Outcome.isOk (getV μ t18 (Value.int (t20 + t15))) = true) ∧ (∀ t21 : Value, ((getV μ t18 (Value.int (t20 + t15))) = .ok t21) → ((Value.isInt t14 = true) ∧ (∀ t22 : Int, (t14 = (Value.int t22)) → ((Value.isInt t21 = true) ∧ (∀ t23 : Int, (t21 = (Value.int t23)) → (∀ t24 : Int, (t24 = (t22 + t23)) → ((((-2147483648 : Int) ≤ t24) ∧ (t24 ≤ (2147483647 : Int))) ∧ (∃ («%result₄₀» : Int), (Value.int t24) = .int «%result₄₀» ∧ μ <+: μ ∧ (isSInt32 «%result₄₀») ∧ (((0 ≤ 1) ∧ (1 < s₂₃_2)) ∧ ((0 ≤ 2) ∧ (2 < s₂₃_2))) ∧ («%result₄₀» = ((Diva.Store.elem μ s₂₃_0 (s₂₃_1 + 1)) + (Diva.Store.elem μ s₂₃_0 (s₂₃_1 + 2)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `middle` meets its contract: every call of `middle` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem middle₃₉_correct : middle₃₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [middle₃₉_fn, get₂₁_fn, last₁₃_fn, first₅_fn]) (.cons (.cons (.cons (.cons .nil first₅_body) last₁₃_body) get₂₁_body) middle₃₉_body) (by simp)

/-- The contract of `next`. -/
def next₄₄_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], μ => ∃ (a₄₁ : Diva.Value) (i₄₂ : Int), arg0 = a₄₁ ∧ arg1 = .int i₄₂ ∧ Diva.Store.elemsIn μ a₄₁ (fun x => isSInt32 x) ∧ (isUInt64 i₄₂) ∧ ((0 + 4) ≤ (Diva.Store.alen μ a₄₁)) ∧ ((¬ (i₄₂ < 4)) ∨ ((0 ≤ i₄₂) ∧ (i₄₂ < 4))) ∧ ((i₄₂ < 4) ∧ ((Diva.Store.elem μ a₄₁ (0 + i₄₂)) < 100))
      | _, _ => False
    post := fun
      | [arg0, arg1], μ, res, μ' => ∃ (a₄₁ : Diva.Value) (i₄₂ : Int) («%result₄₅» : Int), μ <+: μ' ∧ arg0 = a₄₁ ∧ arg1 = .int i₄₂ ∧ res = .int «%result₄₅» ∧ (isSInt32 «%result₄₅») ∧ ((0 ≤ i₄₂) ∧ (i₄₂ < 4)) ∧ («%result₄₅» = ((Diva.Store.elem μ' a₄₁ (0 + i₄₂)) + 1))
      | _, _, _, _ => False }

/-- `let next a i = ...`, with its contract. -/
def next₄₄_fn : RecFun where
  name := ⟨44, "next"⟩
  recursive := false
  x := ⟨41, "a"⟩
  rest := [⟨42, "i"⟩]
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.get (.var ⟨41, "a"⟩) (.var ⟨42, "i"⟩)) (.int 1)) (.letin ⟨43, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨39, "middle"⟩, middle₃₉_fn.clos), (⟨21, "get"⟩, get₂₁_fn.clos), (⟨13, "last"⟩, last₁₃_fn.clos), (⟨5, "first"⟩, first₅_fn.clos)]
  spec := next₄₄_spec

/-- The result of `next` is an integer. -/
theorem next₄₄_gives : next₄₄_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [next₄₄_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₄₄_body : next₄₄_fn.BodyOk .none [next₄₄_fn, middle₃₉_fn, get₂₁_fn, last₁₃_fn, first₅_fn] := by
  intro va0 va1 μ ⟨a₄₁, i₄₂, hva0, hva1, he0, hpre⟩
  subst va0 hva1
  apply Vc.vc_body [(⟨42, "i"⟩, .int), (⟨41, "a"⟩, .val)] []
    (fun («%result₄₅_v» : Value) (μ' : Store) => ∃ («%result₄₅» : Int), «%result₄₅_v» = .int «%result₄₅» ∧ μ <+: μ' ∧ (isSInt32 «%result₄₅») ∧ ((0 ≤ i₄₂) ∧ (i₄₂ < 4)) ∧ («%result₄₅» = ((Diva.Store.elem μ' a₄₁ (0 + i₄₂)) + 1)))
    [(⟨44, "next"⟩, none), (⟨39, "middle"⟩, none), (⟨21, "get"⟩, none), (⟨13, "last"⟩, none), (⟨5, "first"⟩, none)] [] [] true
    (.and (.ok .init (.get (.var ⟨41, "a"⟩) (.int (.var ⟨42, "i"⟩)))) (.forall_ .val (.gives .init (.get (.var ⟨41, "a"⟩) (.int (.var ⟨42, "i"⟩))) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forall_ .int (.veq (.tmp 0) (.int (.tmp 1))) (.forall_ .int (.eq (.tmp 2) (.add (.tmp 1) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.post .init [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₄₅», hres, hf0, h⟩ => .intro a₄₁ (.intro i₄₂ (.intro «%result₄₅» (⟨hf0, rfl, rfl, hres, h⟩))))
  kernel_show (((Outcome.isOk (getV μ a₄₁ (Value.int i₄₂)) = true) ∧ (∀ t0 : Value, ((getV μ a₄₁ (Value.int i₄₂)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 + (1 : Int))) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ (∃ («%result₄₅» : Int), (Value.int t2) = .int «%result₄₅» ∧ μ <+: μ ∧ (isSInt32 «%result₄₅») ∧ ((0 ≤ i₄₂) ∧ (i₄₂ < 4)) ∧ («%result₄₅» = ((Diva.Store.elem μ a₄₁ (0 + i₄₂)) + 1))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₄₄_correct : next₄₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₄₄_fn, middle₃₉_fn, get₂₁_fn, last₁₃_fn, first₅_fn]) (.cons (.cons (.cons (.cons (.cons .nil first₅_body) last₁₃_body) get₂₁_body) middle₃₉_body) next₄₄_body) (by simp)

/-- The contract of `second`. -/
def second₅₁_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (v₄₆_0 : Diva.Value) (v₄₆_1 : Int), arg0 = .record [v₄₆_0, .int v₄₆_1] ∧ isUInt64 v₄₆_1 ∧ Diva.Store.elemsIn μ v₄₆_0 (fun x => isUInt8 x) ∧ ((0 + v₄₆_1) ≤ (Diva.Store.alen μ v₄₆_0)) ∧ (v₄₆_1 > 1)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (v₄₆_0 : Diva.Value) (v₄₆_1 : Int) («%result₅₂» : Int), Diva.Store.frame μ μ' [v₄₆_0] ∧ Diva.Store.elemsIn μ' v₄₆_0 (fun x => isUInt8 x) ∧ arg0 = .record [v₄₆_0, .int v₄₆_1] ∧ res = .int «%result₅₂» ∧ isUInt64 v₄₆_1 ∧ (isUInt8 «%result₅₂») ∧ ((0 ≤ 1) ∧ (1 < v₄₆_1)) ∧ («%result₅₂» = (Diva.Store.elem μ' v₄₆_0 (0 + 1)))
      | _, _, _, _ => False }

/-- `let second v = ...`, with its contract. -/
def second₅₁_fn : RecFun where
  name := ⟨51, "second"⟩
  recursive := false
  x := ⟨46, "v"⟩
  body := (.letin ⟨47, "%s"⟩ (.var ⟨46, "v"⟩) (.letin ⟨48, "%i"⟩ (.int 1) (.letin ⟨49, "%l"⟩ (.field (.var ⟨47, "%s"⟩) 1) (.letin ⟨50, "_"⟩ (.assert (.binop .lt (.var ⟨48, "%i"⟩) (.var ⟨49, "%l"⟩))) (.get (.field (.var ⟨47, "%s"⟩) 0) (.var ⟨48, "%i"⟩))))))
  ρ := [(⟨44, "next"⟩, next₄₄_fn.clos), (⟨39, "middle"⟩, middle₃₉_fn.clos), (⟨21, "get"⟩, get₂₁_fn.clos), (⟨13, "last"⟩, last₁₃_fn.clos), (⟨5, "first"⟩, first₅_fn.clos)]
  spec := second₅₁_spec

/-- The result of `second` is an integer. -/
theorem second₅₁_gives : second₅₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [second₅₁_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `second`. If the proof fails, write one by hand. -/
theorem second₅₁_body : second₅₁_fn.BodyOk .none [second₅₁_fn, next₄₄_fn, middle₃₉_fn, get₂₁_fn, last₁₃_fn, first₅_fn] := by
  intro v₄₆ μ ⟨v₄₆_0, v₄₆_1, hva, hr0, he0, hpre⟩
  apply Vc.vc_body [(⟨46, "v"⟩, .val)] []
    (fun («%result₅₂_v» : Value) (μ' : Store) => ∃ («%result₅₂» : Int), «%result₅₂_v» = .int «%result₅₂» ∧ Diva.Store.frame μ μ' [v₄₆_0] ∧ Diva.Store.elemsIn μ' v₄₆_0 (fun x => isUInt8 x) ∧ (isUInt8 «%result₅₂») ∧ ((0 ≤ 1) ∧ (1 < v₄₆_1)) ∧ («%result₅₂» = (Diva.Store.elem μ' v₄₆_0 (0 + 1))))
    [(⟨51, "second"⟩, none), (⟨44, "next"⟩, none), (⟨39, "middle"⟩, none), (⟨21, "get"⟩, none), (⟨13, "last"⟩, none), (⟨5, "first"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.lit 1)) (.and (.vok (.field 1 (.var ⟨46, "v"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨46, "v"⟩)) (.tmp 1)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 2))) (.and (.lt (.tmp 0) (.tmp 2)) (.and (.vok (.field 0 (.var ⟨46, "v"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨46, "v"⟩)) (.tmp 3)) (.and (.ok .init (.get (.tmp 3) (.int (.tmp 0)))) (.forall_ .val (.gives .init (.get (.tmp 3) (.int (.tmp 0))) (.tmp 4)) (.and (.isInt (.tmp 4)) (.forall_ .int (.veq (.tmp 4) (.int (.tmp 5))) (.post .init [(.int (.tmp 5))])))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₅₂», hres, hf0, hee0, h⟩ => .intro v₄₆_0 (.intro v₄₆_1 (.intro «%result₅₂» (⟨hf0, hee0, hva, hres, hr0, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = (1 : Int)) → ((Outcome.isOk (fieldV v₄₆ 1) = true) ∧ (∀ t1 : Value, ((fieldV v₄₆ 1) = .ok t1) → ((Value.isInt t1 = true) ∧ (∀ t2 : Int, (t1 = (Value.int t2)) → ((t0 < t2) ∧ ((Outcome.isOk (fieldV v₄₆ 0) = true) ∧ (∀ t3 : Value, ((fieldV v₄₆ 0) = .ok t3) → ((Outcome.isOk (getV μ t3 (Value.int t0)) = true) ∧ (∀ t4 : Value, ((getV μ t3 (Value.int t0)) = .ok t4) → ((Value.isInt t4 = true) ∧ (∀ t5 : Int, (t4 = (Value.int t5)) → (∃ («%result₅₂» : Int), (Value.int t5) = .int «%result₅₂» ∧ Diva.Store.frame μ μ [v₄₆_0] ∧ Diva.Store.elemsIn μ v₄₆_0 (fun x => isUInt8 x) ∧ (isUInt8 «%result₅₂») ∧ ((0 ≤ 1) ∧ (1 < v₄₆_1)) ∧ («%result₅₂» = (Diva.Store.elem μ v₄₆_0 (0 + 1)))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 ⊢
  all_goals split_omega

/-- `second` meets its contract: every call of `second` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem second₅₁_correct : second₅₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [second₅₁_fn, next₄₄_fn, middle₃₉_fn, get₂₁_fn, last₁₃_fn, first₅_fn]) (.cons (.cons (.cons (.cons (.cons (.cons .nil first₅_body) last₁₃_body) get₂₁_body) middle₃₉_body) next₄₄_body) second₅₁_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (let %a = (Array.make 4 1) in (let _ = (%a.(1) <- 2) in (let _ = (%a.(2) <- 3) in (let _ = (%a.(3) <- 4) in %a)))) in ((next a) 2))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [second₅₁_fn, next₄₄_fn, middle₃₉_fn, get₂₁_fn, last₁₃_fn, first₅_fn] (.letin ⟨57, "a"⟩ (.letin ⟨53, "%a"⟩ (.alloc 0 (.int 4) (.int 1)) (.letin ⟨54, "_"⟩ (.set (.var ⟨53, "%a"⟩) (.int 1) (.int 2)) (.letin ⟨55, "_"⟩ (.set (.var ⟨53, "%a"⟩) (.int 2) (.int 3)) (.letin ⟨56, "_"⟩ (.set (.var ⟨53, "%a"⟩) (.int 3) (.int 4)) (.var ⟨53, "%a"⟩))))) (.app (.app (.var ⟨44, "next"⟩) (.var ⟨57, "a"⟩)) (.int 2))) (fun _ _ => True) [(⟨51, "second"⟩, second₅₁_fn.clos), (⟨44, "next"⟩, next₄₄_fn.clos), (⟨39, "middle"⟩, middle₃₉_fn.clos), (⟨21, "get"⟩, get₂₁_fn.clos), (⟨13, "last"⟩, last₁₃_fn.clos), (⟨5, "first"⟩, first₅_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨51, "second"⟩, none), (⟨44, "next"⟩, some ⟨2, [], .int⟩), (⟨39, "middle"⟩, none), (⟨21, "get"⟩, none), (⟨13, "last"⟩, none), (⟨5, "first"⟩, none)] [] []
    (.and (.ok .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.forall_ .val (.gives .init (.alloc (.int (.lit 4)) (.int (.lit 1))) (.tmp 0)) (.and (.ok (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.and (.ok (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.and (.ok (.after (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.lit 3)) (.int (.lit 4)))) (.and (.pre ⟨44, "next"⟩ [(.tmp 0), (.int (.lit 2))] (.after (.after (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.lit 3)) (.int (.lit 4))))) (.forall_ .int .tt (.forall_ .store (.postOf ⟨44, "next"⟩ [(.tmp 0), (.int (.lit 2))] (.after (.after (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.lit 3)) (.int (.lit 4)))) (.int (.tmp 1)) (.tmp 2)) (.post (.tmp 2) [])))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl, rfl, next₄₄_gives⟩, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((Outcome.isOk (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).1 = true) ∧ (∀ t0 : Value, ((allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).1 = .ok t0) → ((Outcome.isOk (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int (3 : Int)) (Value.int (4 : Int))).1 = true) ∧ ((next₄₄_spec.pre [t0, (Value.int (2 : Int))] ((setV (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int (3 : Int)) (Value.int (4 : Int))).2)) ∧ (∀ t1 : Int, True → (∀ t2 : Store, (next₄₄_spec.post [t0, (Value.int (2 : Int))] ((setV (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int (3 : Int)) (Value.int (4 : Int))).2) (Value.int t1) (t2)) → True))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, next₄₄_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let a = (let %a = (Array.make 4 1) in (let _ = (%a.(1) <- 2) in (let _ = (%a.(2) <- 3) in (let _ = (%a.(3) <- 4) in %a)))) in ((next a) 2))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨57, "a"⟩ (.letin ⟨53, "%a"⟩ (.alloc 0 (.int 4) (.int 1)) (.letin ⟨54, "_"⟩ (.set (.var ⟨53, "%a"⟩) (.int 1) (.int 2)) (.letin ⟨55, "_"⟩ (.set (.var ⟨53, "%a"⟩) (.int 2) (.int 3)) (.letin ⟨56, "_"⟩ (.set (.var ⟨53, "%a"⟩) (.int 3) (.int 4)) (.var ⟨53, "%a"⟩))))) (.app (.app (.var ⟨44, "next"⟩) (.var ⟨57, "a"⟩)) (.int 2))) (fun _ _ => True) [(⟨51, "second"⟩, second₅₁_fn.clos), (⟨44, "next"⟩, next₄₄_fn.clos), (⟨39, "middle"⟩, middle₃₉_fn.clos), (⟨21, "get"⟩, get₂₁_fn.clos), (⟨13, "last"⟩, last₁₃_fn.clos), (⟨5, "first"⟩, first₅_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [second₅₁_fn, next₄₄_fn, middle₃₉_fn, get₂₁_fn, last₁₃_fn, first₅_fn]) (.cons (.cons (.cons (.cons (.cons (.cons .nil first₅_body) last₁₃_body) get₂₁_body) middle₃₉_body) next₄₄_body) second₅₁_body) (top1_wp μ)
