import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `past`. -/
def past₁_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (a₀ : Diva.Value), arg0 = a₀ ∧ Diva.Store.elemsIn μ a₀ (fun x => isSInt32 x) ∧ ((0 + 4) ≤ (Diva.Store.alen μ a₀))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (a₀ : Diva.Value) («%result₂» : Int), μ <+: μ' ∧ arg0 = a₀ ∧ res = .int «%result₂» ∧ (isSInt32 «%result₂») ∧ (((0 ≤ 4) ∧ (4 < 4)) ∧ ((0 ≤ 4) ∧ (4 < 4))) ∧ («%result₂» = ((Diva.Store.elem μ' a₀ (0 + 4)) - (Diva.Store.elem μ' a₀ (0 + 4))))
      | _, _, _, _ => False }

/-- `let past a = ...`, with its contract. -/
def past₁_fn : RecFun where
  name := ⟨1, "past"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.int 0)
  ρ := []
  spec := past₁_spec

/-- The result of `past` is an integer. -/
theorem past₁_gives : past₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [past₁_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `past`. If the proof fails, write one by hand. -/
theorem past₁_body : past₁_fn.BodyOk .none [past₁_fn] := by
  intro va μ ⟨a₀, hva, he0, hpre⟩
  subst va
  apply Vc.vc_body [(⟨0, "a"⟩, .val)] []
    (fun («%result₂_v» : Value) (μ' : Store) => ∃ («%result₂» : Int), «%result₂_v» = .int «%result₂» ∧ μ <+: μ' ∧ (isSInt32 «%result₂») ∧ (((0 ≤ 4) ∧ (4 < 4)) ∧ ((0 ≤ 4) ∧ (4 < 4))) ∧ («%result₂» = ((Diva.Store.elem μ' a₀ (0 + 4)) - (Diva.Store.elem μ' a₀ (0 + 4)))))
    [(⟨1, "past"⟩, none)] [] [] true
    (.post .init [(.int (.lit 0))])
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₂», hres, hf0, h⟩ => .intro a₀ (.intro «%result₂» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∃ («%result₂» : Int), (Value.int (0 : Int)) = .int «%result₂» ∧ μ <+: μ ∧ (isSInt32 «%result₂») ∧ (((0 ≤ 4) ∧ (4 < 4)) ∧ ((0 ≤ 4) ∧ (4 < 4))) ∧ («%result₂» = ((Diva.Store.elem μ a₀ (0 + 4)) - (Diva.Store.elem μ a₀ (0 + 4))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `past` meets its contract: every call of `past` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem past₁_correct : past₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [past₁_fn]) (.cons .nil past₁_body) (by simp)

/-- The contract of `get`. -/
def get₉_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], μ => ∃ (s₃_0 : Diva.Value) (s₃_1 : Int) (s₃_2 : Int) (i₄ : Int), arg0 = .record [s₃_0, .int s₃_1, .int s₃_2] ∧ arg1 = .int i₄ ∧ isUInt64 s₃_1 ∧ isUInt64 s₃_2 ∧ Diva.Store.elemsIn μ s₃_0 (fun x => isSInt32 x) ∧ (isUInt64 i₄) ∧ ((s₃_1 + s₃_2) ≤ (Diva.Store.alen μ s₃_0)) ∧ (i₄ ≤ s₃_2)
      | _, _ => False
    post := fun
      | [arg0, arg1], μ, res, μ' => ∃ (s₃_0 : Diva.Value) (s₃_1 : Int) (s₃_2 : Int) (i₄ : Int) («%result₁₀» : Int), μ <+: μ' ∧ arg0 = .record [s₃_0, .int s₃_1, .int s₃_2] ∧ arg1 = .int i₄ ∧ res = .int «%result₁₀» ∧ isUInt64 s₃_1 ∧ isUInt64 s₃_2 ∧ (isSInt32 «%result₁₀»)
      | _, _, _, _ => False }

/-- `let get s i = ...`, with its contract. -/
def get₉_fn : RecFun where
  name := ⟨9, "get"⟩
  recursive := false
  x := ⟨3, "s"⟩
  rest := [⟨4, "i"⟩]
  body := (.letin ⟨5, "%s"⟩ (.var ⟨3, "s"⟩) (.letin ⟨6, "%i"⟩ (.var ⟨4, "i"⟩) (.letin ⟨7, "%l"⟩ (.field (.var ⟨5, "%s"⟩) 2) (.letin ⟨8, "_"⟩ (.assert (.binop .lt (.var ⟨6, "%i"⟩) (.var ⟨7, "%l"⟩))) (.get (.field (.var ⟨5, "%s"⟩) 0) (.binop .add (.field (.var ⟨5, "%s"⟩) 1) (.var ⟨6, "%i"⟩)))))))
  ρ := [(⟨1, "past"⟩, past₁_fn.clos)]
  spec := get₉_spec

/-- The result of `get` is an integer. -/
theorem get₉_gives : get₉_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [get₉_spec] at h
  split at h
  · obtain ⟨_, _, _, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `get`. If the proof fails, write one by hand. -/
theorem get₉_body : get₉_fn.BodyOk .none [get₉_fn, past₁_fn] := by
  intro s₃ va1 μ ⟨s₃_0, s₃_1, s₃_2, i₄, hva0, hva1, hr0, hr1, he0, hpre⟩
  subst hva1
  apply Vc.vc_body [(⟨4, "i"⟩, .int), (⟨3, "s"⟩, .val)] []
    (fun («%result₁₀_v» : Value) (μ' : Store) => ∃ («%result₁₀» : Int), «%result₁₀_v» = .int «%result₁₀» ∧ μ <+: μ' ∧ (isSInt32 «%result₁₀»))
    [(⟨9, "get"⟩, none), (⟨1, "past"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.var ⟨4, "i"⟩)) (.and (.vok (.field 2 (.var ⟨3, "s"⟩))) (.forall_ .val (.vgives (.field 2 (.var ⟨3, "s"⟩)) (.tmp 1)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 2))) (.and (.lt (.tmp 0) (.tmp 2)) (.and (.vok (.field 0 (.var ⟨3, "s"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨3, "s"⟩)) (.tmp 3)) (.and (.vok (.field 1 (.var ⟨3, "s"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨3, "s"⟩)) (.tmp 4)) (.and (.isInt (.tmp 4)) (.forall_ .int (.veq (.tmp 4) (.int (.tmp 5))) (.and (.ok .init (.get (.tmp 3) (.int (.add (.tmp 5) (.tmp 0))))) (.forall_ .val (.gives .init (.get (.tmp 3) (.int (.add (.tmp 5) (.tmp 0)))) (.tmp 6)) (.and (.isInt (.tmp 6)) (.forall_ .int (.veq (.tmp 6) (.int (.tmp 7))) (.post .init [(.int (.tmp 7))])))))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₁₀», hres, hf0, h⟩ => .intro s₃_0 (.intro s₃_1 (.intro s₃_2 (.intro i₄ (.intro «%result₁₀» (⟨hf0, hva0, rfl, hres, hr0, hr1, h⟩))))))
  kernel_show ((∀ t0 : Int, (t0 = i₄) → ((Outcome.isOk (fieldV s₃ 2) = true) ∧ (∀ t1 : Value, ((fieldV s₃ 2) = .ok t1) → ((Value.isInt t1 = true) ∧ (∀ t2 : Int, (t1 = (Value.int t2)) → ((t0 < t2) ∧ ((Outcome.isOk (fieldV s₃ 0) = true) ∧ (∀ t3 : Value, ((fieldV s₃ 0) = .ok t3) → ((Outcome.isOk (fieldV s₃ 1) = true) ∧ (∀ t4 : Value, ((fieldV s₃ 1) = .ok t4) → ((Value.isInt t4 = true) ∧ (∀ t5 : Int, (t4 = (Value.int t5)) → ((Outcome.isOk (getV μ t3 (Value.int (t5 + t0))) = true) ∧ (∀ t6 : Value, ((getV μ t3 (Value.int (t5 + t0))) = .ok t6) → ((Value.isInt t6 = true) ∧ (∀ t7 : Int, (t6 = (Value.int t7)) → (∃ («%result₁₀» : Int), (Value.int t7) = .int «%result₁₀» ∧ μ <+: μ ∧ (isSInt32 «%result₁₀»)))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `get` meets its contract: every call of `get` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem get₉_correct : get₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [get₉_fn, past₁_fn]) (.cons (.cons .nil past₁_body) get₉_body) (by simp)

/-- The contract of `first`. -/
def first₁₆_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (s₁₁_0 : Diva.Value) (s₁₁_1 : Int) (s₁₁_2 : Int), arg0 = .record [s₁₁_0, .int s₁₁_1, .int s₁₁_2] ∧ isUInt64 s₁₁_1 ∧ isUInt64 s₁₁_2 ∧ Diva.Store.elemsIn μ s₁₁_0 (fun x => isSInt32 x) ∧ ((s₁₁_1 + s₁₁_2) ≤ (Diva.Store.alen μ s₁₁_0)) ∧ (s₁₁_2 > 1)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (s₁₁_0 : Diva.Value) (s₁₁_1 : Int) (s₁₁_2 : Int) («%result₁₇» : Int), μ <+: μ' ∧ arg0 = .record [s₁₁_0, .int s₁₁_1, .int s₁₁_2] ∧ res = .int «%result₁₇» ∧ isUInt64 s₁₁_1 ∧ isUInt64 s₁₁_2 ∧ (isSInt32 «%result₁₇») ∧ ((0 ≤ 1) ∧ (1 < s₁₁_2)) ∧ («%result₁₇» = (Diva.Store.elem μ' s₁₁_0 (s₁₁_1 + 1)))
      | _, _, _, _ => False }

/-- `let first s = ...`, with its contract. -/
def first₁₆_fn : RecFun where
  name := ⟨16, "first"⟩
  recursive := false
  x := ⟨11, "s"⟩
  body := (.letin ⟨12, "%s"⟩ (.var ⟨11, "s"⟩) (.letin ⟨13, "%i"⟩ (.int 0) (.letin ⟨14, "%l"⟩ (.field (.var ⟨12, "%s"⟩) 2) (.letin ⟨15, "_"⟩ (.assert (.binop .lt (.var ⟨13, "%i"⟩) (.var ⟨14, "%l"⟩))) (.get (.field (.var ⟨12, "%s"⟩) 0) (.binop .add (.field (.var ⟨12, "%s"⟩) 1) (.var ⟨13, "%i"⟩)))))))
  ρ := [(⟨9, "get"⟩, get₉_fn.clos), (⟨1, "past"⟩, past₁_fn.clos)]
  spec := first₁₆_spec

/-- The result of `first` is an integer. -/
theorem first₁₆_gives : first₁₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [first₁₆_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `first`. If the proof fails, write one by hand. -/
theorem first₁₆_body : first₁₆_fn.BodyOk .none [first₁₆_fn, get₉_fn, past₁_fn] := by
  intro s₁₁ μ ⟨s₁₁_0, s₁₁_1, s₁₁_2, hva, hr0, hr1, he0, hpre⟩
  apply Vc.vc_body [(⟨11, "s"⟩, .val)] []
    (fun («%result₁₇_v» : Value) (μ' : Store) => ∃ («%result₁₇» : Int), «%result₁₇_v» = .int «%result₁₇» ∧ μ <+: μ' ∧ (isSInt32 «%result₁₇») ∧ ((0 ≤ 1) ∧ (1 < s₁₁_2)) ∧ («%result₁₇» = (Diva.Store.elem μ' s₁₁_0 (s₁₁_1 + 1))))
    [(⟨16, "first"⟩, none), (⟨9, "get"⟩, none), (⟨1, "past"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.lit 0)) (.and (.vok (.field 2 (.var ⟨11, "s"⟩))) (.forall_ .val (.vgives (.field 2 (.var ⟨11, "s"⟩)) (.tmp 1)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 2))) (.and (.lt (.tmp 0) (.tmp 2)) (.and (.vok (.field 0 (.var ⟨11, "s"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨11, "s"⟩)) (.tmp 3)) (.and (.vok (.field 1 (.var ⟨11, "s"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨11, "s"⟩)) (.tmp 4)) (.and (.isInt (.tmp 4)) (.forall_ .int (.veq (.tmp 4) (.int (.tmp 5))) (.and (.ok .init (.get (.tmp 3) (.int (.add (.tmp 5) (.tmp 0))))) (.forall_ .val (.gives .init (.get (.tmp 3) (.int (.add (.tmp 5) (.tmp 0)))) (.tmp 6)) (.and (.isInt (.tmp 6)) (.forall_ .int (.veq (.tmp 6) (.int (.tmp 7))) (.post .init [(.int (.tmp 7))])))))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₁₇», hres, hf0, h⟩ => .intro s₁₁_0 (.intro s₁₁_1 (.intro s₁₁_2 (.intro «%result₁₇» (⟨hf0, hva, hres, hr0, hr1, h⟩)))))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → ((Outcome.isOk (fieldV s₁₁ 2) = true) ∧ (∀ t1 : Value, ((fieldV s₁₁ 2) = .ok t1) → ((Value.isInt t1 = true) ∧ (∀ t2 : Int, (t1 = (Value.int t2)) → ((t0 < t2) ∧ ((Outcome.isOk (fieldV s₁₁ 0) = true) ∧ (∀ t3 : Value, ((fieldV s₁₁ 0) = .ok t3) → ((Outcome.isOk (fieldV s₁₁ 1) = true) ∧ (∀ t4 : Value, ((fieldV s₁₁ 1) = .ok t4) → ((Value.isInt t4 = true) ∧ (∀ t5 : Int, (t4 = (Value.int t5)) → ((Outcome.isOk (getV μ t3 (Value.int (t5 + t0))) = true) ∧ (∀ t6 : Value, ((getV μ t3 (Value.int (t5 + t0))) = .ok t6) → ((Value.isInt t6 = true) ∧ (∀ t7 : Int, (t6 = (Value.int t7)) → (∃ («%result₁₇» : Int), (Value.int t7) = .int «%result₁₇» ∧ μ <+: μ ∧ (isSInt32 «%result₁₇») ∧ ((0 ≤ 1) ∧ (1 < s₁₁_2)) ∧ («%result₁₇» = (Diva.Store.elem μ s₁₁_0 (s₁₁_1 + 1)))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `first` meets its contract: every call of `first` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem first₁₆_correct : first₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [first₁₆_fn, get₉_fn, past₁_fn]) (.cons (.cons (.cons .nil past₁_body) get₉_body) first₁₆_body) (by simp)

/-- The contract of `positive`. -/
def positive₂₄_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], μ => ∃ (s₁₈_0 : Diva.Value) (s₁₈_1 : Int) (s₁₈_2 : Int) (i₁₉ : Int), arg0 = .record [s₁₈_0, .int s₁₈_1, .int s₁₈_2] ∧ arg1 = .int i₁₉ ∧ isUInt64 s₁₈_1 ∧ isUInt64 s₁₈_2 ∧ Diva.Store.elemsIn μ s₁₈_0 (fun x => isSInt32 x) ∧ (isUInt64 i₁₉) ∧ ((s₁₈_1 + s₁₈_2) ≤ (Diva.Store.alen μ s₁₈_0)) ∧ ((0 ≤ i₁₉) ∧ (i₁₉ < s₁₈_2)) ∧ ((Diva.Store.elem μ s₁₈_0 (s₁₈_1 + i₁₉)) > 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], μ, res, μ' => ∃ (s₁₈_0 : Diva.Value) (s₁₈_1 : Int) (s₁₈_2 : Int) (i₁₉ : Int) («%result₂₅» : Int), μ <+: μ' ∧ arg0 = .record [s₁₈_0, .int s₁₈_1, .int s₁₈_2] ∧ arg1 = .int i₁₉ ∧ res = .int «%result₂₅» ∧ isUInt64 s₁₈_1 ∧ isUInt64 s₁₈_2 ∧ (isSInt32 «%result₂₅»)
      | _, _, _, _ => False }

/-- `let positive s i = ...`, with its contract. -/
def positive₂₄_fn : RecFun where
  name := ⟨24, "positive"⟩
  recursive := false
  x := ⟨18, "s"⟩
  rest := [⟨19, "i"⟩]
  body := (.letin ⟨20, "%s"⟩ (.var ⟨18, "s"⟩) (.letin ⟨21, "%i"⟩ (.var ⟨19, "i"⟩) (.letin ⟨22, "%l"⟩ (.field (.var ⟨20, "%s"⟩) 2) (.letin ⟨23, "_"⟩ (.assert (.binop .lt (.var ⟨21, "%i"⟩) (.var ⟨22, "%l"⟩))) (.get (.field (.var ⟨20, "%s"⟩) 0) (.binop .add (.field (.var ⟨20, "%s"⟩) 1) (.var ⟨21, "%i"⟩)))))))
  ρ := [(⟨16, "first"⟩, first₁₆_fn.clos), (⟨9, "get"⟩, get₉_fn.clos), (⟨1, "past"⟩, past₁_fn.clos)]
  spec := positive₂₄_spec

/-- The result of `positive` is an integer. -/
theorem positive₂₄_gives : positive₂₄_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [positive₂₄_spec] at h
  split at h
  · obtain ⟨_, _, _, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `positive`. If the proof fails, write one by hand. -/
theorem positive₂₄_body : positive₂₄_fn.BodyOk .none [positive₂₄_fn, first₁₆_fn, get₉_fn, past₁_fn] := by
  intro s₁₈ va1 μ ⟨s₁₈_0, s₁₈_1, s₁₈_2, i₁₉, hva0, hva1, hr0, hr1, he0, hpre⟩
  subst hva1
  apply Vc.vc_body [(⟨19, "i"⟩, .int), (⟨18, "s"⟩, .val)] []
    (fun («%result₂₅_v» : Value) (μ' : Store) => ∃ («%result₂₅» : Int), «%result₂₅_v» = .int «%result₂₅» ∧ μ <+: μ' ∧ (isSInt32 «%result₂₅»))
    [(⟨24, "positive"⟩, none), (⟨16, "first"⟩, none), (⟨9, "get"⟩, none), (⟨1, "past"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.var ⟨19, "i"⟩)) (.and (.vok (.field 2 (.var ⟨18, "s"⟩))) (.forall_ .val (.vgives (.field 2 (.var ⟨18, "s"⟩)) (.tmp 1)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 2))) (.and (.lt (.tmp 0) (.tmp 2)) (.and (.vok (.field 0 (.var ⟨18, "s"⟩))) (.forall_ .val (.vgives (.field 0 (.var ⟨18, "s"⟩)) (.tmp 3)) (.and (.vok (.field 1 (.var ⟨18, "s"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨18, "s"⟩)) (.tmp 4)) (.and (.isInt (.tmp 4)) (.forall_ .int (.veq (.tmp 4) (.int (.tmp 5))) (.and (.ok .init (.get (.tmp 3) (.int (.add (.tmp 5) (.tmp 0))))) (.forall_ .val (.gives .init (.get (.tmp 3) (.int (.add (.tmp 5) (.tmp 0)))) (.tmp 6)) (.and (.isInt (.tmp 6)) (.forall_ .int (.veq (.tmp 6) (.int (.tmp 7))) (.post .init [(.int (.tmp 7))])))))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₂₅», hres, hf0, h⟩ => .intro s₁₈_0 (.intro s₁₈_1 (.intro s₁₈_2 (.intro i₁₉ (.intro «%result₂₅» (⟨hf0, hva0, rfl, hres, hr0, hr1, h⟩))))))
  kernel_show ((∀ t0 : Int, (t0 = i₁₉) → ((Outcome.isOk (fieldV s₁₈ 2) = true) ∧ (∀ t1 : Value, ((fieldV s₁₈ 2) = .ok t1) → ((Value.isInt t1 = true) ∧ (∀ t2 : Int, (t1 = (Value.int t2)) → ((t0 < t2) ∧ ((Outcome.isOk (fieldV s₁₈ 0) = true) ∧ (∀ t3 : Value, ((fieldV s₁₈ 0) = .ok t3) → ((Outcome.isOk (fieldV s₁₈ 1) = true) ∧ (∀ t4 : Value, ((fieldV s₁₈ 1) = .ok t4) → ((Value.isInt t4 = true) ∧ (∀ t5 : Int, (t4 = (Value.int t5)) → ((Outcome.isOk (getV μ t3 (Value.int (t5 + t0))) = true) ∧ (∀ t6 : Value, ((getV μ t3 (Value.int (t5 + t0))) = .ok t6) → ((Value.isInt t6 = true) ∧ (∀ t7 : Int, (t6 = (Value.int t7)) → (∃ («%result₂₅» : Int), (Value.int t7) = .int «%result₂₅» ∧ μ <+: μ ∧ (isSInt32 «%result₂₅»)))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `positive` meets its contract: every call of `positive` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem positive₂₄_correct : positive₂₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [positive₂₄_fn, first₁₆_fn, get₉_fn, past₁_fn]) (.cons (.cons (.cons (.cons .nil past₁_body) get₉_body) first₁₆_body) positive₂₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (let %a = (Array.make 4 1) in (let _ = (%a.(1) <- 2) in (let _ = (%a.(2) <- 3) in (let _ = (%a.(3) <- 4) in %a)))) in ((positive (let %s = a in {%s; 0; 4})) 4))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [positive₂₄_fn, first₁₆_fn, get₉_fn, past₁_fn] (.letin ⟨30, "a"⟩ (.letin ⟨26, "%a"⟩ (.alloc 0 (.int 4) (.int 1)) (.letin ⟨27, "_"⟩ (.set (.var ⟨26, "%a"⟩) (.int 1) (.int 2)) (.letin ⟨28, "_"⟩ (.set (.var ⟨26, "%a"⟩) (.int 2) (.int 3)) (.letin ⟨29, "_"⟩ (.set (.var ⟨26, "%a"⟩) (.int 3) (.int 4)) (.var ⟨26, "%a"⟩))))) (.app (.app (.var ⟨24, "positive"⟩) (.letin ⟨31, "%s"⟩ (.var ⟨30, "a"⟩) (.record [(.var ⟨31, "%s"⟩), (.int 0), (.int 4)]))) (.int 4))) (fun _ _ => True) [(⟨24, "positive"⟩, positive₂₄_fn.clos), (⟨16, "first"⟩, first₁₆_fn.clos), (⟨9, "get"⟩, get₉_fn.clos), (⟨1, "past"⟩, past₁_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨24, "positive"⟩, some ⟨2, [], .int⟩), (⟨16, "first"⟩, none), (⟨9, "get"⟩, none), (⟨1, "past"⟩, none)] [] []
    (.and (.ok .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.forall_ .val (.gives .init (.alloc (.int (.lit 4)) (.int (.lit 1))) (.tmp 0)) (.and (.ok (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.and (.ok (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.and (.ok (.after (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.lit 3)) (.int (.lit 4)))) (.forall_ .val (.vgives (.record (.cons (.tmp 0) (.cons (.int (.lit 0)) (.cons (.int (.lit 4)) .nil)))) (.tmp 1)) (.and (.pre ⟨24, "positive"⟩ [(.tmp 1), (.int (.lit 4))] (.after (.after (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.lit 3)) (.int (.lit 4))))) (.forall_ .int .tt (.forall_ .store (.postOf ⟨24, "positive"⟩ [(.tmp 1), (.int (.lit 4))] (.after (.after (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.lit 3)) (.int (.lit 4)))) (.int (.tmp 2)) (.tmp 3)) (.post (.tmp 3) []))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, positive₂₄_gives⟩, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((Outcome.isOk (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).1 = true) ∧ (∀ t0 : Value, ((allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).1 = .ok t0) → ((Outcome.isOk (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int (3 : Int)) (Value.int (4 : Int))).1 = true) ∧ (∀ t1 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (4 : Int)) Value.nil)))))) = .ok t1) → ((positive₂₄_spec.pre [t1, (Value.int (4 : Int))] ((setV (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int (3 : Int)) (Value.int (4 : Int))).2)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (positive₂₄_spec.post [t1, (Value.int (4 : Int))] ((setV (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int (3 : Int)) (Value.int (4 : Int))).2) (Value.int t2) (t3)) → True)))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, positive₂₄_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let a = (let %a = (Array.make 4 1) in (let _ = (%a.(1) <- 2) in (let _ = (%a.(2) <- 3) in (let _ = (%a.(3) <- 4) in %a)))) in ((positive (let %s = a in {%s; 0; 4})) 4))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨30, "a"⟩ (.letin ⟨26, "%a"⟩ (.alloc 0 (.int 4) (.int 1)) (.letin ⟨27, "_"⟩ (.set (.var ⟨26, "%a"⟩) (.int 1) (.int 2)) (.letin ⟨28, "_"⟩ (.set (.var ⟨26, "%a"⟩) (.int 2) (.int 3)) (.letin ⟨29, "_"⟩ (.set (.var ⟨26, "%a"⟩) (.int 3) (.int 4)) (.var ⟨26, "%a"⟩))))) (.app (.app (.var ⟨24, "positive"⟩) (.letin ⟨31, "%s"⟩ (.var ⟨30, "a"⟩) (.record [(.var ⟨31, "%s"⟩), (.int 0), (.int 4)]))) (.int 4))) (fun _ _ => True) [(⟨24, "positive"⟩, positive₂₄_fn.clos), (⟨16, "first"⟩, first₁₆_fn.clos), (⟨9, "get"⟩, get₉_fn.clos), (⟨1, "past"⟩, past₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [positive₂₄_fn, first₁₆_fn, get₉_fn, past₁_fn]) (.cons (.cons (.cons (.cons .nil past₁_body) get₉_body) first₁₆_body) positive₂₄_body) (top1_wp μ)
