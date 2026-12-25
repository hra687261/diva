import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `size`. -/
def size₁_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (s₀_0 : Diva.Value) (s₀_1 : Int) (s₀_2 : Int), arg0 = .record [s₀_0, .int s₀_1, .int s₀_2] ∧ isUInt64 s₀_1 ∧ isUInt64 s₀_2 ∧ Diva.Store.elemsIn μ s₀_0 (fun x => isSInt32 x) ∧ ((s₀_1 + s₀_2) ≤ (Diva.Store.alen μ s₀_0))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (s₀_0 : Diva.Value) (s₀_1 : Int) (s₀_2 : Int) («%result₂» : Int), μ <+: μ' ∧ arg0 = .record [s₀_0, .int s₀_1, .int s₀_2] ∧ res = .int «%result₂» ∧ isUInt64 s₀_1 ∧ isUInt64 s₀_2 ∧ (isUInt64 «%result₂») ∧ («%result₂» = s₀_2)
      | _, _, _, _ => False }

/-- `let size s = ...`, with its contract. -/
def size₁_fn : RecFun where
  name := ⟨1, "size"⟩
  recursive := false
  x := ⟨0, "s"⟩
  body := (.field (.var ⟨0, "s"⟩) 2)
  ρ := []
  spec := size₁_spec

/-- The result of `size` is an integer. -/
theorem size₁_gives : size₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [size₁_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `size`. If the proof fails, write one by hand. -/
theorem size₁_body : size₁_fn.BodyOk .none [size₁_fn] := by
  intro s₀ μ ⟨s₀_0, s₀_1, s₀_2, hva, hr0, hr1, he0, hpre⟩
  apply Vc.vc_body [(⟨0, "s"⟩, .val)] []
    (fun («%result₂_v» : Value) (μ' : Store) => ∃ («%result₂» : Int), «%result₂_v» = .int «%result₂» ∧ μ <+: μ' ∧ (isUInt64 «%result₂») ∧ («%result₂» = s₀_2))
    [(⟨1, "size"⟩, none)] [] [] true
    (.and (.vok (.field 2 (.var ⟨0, "s"⟩))) (.forall_ .val (.vgives (.field 2 (.var ⟨0, "s"⟩)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forall_ .int (.veq (.tmp 0) (.int (.tmp 1))) (.post .init [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₂», hres, hf0, h⟩ => .intro s₀_0 (.intro s₀_1 (.intro s₀_2 (.intro «%result₂» (⟨hf0, hva, hres, hr0, hr1, h⟩)))))
  kernel_show (((Outcome.isOk (fieldV s₀ 2) = true) ∧ (∀ t0 : Value, ((fieldV s₀ 2) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∃ («%result₂» : Int), (Value.int t1) = .int «%result₂» ∧ μ <+: μ ∧ (isUInt64 «%result₂») ∧ («%result₂» = s₀_2)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `size` meets its contract: every call of `size` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem size₁_correct : size₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [size₁_fn]) (.cons .nil size₁_body) (by simp)

/-- The contract of `last_index`. -/
def last_index₅_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (s₃_0 : Diva.Value) (s₃_1 : Int) (s₃_2 : Int), arg0 = .record [s₃_0, .int s₃_1, .int s₃_2] ∧ isUInt64 s₃_1 ∧ isUInt64 s₃_2 ∧ Diva.Store.elemsIn μ s₃_0 (fun x => isSInt32 x) ∧ ((s₃_1 + s₃_2) ≤ (Diva.Store.alen μ s₃_0)) ∧ (¬ (s₃_2 = 0))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (s₃_0 : Diva.Value) (s₃_1 : Int) (s₃_2 : Int) («%result₆» : Int), μ <+: μ' ∧ arg0 = .record [s₃_0, .int s₃_1, .int s₃_2] ∧ res = .int «%result₆» ∧ isUInt64 s₃_1 ∧ isUInt64 s₃_2 ∧ (isUInt64 «%result₆») ∧ («%result₆» < s₃_2)
      | _, _, _, _ => False }

/-- `let last_index s = ...`, with its contract. -/
def last_index₅_fn : RecFun where
  name := ⟨5, "last_index"⟩
  recursive := false
  x := ⟨3, "s"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .sub (.field (.var ⟨3, "s"⟩) 2) (.int 1)) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨1, "size"⟩, size₁_fn.clos)]
  spec := last_index₅_spec

/-- The result of `last_index` is an integer. -/
theorem last_index₅_gives : last_index₅_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [last_index₅_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `last_index`. If the proof fails, write one by hand. -/
theorem last_index₅_body : last_index₅_fn.BodyOk .none [last_index₅_fn, size₁_fn] := by
  intro s₃ μ ⟨s₃_0, s₃_1, s₃_2, hva, hr0, hr1, he0, hpre⟩
  apply Vc.vc_body [(⟨3, "s"⟩, .val)] []
    (fun («%result₆_v» : Value) (μ' : Store) => ∃ («%result₆» : Int), «%result₆_v» = .int «%result₆» ∧ μ <+: μ' ∧ (isUInt64 «%result₆») ∧ («%result₆» < s₃_2))
    [(⟨5, "last_index"⟩, none), (⟨1, "size"⟩, none)] [] [] true
    (.and (.vok (.field 2 (.var ⟨3, "s"⟩))) (.forall_ .val (.vgives (.field 2 (.var ⟨3, "s"⟩)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forall_ .int (.veq (.tmp 0) (.int (.tmp 1))) (.forall_ .int (.eq (.tmp 2) (.sub (.tmp 1) (.lit 1))) (.and (.and (.le (.lit 0) (.tmp 2)) (.le (.tmp 2) (.lit 18446744073709551615))) (.post .init [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₆», hres, hf0, h⟩ => .intro s₃_0 (.intro s₃_1 (.intro s₃_2 (.intro «%result₆» (⟨hf0, hva, hres, hr0, hr1, h⟩)))))
  kernel_show (((Outcome.isOk (fieldV s₃ 2) = true) ∧ (∀ t0 : Value, ((fieldV s₃ 2) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 - (1 : Int))) → ((((0 : Int) ≤ t2) ∧ (t2 ≤ (18446744073709551615 : Int))) ∧ (∃ («%result₆» : Int), (Value.int t2) = .int «%result₆» ∧ μ <+: μ ∧ (isUInt64 «%result₆») ∧ («%result₆» < s₃_2)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `last_index` meets its contract: every call of `last_index` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem last_index₅_correct : last_index₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [last_index₅_fn, size₁_fn]) (.cons (.cons .nil size₁_body) last_index₅_body) (by simp)

/-- The contract of `one_more`. -/
def one_more₉_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (v₇_0 : Diva.Value) (v₇_1 : Int), arg0 = .record [v₇_0, .int v₇_1] ∧ isUInt64 v₇_1 ∧ Diva.Store.elemsIn μ v₇_0 (fun x => isSInt32 x) ∧ ((0 + v₇_1) ≤ (Diva.Store.alen μ v₇_0)) ∧ (v₇_1 < 100)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (v₇_0 : Diva.Value) (v₇_1 : Int) («%result₁₀» : Int), μ <+: μ' ∧ arg0 = .record [v₇_0, .int v₇_1] ∧ res = .int «%result₁₀» ∧ isUInt64 v₇_1 ∧ (isUInt64 «%result₁₀») ∧ («%result₁₀» = (v₇_1 + 1))
      | _, _, _, _ => False }

/-- `let one_more v = ...`, with its contract. -/
def one_more₉_fn : RecFun where
  name := ⟨9, "one_more"⟩
  recursive := false
  x := ⟨7, "v"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨7, "v"⟩) 1) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨5, "last_index"⟩, last_index₅_fn.clos), (⟨1, "size"⟩, size₁_fn.clos)]
  spec := one_more₉_spec

/-- The result of `one_more` is an integer. -/
theorem one_more₉_gives : one_more₉_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [one_more₉_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `one_more`. If the proof fails, write one by hand. -/
theorem one_more₉_body : one_more₉_fn.BodyOk .none [one_more₉_fn, last_index₅_fn, size₁_fn] := by
  intro v₇ μ ⟨v₇_0, v₇_1, hva, hr0, he0, hpre⟩
  apply Vc.vc_body [(⟨7, "v"⟩, .val)] []
    (fun («%result₁₀_v» : Value) (μ' : Store) => ∃ («%result₁₀» : Int), «%result₁₀_v» = .int «%result₁₀» ∧ μ <+: μ' ∧ (isUInt64 «%result₁₀») ∧ («%result₁₀» = (v₇_1 + 1)))
    [(⟨9, "one_more"⟩, none), (⟨5, "last_index"⟩, none), (⟨1, "size"⟩, none)] [] [] true
    (.and (.vok (.field 1 (.var ⟨7, "v"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨7, "v"⟩)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forall_ .int (.veq (.tmp 0) (.int (.tmp 1))) (.forall_ .int (.eq (.tmp 2) (.add (.tmp 1) (.lit 1))) (.and (.and (.le (.lit 0) (.tmp 2)) (.le (.tmp 2) (.lit 18446744073709551615))) (.post .init [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₁₀», hres, hf0, h⟩ => .intro v₇_0 (.intro v₇_1 (.intro «%result₁₀» (⟨hf0, hva, hres, hr0, h⟩))))
  kernel_show (((Outcome.isOk (fieldV v₇ 1) = true) ∧ (∀ t0 : Value, ((fieldV v₇ 1) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 + (1 : Int))) → ((((0 : Int) ≤ t2) ∧ (t2 ≤ (18446744073709551615 : Int))) ∧ (∃ («%result₁₀» : Int), (Value.int t2) = .int «%result₁₀» ∧ μ <+: μ ∧ (isUInt64 «%result₁₀») ∧ («%result₁₀» = (v₇_1 + 1))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 ⊢
  all_goals split_omega

/-- `one_more` meets its contract: every call of `one_more` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem one_more₉_correct : one_more₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [one_more₉_fn, last_index₅_fn, size₁_fn]) (.cons (.cons (.cons .nil size₁_body) last_index₅_body) one_more₉_body) (by simp)

/-- The contract of `rest`. -/
def rest₁₄_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], μ => ∃ (a₁₁ : Diva.Value) (i₁₂ : Int), arg0 = a₁₁ ∧ arg1 = .int i₁₂ ∧ Diva.Store.elemsIn μ a₁₁ (fun x => isSInt32 x) ∧ (isUInt64 i₁₂) ∧ ((0 + 4) ≤ (Diva.Store.alen μ a₁₁)) ∧ (i₁₂ < 4)
      | _, _ => False
    post := fun
      | [arg0, arg1], μ, res, μ' => ∃ (a₁₁ : Diva.Value) (i₁₂ : Int) («%result₁₅» : Int), μ <+: μ' ∧ arg0 = a₁₁ ∧ arg1 = .int i₁₂ ∧ res = .int «%result₁₅» ∧ (isUInt64 «%result₁₅») ∧ («%result₁₅» = (4 - i₁₂))
      | _, _, _, _ => False }

/-- `let rest a i = ...`, with its contract. -/
def rest₁₄_fn : RecFun where
  name := ⟨14, "rest"⟩
  recursive := false
  x := ⟨11, "a"⟩
  rest := [⟨12, "i"⟩]
  body := (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 4) (.var ⟨12, "i"⟩)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨9, "one_more"⟩, one_more₉_fn.clos), (⟨5, "last_index"⟩, last_index₅_fn.clos), (⟨1, "size"⟩, size₁_fn.clos)]
  spec := rest₁₄_spec

/-- The result of `rest` is an integer. -/
theorem rest₁₄_gives : rest₁₄_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [rest₁₄_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `rest`. If the proof fails, write one by hand. -/
theorem rest₁₄_body : rest₁₄_fn.BodyOk .none [rest₁₄_fn, one_more₉_fn, last_index₅_fn, size₁_fn] := by
  intro va0 va1 μ ⟨a₁₁, i₁₂, hva0, hva1, he0, hpre⟩
  subst va0 hva1
  apply Vc.vc_body [(⟨12, "i"⟩, .int), (⟨11, "a"⟩, .val)] []
    (fun («%result₁₅_v» : Value) (μ' : Store) => ∃ («%result₁₅» : Int), «%result₁₅_v» = .int «%result₁₅» ∧ μ <+: μ' ∧ (isUInt64 «%result₁₅») ∧ («%result₁₅» = (4 - i₁₂)))
    [(⟨14, "rest"⟩, none), (⟨9, "one_more"⟩, none), (⟨5, "last_index"⟩, none), (⟨1, "size"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.sub (.lit 4) (.var ⟨12, "i"⟩))) (.and (.and (.le (.lit 0) (.tmp 0)) (.le (.tmp 0) (.lit 18446744073709551615))) (.post .init [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₁₅», hres, hf0, h⟩ => .intro a₁₁ (.intro i₁₂ (.intro «%result₁₅» (⟨hf0, rfl, rfl, hres, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = ((4 : Int) - i₁₂)) → ((((0 : Int) ≤ t0) ∧ (t0 ≤ (18446744073709551615 : Int))) ∧ (∃ («%result₁₅» : Int), (Value.int t0) = .int «%result₁₅» ∧ μ <+: μ ∧ (isUInt64 «%result₁₅») ∧ («%result₁₅» = (4 - i₁₂))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `rest` meets its contract: every call of `rest` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem rest₁₄_correct : rest₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [rest₁₄_fn, one_more₉_fn, last_index₅_fn, size₁_fn]) (.cons (.cons (.cons (.cons .nil size₁_body) last_index₅_body) one_more₉_body) rest₁₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (let %a = (Array.make 4 1) in (let _ = (%a.(1) <- 2) in (let _ = (%a.(2) <- 3) in (let _ = (%a.(3) <- 4) in %a)))) in (let v = {(let %a = (Array.make 2 5) in (let _ = (%a.(1) <- 6) in %a)); 2} in (let n = (let %r = ((let %r = ((let %r = ((size (let %s = a in {%s; 0; 4})) + (last_index (let %s = a in (let %lo = 1 in (let %hi = 4 in (let _ = (assert (%lo <= %hi)) in (let _ = (assert (%hi <= 4)) in {%s; %lo; (%hi - %lo)}))))))) in (let _ = (assert (if (0 <= %r) then (%r <= 18446744073709551615) else false)) in %r)) + (one_more v)) in (let _ = (assert (if (0 <= %r) then (%r <= 18446744073709551615) else false)) in %r)) + ((rest a) 1)) in (let _ = (assert (if (0 <= %r) then (%r <= 18446744073709551615) else false)) in %r)) in (let %c = ((n + 4294967296) mod 4294967296) in (if (%c <= 2147483647) then %c else (%c - 4294967296))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [rest₁₄_fn, one_more₉_fn, last_index₅_fn, size₁_fn] (.letin ⟨20, "a"⟩ (.letin ⟨16, "%a"⟩ (.alloc 0 (.int 4) (.int 1)) (.letin ⟨17, "_"⟩ (.set (.var ⟨16, "%a"⟩) (.int 1) (.int 2)) (.letin ⟨18, "_"⟩ (.set (.var ⟨16, "%a"⟩) (.int 2) (.int 3)) (.letin ⟨19, "_"⟩ (.set (.var ⟨16, "%a"⟩) (.int 3) (.int 4)) (.var ⟨16, "%a"⟩))))) (.letin ⟨23, "v"⟩ (.record [(.letin ⟨21, "%a"⟩ (.alloc 1 (.int 2) (.int 5)) (.letin ⟨22, "_"⟩ (.set (.var ⟨21, "%a"⟩) (.int 1) (.int 6)) (.var ⟨21, "%a"⟩))), (.int 2)]) (.letin ⟨33, "n"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨1, "size"⟩) (.letin ⟨24, "%s"⟩ (.var ⟨20, "a"⟩) (.record [(.var ⟨24, "%s"⟩), (.int 0), (.int 4)]))) (.app (.var ⟨5, "last_index"⟩) (.letin ⟨25, "%s"⟩ (.var ⟨20, "a"⟩) (.letin ⟨26, "%lo"⟩ (.int 1) (.letin ⟨27, "%hi"⟩ (.int 4) (.letin ⟨28, "_"⟩ (.assert (.binop .le (.var ⟨26, "%lo"⟩) (.var ⟨27, "%hi"⟩))) (.letin ⟨29, "_"⟩ (.assert (.binop .le (.var ⟨27, "%hi"⟩) (.int 4))) (.record [(.var ⟨25, "%s"⟩), (.var ⟨26, "%lo"⟩), (.binop .sub (.var ⟨27, "%hi"⟩) (.var ⟨26, "%lo"⟩))])))))))) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨9, "one_more"⟩) (.var ⟨23, "v"⟩))) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨14, "rest"⟩) (.var ⟨20, "a"⟩)) (.int 1))) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨34, "%c"⟩ (.binop .mod (.binop .add (.var ⟨33, "n"⟩) (.int 4294967296)) (.int 4294967296)) (.ite (.binop .le (.var ⟨34, "%c"⟩) (.int 2147483647)) (.var ⟨34, "%c"⟩) (.binop .sub (.var ⟨34, "%c"⟩) (.int 4294967296))))))) (fun _ _ => True) [(⟨14, "rest"⟩, rest₁₄_fn.clos), (⟨9, "one_more"⟩, one_more₉_fn.clos), (⟨5, "last_index"⟩, last_index₅_fn.clos), (⟨1, "size"⟩, size₁_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨14, "rest"⟩, some ⟨2, [], .int⟩), (⟨9, "one_more"⟩, some ⟨1, [], .int⟩), (⟨5, "last_index"⟩, some ⟨1, [], .int⟩), (⟨1, "size"⟩, some ⟨1, [], .int⟩)] [] []
    (.and (.ok .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.forall_ .val (.gives .init (.alloc (.int (.lit 4)) (.int (.lit 1))) (.tmp 0)) (.and (.ok (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.and (.ok (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.and (.ok (.after (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.lit 3)) (.int (.lit 4)))) (.and (.ok (.after (.after (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.lit 3)) (.int (.lit 4)))) (.alloc (.int (.lit 2)) (.int (.lit 5)))) (.forall_ .val (.gives (.after (.after (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.lit 3)) (.int (.lit 4)))) (.alloc (.int (.lit 2)) (.int (.lit 5))) (.tmp 1)) (.and (.ok (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.lit 3)) (.int (.lit 4)))) (.alloc (.int (.lit 2)) (.int (.lit 5)))) (.set (.tmp 1) (.int (.lit 1)) (.int (.lit 6)))) (.forall_ .val (.vgives (.record (.cons (.tmp 1) (.cons (.int (.lit 2)) .nil))) (.tmp 2)) (.forall_ .val (.vgives (.record (.cons (.tmp 0) (.cons (.int (.lit 0)) (.cons (.int (.lit 4)) .nil)))) (.tmp 3)) (.and (.pre ⟨1, "size"⟩ [(.tmp 3)] (.after (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.lit 3)) (.int (.lit 4)))) (.alloc (.int (.lit 2)) (.int (.lit 5)))) (.set (.tmp 1) (.int (.lit 1)) (.int (.lit 6))))) (.forall_ .int .tt (.forall_ .store (.postOf ⟨1, "size"⟩ [(.tmp 3)] (.after (.after (.after (.after (.after (.after .init (.alloc (.int (.lit 4)) (.int (.lit 1)))) (.set (.tmp 0) (.int (.lit 1)) (.int (.lit 2)))) (.set (.tmp 0) (.int (.lit 2)) (.int (.lit 3)))) (.set (.tmp 0) (.int (.lit 3)) (.int (.lit 4)))) (.alloc (.int (.lit 2)) (.int (.lit 5)))) (.set (.tmp 1) (.int (.lit 1)) (.int (.lit 6)))) (.int (.tmp 4)) (.tmp 5)) (.forall_ .int (.eq (.tmp 6) (.lit 1)) (.forall_ .int (.eq (.tmp 7) (.lit 4)) (.and (.le (.tmp 6) (.tmp 7)) (.and (.le (.tmp 7) (.lit 4)) (.forall_ .val (.vgives (.record (.cons (.tmp 0) (.cons (.int (.tmp 6)) (.cons (.int (.sub (.tmp 7) (.tmp 6))) .nil)))) (.tmp 8)) (.and (.pre ⟨5, "last_index"⟩ [(.tmp 8)] (.tmp 5)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨5, "last_index"⟩ [(.tmp 8)] (.tmp 5) (.int (.tmp 9)) (.tmp 10)) (.forall_ .int (.eq (.tmp 11) (.add (.tmp 4) (.tmp 9))) (.and (.and (.le (.lit 0) (.tmp 11)) (.le (.tmp 11) (.lit 18446744073709551615))) (.and (.pre ⟨9, "one_more"⟩ [(.tmp 2)] (.tmp 10)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨9, "one_more"⟩ [(.tmp 2)] (.tmp 10) (.int (.tmp 12)) (.tmp 13)) (.forall_ .int (.eq (.tmp 14) (.add (.tmp 11) (.tmp 12))) (.and (.and (.le (.lit 0) (.tmp 14)) (.le (.tmp 14) (.lit 18446744073709551615))) (.and (.pre ⟨14, "rest"⟩ [(.tmp 0), (.int (.lit 1))] (.tmp 13)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨14, "rest"⟩ [(.tmp 0), (.int (.lit 1))] (.tmp 13) (.int (.tmp 15)) (.tmp 16)) (.forall_ .int (.eq (.tmp 17) (.add (.tmp 14) (.tmp 15))) (.and (.and (.le (.lit 0) (.tmp 17)) (.le (.tmp 17) (.lit 18446744073709551615))) (.forall_ .int (.eq (.tmp 18) (.tmp 17)) (.forall_ .int (.eq (.tmp 19) (.mod (.add (.tmp 18) (.lit 4294967296)) (.lit 4294967296))) (.forall_ .int (.and (.imp (.le (.tmp 19) (.lit 2147483647)) (.eq (.tmp 20) (.tmp 19))) (.imp (.not (.le (.tmp 19) (.lit 2147483647))) (.eq (.tmp 20) (.sub (.tmp 19) (.lit 4294967296))))) (.post (.tmp 16) [])))))))))))))))))))))))))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, rest₁₄_gives⟩, rfl, ⟨rfl, rfl, rfl, one_more₉_gives⟩, rfl, ⟨rfl, rfl, rfl, last_index₅_gives⟩, rfl, ⟨rfl, rfl, rfl, size₁_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((Outcome.isOk (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).1 = true) ∧ (∀ t0 : Value, ((allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).1 = .ok t0) → ((Outcome.isOk (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).1 = true) ∧ ((Outcome.isOk (setV (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int (3 : Int)) (Value.int (4 : Int))).1 = true) ∧ ((Outcome.isOk (allocV (setV (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int (3 : Int)) (Value.int (4 : Int))).2 (Value.int (2 : Int)) (Value.int (5 : Int))).1 = true) ∧ (∀ t1 : Value, ((allocV (setV (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int (3 : Int)) (Value.int (4 : Int))).2 (Value.int (2 : Int)) (Value.int (5 : Int))).1 = .ok t1) → ((Outcome.isOk (setV (allocV (setV (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int (3 : Int)) (Value.int (4 : Int))).2 (Value.int (2 : Int)) (Value.int (5 : Int))).2 t1 (Value.int (1 : Int)) (Value.int (6 : Int))).1 = true) ∧ (∀ t2 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t1 (Value.cons (Value.int (2 : Int)) Value.nil))))) = .ok t2) → (∀ t3 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int (4 : Int)) Value.nil)))))) = .ok t3) → ((size₁_spec.pre [t3] ((setV (allocV (setV (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int (3 : Int)) (Value.int (4 : Int))).2 (Value.int (2 : Int)) (Value.int (5 : Int))).2 t1 (Value.int (1 : Int)) (Value.int (6 : Int))).2)) ∧ (∀ t4 : Int, True → (∀ t5 : Store, (size₁_spec.post [t3] ((setV (allocV (setV (setV (setV (allocV μ (Value.int (4 : Int)) (Value.int (1 : Int))).2 t0 (Value.int (1 : Int)) (Value.int (2 : Int))).2 t0 (Value.int (2 : Int)) (Value.int (3 : Int))).2 t0 (Value.int (3 : Int)) (Value.int (4 : Int))).2 (Value.int (2 : Int)) (Value.int (5 : Int))).2 t1 (Value.int (1 : Int)) (Value.int (6 : Int))).2) (Value.int t4) (t5)) → (∀ t6 : Int, (t6 = (1 : Int)) → (∀ t7 : Int, (t7 = (4 : Int)) → ((t6 ≤ t7) ∧ ((t7 ≤ (4 : Int)) ∧ (∀ t8 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons (Value.int t6) (Value.cons (Value.int (t7 - t6)) Value.nil)))))) = .ok t8) → ((last_index₅_spec.pre [t8] (t5)) ∧ (∀ t9 : Int, True → (∀ t10 : Store, (last_index₅_spec.post [t8] (t5) (Value.int t9) (t10)) → (∀ t11 : Int, (t11 = (t4 + t9)) → ((((0 : Int) ≤ t11) ∧ (t11 ≤ (18446744073709551615 : Int))) ∧ ((one_more₉_spec.pre [t2] (t10)) ∧ (∀ t12 : Int, True → (∀ t13 : Store, (one_more₉_spec.post [t2] (t10) (Value.int t12) (t13)) → (∀ t14 : Int, (t14 = (t11 + t12)) → ((((0 : Int) ≤ t14) ∧ (t14 ≤ (18446744073709551615 : Int))) ∧ ((rest₁₄_spec.pre [t0, (Value.int (1 : Int))] (t13)) ∧ (∀ t15 : Int, True → (∀ t16 : Store, (rest₁₄_spec.post [t0, (Value.int (1 : Int))] (t13) (Value.int t15) (t16)) → (∀ t17 : Int, (t17 = (t14 + t15)) → ((((0 : Int) ≤ t17) ∧ (t17 ≤ (18446744073709551615 : Int))) ∧ (∀ t18 : Int, (t18 = t17) → (∀ t19 : Int, (t19 = (Int.tmod (t18 + (4294967296 : Int)) (4294967296 : Int))) → (∀ t20 : Int, (((t19 ≤ (2147483647 : Int)) → (t20 = t19)) ∧ ((¬ (t19 ≤ (2147483647 : Int))) → (t20 = (t19 - (4294967296 : Int))))) → True))))))))))))))))))))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, rest₁₄_spec, one_more₉_spec, last_index₅_spec, size₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let a = (let %a = (Array.make 4 1) in (let _ = (%a.(1) <- 2) in (let _ = (%a.(2) <- 3) in (let _ = (%a.(3) <- 4) in %a)))) in (let v = {(let %a = (Array.make 2 5) in (let _ = (%a.(1) <- 6) in %a)); 2} in (let n = (let %r = ((let %r = ((let %r = ((size (let %s = a in {%s; 0; 4})) + (last_index (let %s = a in (let %lo = 1 in (let %hi = 4 in (let _ = (assert (%lo <= %hi)) in (let _ = (assert (%hi <= 4)) in {%s; %lo; (%hi - %lo)}))))))) in (let _ = (assert (if (0 <= %r) then (%r <= 18446744073709551615) else false)) in %r)) + (one_more v)) in (let _ = (assert (if (0 <= %r) then (%r <= 18446744073709551615) else false)) in %r)) + ((rest a) 1)) in (let _ = (assert (if (0 <= %r) then (%r <= 18446744073709551615) else false)) in %r)) in (let %c = ((n + 4294967296) mod 4294967296) in (if (%c <= 2147483647) then %c else (%c - 4294967296))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨20, "a"⟩ (.letin ⟨16, "%a"⟩ (.alloc 0 (.int 4) (.int 1)) (.letin ⟨17, "_"⟩ (.set (.var ⟨16, "%a"⟩) (.int 1) (.int 2)) (.letin ⟨18, "_"⟩ (.set (.var ⟨16, "%a"⟩) (.int 2) (.int 3)) (.letin ⟨19, "_"⟩ (.set (.var ⟨16, "%a"⟩) (.int 3) (.int 4)) (.var ⟨16, "%a"⟩))))) (.letin ⟨23, "v"⟩ (.record [(.letin ⟨21, "%a"⟩ (.alloc 1 (.int 2) (.int 5)) (.letin ⟨22, "_"⟩ (.set (.var ⟨21, "%a"⟩) (.int 1) (.int 6)) (.var ⟨21, "%a"⟩))), (.int 2)]) (.letin ⟨33, "n"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨1, "size"⟩) (.letin ⟨24, "%s"⟩ (.var ⟨20, "a"⟩) (.record [(.var ⟨24, "%s"⟩), (.int 0), (.int 4)]))) (.app (.var ⟨5, "last_index"⟩) (.letin ⟨25, "%s"⟩ (.var ⟨20, "a"⟩) (.letin ⟨26, "%lo"⟩ (.int 1) (.letin ⟨27, "%hi"⟩ (.int 4) (.letin ⟨28, "_"⟩ (.assert (.binop .le (.var ⟨26, "%lo"⟩) (.var ⟨27, "%hi"⟩))) (.letin ⟨29, "_"⟩ (.assert (.binop .le (.var ⟨27, "%hi"⟩) (.int 4))) (.record [(.var ⟨25, "%s"⟩), (.var ⟨26, "%lo"⟩), (.binop .sub (.var ⟨27, "%hi"⟩) (.var ⟨26, "%lo"⟩))])))))))) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨9, "one_more"⟩) (.var ⟨23, "v"⟩))) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨14, "rest"⟩) (.var ⟨20, "a"⟩)) (.int 1))) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 18446744073709551615)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨34, "%c"⟩ (.binop .mod (.binop .add (.var ⟨33, "n"⟩) (.int 4294967296)) (.int 4294967296)) (.ite (.binop .le (.var ⟨34, "%c"⟩) (.int 2147483647)) (.var ⟨34, "%c"⟩) (.binop .sub (.var ⟨34, "%c"⟩) (.int 4294967296))))))) (fun _ _ => True) [(⟨14, "rest"⟩, rest₁₄_fn.clos), (⟨9, "one_more"⟩, one_more₉_fn.clos), (⟨5, "last_index"⟩, last_index₅_fn.clos), (⟨1, "size"⟩, size₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [rest₁₄_fn, one_more₉_fn, last_index₅_fn, size₁_fn]) (.cons (.cons (.cons (.cons .nil size₁_body) last_index₅_body) one_more₉_body) rest₁₄_body) (top1_wp μ)
