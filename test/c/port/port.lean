import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `clamp`. -/
def clamp₃_spec : FunSpec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂) ∧ (lo₁ ≤ hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int) (result₄ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ res = .int result₄ ∧ (isSInt32 result₄) ∧ ((lo₁ ≤ result₄) ∧ (result₄ ≤ hi₂))
      | _, _, _, _ => False }

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₃_fn : RecFun where
  name := ⟨3, "clamp"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.var ⟨1, "lo"⟩) (.ite (.binop .gt (.var ⟨0, "x"⟩) (.var ⟨2, "hi"⟩)) (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩)))
  ρ := []
  spec := clamp₃_spec

/-- The result of `clamp` is an integer. -/
theorem clamp₃_gives : clamp₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [clamp₃_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₃_body : clamp₃_fn.BodyOk .none [clamp₃_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body_st [⟨0, "x"⟩, ⟨1, "lo"⟩, ⟨2, "hi"⟩] [] [] []
    (fun (result₄_v : Value) (μ' : Store) => ∃ (result₄ : Int), result₄_v = .int result₄ ∧ (isSInt32 result₄) ∧ ((lo₁ ≤ result₄) ∧ (result₄ ≤ hi₂)))
    [(⟨3, "clamp"⟩, none)] [.value] [] [] true
    (.forallInt (.imp (.not (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩))) (.and (.imp (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩)) (.eq (.tmp 0) (.var ⟨2, "hi"⟩))) (.imp (.not (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩))) (.eq (.tmp 0) (.var ⟨0, "x"⟩))))) (.forallInt (.and (.imp (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.eq (.tmp 1) (.var ⟨1, "lo"⟩))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩))) (.eq (.tmp 1) (.tmp 0)))) (.appS 0 [.init] [(.int (.tmp 1))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₄, hres, h⟩ => .intro x₀ (.intro lo₁ (.intro hi₂ (.intro result₄ (⟨rfl, rfl, rfl, hres, h⟩)))))
  kernel_show ((∀ t0 : Int, ((¬ (x₀ < lo₁)) → (((hi₂ < x₀) → (t0 = hi₂)) ∧ ((¬ (hi₂ < x₀)) → (t0 = x₀)))) → (∀ t1 : Int, (((x₀ < lo₁) → (t1 = lo₁)) ∧ ((¬ (x₀ < lo₁)) → (t1 = t0))) → (∃ (result₄ : Int), (Value.int t1) = .int result₄ ∧ (isSInt32 result₄) ∧ ((lo₁ ≤ result₄) ∧ (result₄ ≤ hi₂))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₃_correct : clamp₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₃_fn]) (.cons .nil clamp₃_body) (by simp)

/-- The contract of `clamp`. -/
def clamp₈_spec : FunSpec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₅ : Int) (lo₆ : Int) (hi₇ : Int), arg0 = .int x₅ ∧ arg1 = .int lo₆ ∧ arg2 = .int hi₇ ∧ (isSInt32 x₅) ∧ (isSInt32 lo₆) ∧ (isSInt32 hi₇) ∧ (lo₆ ≤ hi₇)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₅ : Int) (lo₆ : Int) (hi₇ : Int) («%result₉» : Int), arg0 = .int x₅ ∧ arg1 = .int lo₆ ∧ arg2 = .int hi₇ ∧ res = .int «%result₉» ∧ (isSInt32 «%result₉»)
      | _, _, _, _ => False }

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₈_fn : RecFun where
  name := ⟨8, "clamp"⟩
  recursive := false
  x := ⟨5, "x"⟩
  rest := [⟨6, "lo"⟩, ⟨7, "hi"⟩]
  body := (.ite (.binop .gt (.var ⟨5, "x"⟩) (.var ⟨7, "hi"⟩)) (.var ⟨7, "hi"⟩) (.ite (.binop .lt (.var ⟨5, "x"⟩) (.var ⟨6, "lo"⟩)) (.var ⟨6, "lo"⟩) (.var ⟨5, "x"⟩)))
  ρ := [(⟨3, "clamp"⟩, clamp₃_fn.clos)]
  spec := clamp₈_spec

/-- The result of `clamp` is an integer. -/
theorem clamp₈_gives : clamp₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [clamp₈_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₈_body : clamp₈_fn.BodyOk .none [clamp₈_fn, clamp₃_fn] := by
  intro va0 va1 va2 μ ⟨x₅, lo₆, hi₇, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body_st [⟨5, "x"⟩, ⟨6, "lo"⟩, ⟨7, "hi"⟩] [] [] []
    (fun («%result₉_v» : Value) (μ' : Store) => ∃ («%result₉» : Int), «%result₉_v» = .int «%result₉» ∧ (isSInt32 «%result₉»))
    [(⟨8, "clamp"⟩, none), (⟨3, "clamp"⟩, none)] [.value, .value] [] [] true
    (.forallInt (.imp (.not (.lt (.var ⟨7, "hi"⟩) (.var ⟨5, "x"⟩))) (.and (.imp (.lt (.var ⟨5, "x"⟩) (.var ⟨6, "lo"⟩)) (.eq (.tmp 0) (.var ⟨6, "lo"⟩))) (.imp (.not (.lt (.var ⟨5, "x"⟩) (.var ⟨6, "lo"⟩))) (.eq (.tmp 0) (.var ⟨5, "x"⟩))))) (.forallInt (.and (.imp (.lt (.var ⟨7, "hi"⟩) (.var ⟨5, "x"⟩)) (.eq (.tmp 1) (.var ⟨7, "hi"⟩))) (.imp (.not (.lt (.var ⟨7, "hi"⟩) (.var ⟨5, "x"⟩))) (.eq (.tmp 1) (.tmp 0)))) (.appS 0 [.init] [(.int (.tmp 1))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₉», hres, h⟩ => .intro x₅ (.intro lo₆ (.intro hi₇ (.intro «%result₉» (⟨rfl, rfl, rfl, hres, h⟩)))))
  kernel_show ((∀ t0 : Int, ((¬ (hi₇ < x₅)) → (((x₅ < lo₆) → (t0 = lo₆)) ∧ ((¬ (x₅ < lo₆)) → (t0 = x₅)))) → (∀ t1 : Int, (((hi₇ < x₅) → (t1 = hi₇)) ∧ ((¬ (hi₇ < x₅)) → (t1 = t0))) → (∃ («%result₉» : Int), (Value.int t1) = .int «%result₉» ∧ (isSInt32 «%result₉»)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₈_correct : clamp₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₈_fn, clamp₃_fn]) (.cons (.cons .nil clamp₃_body) clamp₈_body) (by simp)

/-- The contract of `clamp_equiv`. -/
def clamp_equiv₁₁_spec : FunSpec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂) ∧ (lo₁ ≤ hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int) (r₁₀ : Bool), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ res = .bool r₁₀ ∧ (r₁₀ = true)
      | _, _, _, _ => False }

/-- `let clamp_equiv x lo hi = ...`, with its contract. -/
def clamp_equiv₁₁_fn : RecFun where
  name := ⟨11, "clamp_equiv"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := (.binop .eq (.ite (.binop .lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.var ⟨1, "lo"⟩) (.ite (.binop .gt (.var ⟨0, "x"⟩) (.var ⟨2, "hi"⟩)) (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩))) (.letin ⟨5, "x"⟩ (.var ⟨0, "x"⟩) (.letin ⟨6, "lo"⟩ (.var ⟨1, "lo"⟩) (.letin ⟨7, "hi"⟩ (.var ⟨2, "hi"⟩) (.ite (.binop .gt (.var ⟨5, "x"⟩) (.var ⟨7, "hi"⟩)) (.var ⟨7, "hi"⟩) (.ite (.binop .lt (.var ⟨5, "x"⟩) (.var ⟨6, "lo"⟩)) (.var ⟨6, "lo"⟩) (.var ⟨5, "x"⟩)))))))
  ρ := [(⟨8, "clamp"⟩, clamp₈_fn.clos), (⟨3, "clamp"⟩, clamp₃_fn.clos)]
  spec := clamp_equiv₁₁_spec

/-- The result of `clamp_equiv` is a boolean. -/
theorem clamp_equiv₁₁_gives : clamp_equiv₁₁_spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [clamp_equiv₁₁_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `clamp_equiv`. If the proof fails, write one by hand. -/
theorem clamp_equiv₁₁_body : clamp_equiv₁₁_fn.BodyOk .none [clamp_equiv₁₁_fn, clamp₈_fn, clamp₃_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body_st [⟨0, "x"⟩, ⟨1, "lo"⟩, ⟨2, "hi"⟩] [] [] []
    (fun (r₁₀_v : Value) (μ' : Store) => ∃ (r₁₀ : Bool), r₁₀_v = .bool r₁₀ ∧ (r₁₀ = true))
    [(⟨11, "clamp_equiv"⟩, none), (⟨8, "clamp"⟩, none), (⟨3, "clamp"⟩, none)] [.value, .value, .value] [] [] false
    (.forallInt (.imp (.not (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩))) (.and (.imp (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩)) (.eq (.tmp 0) (.var ⟨2, "hi"⟩))) (.imp (.not (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩))) (.eq (.tmp 0) (.var ⟨0, "x"⟩))))) (.forallInt (.and (.imp (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.eq (.tmp 1) (.var ⟨1, "lo"⟩))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩))) (.eq (.tmp 1) (.tmp 0)))) (.forallInt (.eq (.tmp 2) (.var ⟨0, "x"⟩)) (.forallInt (.eq (.tmp 3) (.var ⟨1, "lo"⟩)) (.forallInt (.eq (.tmp 4) (.var ⟨2, "hi"⟩)) (.forallInt (.imp (.not (.lt (.tmp 4) (.tmp 2))) (.and (.imp (.lt (.tmp 2) (.tmp 3)) (.eq (.tmp 5) (.tmp 3))) (.imp (.not (.lt (.tmp 2) (.tmp 3))) (.eq (.tmp 5) (.tmp 2))))) (.forallInt (.and (.imp (.lt (.tmp 4) (.tmp 2)) (.eq (.tmp 6) (.tmp 4))) (.imp (.not (.lt (.tmp 4) (.tmp 2))) (.eq (.tmp 6) (.tmp 5)))) (.and (.imp (.eq (.tmp 1) (.tmp 6)) (.appS 0 [.init] [(.bool (.lit 1))])) (.imp (.not (.eq (.tmp 1) (.tmp 6))) (.appS 0 [.init] [(.bool (.lit 0))]))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₁₀, hres, h⟩ => .intro x₀ (.intro lo₁ (.intro hi₂ (.intro r₁₀ (⟨rfl, rfl, rfl, hres, h⟩)))))
  kernel_show ((∀ t0 : Int, ((¬ (x₀ < lo₁)) → (((hi₂ < x₀) → (t0 = hi₂)) ∧ ((¬ (hi₂ < x₀)) → (t0 = x₀)))) → (∀ t1 : Int, (((x₀ < lo₁) → (t1 = lo₁)) ∧ ((¬ (x₀ < lo₁)) → (t1 = t0))) → (∀ t2 : Int, (t2 = x₀) → (∀ t3 : Int, (t3 = lo₁) → (∀ t4 : Int, (t4 = hi₂) → (∀ t5 : Int, ((¬ (t4 < t2)) → (((t2 < t3) → (t5 = t3)) ∧ ((¬ (t2 < t3)) → (t5 = t2)))) → (∀ t6 : Int, (((t4 < t2) → (t6 = t4)) ∧ ((¬ (t4 < t2)) → (t6 = t5))) → (((t1 = t6) → (∃ (r₁₀ : Bool), (Value.bool (decide ((1 : Int) ≠ 0))) = .bool r₁₀ ∧ (r₁₀ = true))) ∧ ((¬ (t1 = t6)) → (∃ (r₁₀ : Bool), (Value.bool (decide ((0 : Int) ≠ 0))) = .bool r₁₀ ∧ (r₁₀ = true))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `clamp_equiv` meets its contract: every call of `clamp_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_equiv₁₁_correct : clamp_equiv₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_equiv₁₁_fn, clamp₈_fn, clamp₃_fn]) (.cons (.cons (.cons .nil clamp₃_body) clamp₈_body) clamp_equiv₁₁_body) (by simp)

/-- The contract of `clamp_requires_a_b`. -/
def clamp_requires_a_b₁₂_spec : FunSpec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂) ∧ (lo₁ ≤ hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (lo₁ ≤ hi₂)
      | _, _, _, _ => False }

/-- `let clamp_requires_a_b x lo hi = ...`, with its contract. -/
def clamp_requires_a_b₁₂_fn : RecFun where
  name := ⟨12, "clamp_requires_a_b"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := .unit
  ρ := [(⟨11, "clamp_equiv"⟩, clamp_equiv₁₁_fn.clos), (⟨8, "clamp"⟩, clamp₈_fn.clos), (⟨3, "clamp"⟩, clamp₃_fn.clos)]
  spec := clamp_requires_a_b₁₂_spec

/-- The proof obligation of `clamp_requires_a_b`. If the proof fails, write one by hand. -/
theorem clamp_requires_a_b₁₂_body : clamp_requires_a_b₁₂_fn.BodyOk .none [clamp_requires_a_b₁₂_fn, clamp_equiv₁₁_fn, clamp₈_fn, clamp₃_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body_unit_st [⟨0, "x"⟩, ⟨1, "lo"⟩, ⟨2, "hi"⟩] [] [] []
    (fun μ' : Store => (lo₁ ≤ hi₂))
    [(⟨12, "clamp_requires_a_b"⟩, none), (⟨11, "clamp_equiv"⟩, none), (⟨8, "clamp"⟩, none), (⟨3, "clamp"⟩, none)] [.value, .value, .value, .value] [] []
    (.appS 0 [.init] [])
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ h => .intro x₀ (.intro lo₁ (.intro hi₂ (⟨rfl, rfl, rfl, h⟩))))
  kernel_show (((lo₁ ≤ hi₂)))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_a_b` meets its contract: every call of `clamp_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_a_b₁₂_correct : clamp_requires_a_b₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_a_b₁₂_fn, clamp_equiv₁₁_fn, clamp₈_fn, clamp₃_fn]) (.cons (.cons (.cons (.cons .nil clamp₃_body) clamp₈_body) clamp_equiv₁₁_body) clamp_requires_a_b₁₂_body) (by simp)

/-- The contract of `clamp_requires_b_a`. -/
def clamp_requires_b_a₁₃_spec : FunSpec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂) ∧ (lo₁ ≤ hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (lo₁ ≤ hi₂)
      | _, _, _, _ => False }

/-- `let clamp_requires_b_a x lo hi = ...`, with its contract. -/
def clamp_requires_b_a₁₃_fn : RecFun where
  name := ⟨13, "clamp_requires_b_a"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := .unit
  ρ := [(⟨12, "clamp_requires_a_b"⟩, clamp_requires_a_b₁₂_fn.clos), (⟨11, "clamp_equiv"⟩, clamp_equiv₁₁_fn.clos), (⟨8, "clamp"⟩, clamp₈_fn.clos), (⟨3, "clamp"⟩, clamp₃_fn.clos)]
  spec := clamp_requires_b_a₁₃_spec

/-- The proof obligation of `clamp_requires_b_a`. If the proof fails, write one by hand. -/
theorem clamp_requires_b_a₁₃_body : clamp_requires_b_a₁₃_fn.BodyOk .none [clamp_requires_b_a₁₃_fn, clamp_requires_a_b₁₂_fn, clamp_equiv₁₁_fn, clamp₈_fn, clamp₃_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body_unit_st [⟨0, "x"⟩, ⟨1, "lo"⟩, ⟨2, "hi"⟩] [] [] []
    (fun μ' : Store => (lo₁ ≤ hi₂))
    [(⟨13, "clamp_requires_b_a"⟩, none), (⟨12, "clamp_requires_a_b"⟩, none), (⟨11, "clamp_equiv"⟩, none), (⟨8, "clamp"⟩, none), (⟨3, "clamp"⟩, none)] [.value, .value, .value, .value, .value] [] []
    (.appS 0 [.init] [])
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ h => .intro x₀ (.intro lo₁ (.intro hi₂ (⟨rfl, rfl, rfl, h⟩))))
  kernel_show (((lo₁ ≤ hi₂)))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_b_a` meets its contract: every call of `clamp_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_b_a₁₃_correct : clamp_requires_b_a₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_b_a₁₃_fn, clamp_requires_a_b₁₂_fn, clamp_equiv₁₁_fn, clamp₈_fn, clamp₃_fn]) (.cons (.cons (.cons (.cons (.cons .nil clamp₃_body) clamp₈_body) clamp_equiv₁₁_body) clamp_requires_a_b₁₂_body) clamp_requires_b_a₁₃_body) (by simp)
