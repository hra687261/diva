import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `twice`, which has no contract. -/
def twice₂_val : Value := .clos [] ⟨0, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) []

/-- The contract of `clamp`. -/
def clamp₆_spec : FunSpec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₃ : Int) (lo₄ : Int) (hi₅ : Int), arg0 = .int x₃ ∧ arg1 = .int lo₄ ∧ arg2 = .int hi₅ ∧ (lo₄ ≤ hi₅)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₃ : Int) (lo₄ : Int) (hi₅ : Int) (r₇ : Int), arg0 = .int x₃ ∧ arg1 = .int lo₄ ∧ arg2 = .int hi₅ ∧ res = .int r₇ ∧ ((lo₄ ≤ r₇) ∧ (r₇ ≤ hi₅))
      | _, _, _, _ => False }

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₆_fn : RecFun where
  name := ⟨6, "clamp"⟩
  recursive := false
  x := ⟨3, "x"⟩
  rest := [⟨4, "lo"⟩, ⟨5, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨3, "x"⟩) (.var ⟨4, "lo"⟩)) (.var ⟨4, "lo"⟩) (.ite (.binop .gt (.var ⟨3, "x"⟩) (.var ⟨5, "hi"⟩)) (.var ⟨5, "hi"⟩) (.var ⟨3, "x"⟩)))
  ρ := [(⟨2, "twice"⟩, twice₂_val)]
  spec := clamp₆_spec

/-- The result of `clamp` is an integer. -/
theorem clamp₆_gives : clamp₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [clamp₆_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₆_body : clamp₆_fn.BodyOk .none [clamp₆_fn] := by
  intro va0 va1 va2 μ ⟨x₃, lo₄, hi₅, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body_st [⟨3, "x"⟩, ⟨4, "lo"⟩, ⟨5, "hi"⟩] [] [] []
    (fun (r₇_v : Value) (μ' : Store) => ∃ (r₇ : Int), r₇_v = .int r₇ ∧ ((lo₄ ≤ r₇) ∧ (r₇ ≤ hi₅)))
    [(⟨6, "clamp"⟩, none)] [.value] [] [] true
    (.forallInt (.imp (.not (.lt (.var ⟨3, "x"⟩) (.var ⟨4, "lo"⟩))) (.and (.imp (.lt (.var ⟨5, "hi"⟩) (.var ⟨3, "x"⟩)) (.eq (.tmp 0) (.var ⟨5, "hi"⟩))) (.imp (.not (.lt (.var ⟨5, "hi"⟩) (.var ⟨3, "x"⟩))) (.eq (.tmp 0) (.var ⟨3, "x"⟩))))) (.forallInt (.and (.imp (.lt (.var ⟨3, "x"⟩) (.var ⟨4, "lo"⟩)) (.eq (.tmp 1) (.var ⟨4, "lo"⟩))) (.imp (.not (.lt (.var ⟨3, "x"⟩) (.var ⟨4, "lo"⟩))) (.eq (.tmp 1) (.tmp 0)))) (.appS 0 [.init] [(.int (.tmp 1))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₇, hres, h⟩ => .intro x₃ (.intro lo₄ (.intro hi₅ (.intro r₇ (⟨rfl, rfl, rfl, hres, h⟩)))))
  kernel_show ((∀ t0 : Int, ((¬ (x₃ < lo₄)) → (((hi₅ < x₃) → (t0 = hi₅)) ∧ ((¬ (hi₅ < x₃)) → (t0 = x₃)))) → (∀ t1 : Int, (((x₃ < lo₄) → (t1 = lo₄)) ∧ ((¬ (x₃ < lo₄)) → (t1 = t0))) → (∃ (r₇ : Int), (Value.int t1) = .int r₇ ∧ ((lo₄ ≤ r₇) ∧ (r₇ ≤ hi₅))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₆_correct : clamp₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₆_fn]) (.cons .nil clamp₆_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₁₀_val : Value := .clos [] ⟨8, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) [(⟨6, "clamp"⟩, clamp₆_fn.clos), (⟨2, "twice"⟩, twice₂_val)]

/-- The contract of `twice_equiv`. -/
def twice_equiv₁₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt64 x₀)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₁₁ : Bool), arg0 = .int x₀ ∧ res = .bool r₁₁ ∧ (r₁₁ = true)
      | _, _, _, _ => False }

/-- `let twice_equiv x = ...`, with its contract. -/
def twice_equiv₁₂_fn : RecFun where
  name := ⟨12, "twice_equiv"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .eq (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨8, "x"⟩ (.var ⟨0, "x"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := [(⟨10, "twice"⟩, twice₁₀_val), (⟨6, "clamp"⟩, clamp₆_fn.clos), (⟨2, "twice"⟩, twice₂_val)]
  spec := twice_equiv₁₂_spec

/-- The result of `twice_equiv` is a boolean. -/
theorem twice_equiv₁₂_gives : twice_equiv₁₂_spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [twice_equiv₁₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `twice_equiv`. If the proof fails, write one by hand. -/
theorem twice_equiv₁₂_body : twice_equiv₁₂_fn.BodyOk .none [twice_equiv₁₂_fn, clamp₆_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun (r₁₁_v : Value) (μ' : Store) => ∃ (r₁₁ : Bool), r₁₁_v = .bool r₁₁ ∧ (r₁₁ = true))
    [(⟨12, "twice_equiv"⟩, none), (⟨6, "clamp"⟩, none)] [.value, .value] [] [] false
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩))) (.and (.and (.le (.lit (-9223372036854775808)) (.tmp 0)) (.le (.tmp 0) (.lit 9223372036854775807))) (.forallInt (.eq (.tmp 1) (.var ⟨0, "x"⟩)) (.forallInt (.eq (.tmp 2) (.add (.tmp 1) (.tmp 1))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 2)) (.le (.tmp 2) (.lit 4611686018427387903))) (.and (.imp (.eq (.tmp 0) (.tmp 2)) (.appS 0 [.init] [(.bool (.lit 1))])) (.imp (.not (.eq (.tmp 0) (.tmp 2))) (.appS 0 [.init] [(.bool (.lit 0))]))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₁₁, hres, h⟩ => .intro x₀ (.intro r₁₁ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ + x₀)) → ((((-9223372036854775808 : Int) ≤ t0) ∧ (t0 ≤ (9223372036854775807 : Int))) ∧ (∀ t1 : Int, (t1 = x₀) → (∀ t2 : Int, (t2 = (t1 + t1)) → ((((-4611686018427387904 : Int) ≤ t2) ∧ (t2 ≤ (4611686018427387903 : Int))) ∧ (((t0 = t2) → (∃ (r₁₁ : Bool), (Value.bool (decide ((1 : Int) ≠ 0))) = .bool r₁₁ ∧ (r₁₁ = true))) ∧ ((¬ (t0 = t2)) → (∃ (r₁₁ : Bool), (Value.bool (decide ((0 : Int) ≠ 0))) = .bool r₁₁ ∧ (r₁₁ = true))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice_equiv` meets its contract: every call of `twice_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_equiv₁₂_correct : twice_equiv₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_equiv₁₂_fn, clamp₆_fn]) (.cons (.cons .nil clamp₆_body) twice_equiv₁₂_body) (by simp)

/-- The contract of `twice_requires_a_b`. -/
def twice_requires_a_b₁₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt64 x₀)
      | _, _ => False
    post := fun
      | [arg0], _, _, _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _, _, _ => False }

/-- `let twice_requires_a_b x = ...`, with its contract. -/
def twice_requires_a_b₁₃_fn : RecFun where
  name := ⟨13, "twice_requires_a_b"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := .unit
  ρ := [(⟨12, "twice_equiv"⟩, twice_equiv₁₂_fn.clos), (⟨10, "twice"⟩, twice₁₀_val), (⟨6, "clamp"⟩, clamp₆_fn.clos), (⟨2, "twice"⟩, twice₂_val)]
  spec := twice_requires_a_b₁₃_spec

/-- The proof obligation of `twice_requires_a_b`. If the proof fails, write one by hand. -/
theorem twice_requires_a_b₁₃_body : twice_requires_a_b₁₃_fn.BodyOk .none [twice_requires_a_b₁₃_fn, twice_equiv₁₂_fn, clamp₆_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit_st [⟨0, "x"⟩] [] [] []
    (fun μ' : Store => True)
    [(⟨13, "twice_requires_a_b"⟩, none), (⟨12, "twice_equiv"⟩, none), (⟨6, "clamp"⟩, none)] [.value, .value, .value] [] []
    (.appS 0 [.init] [])
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ h => .intro x₀ (⟨rfl, h⟩))
  kernel_show ((True))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice_requires_a_b` meets its contract: every call of `twice_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_requires_a_b₁₃_correct : twice_requires_a_b₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_requires_a_b₁₃_fn, twice_equiv₁₂_fn, clamp₆_fn]) (.cons (.cons (.cons .nil clamp₆_body) twice_equiv₁₂_body) twice_requires_a_b₁₃_body) (by simp)

/-- The contract of `twice_requires_b_a`. -/
def twice_requires_b_a₁₄_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt64 x₀)
      | _, _ => False
    post := fun
      | [arg0], _, _, _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _, _, _ => False }

/-- `let twice_requires_b_a x = ...`, with its contract. -/
def twice_requires_b_a₁₄_fn : RecFun where
  name := ⟨14, "twice_requires_b_a"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := .unit
  ρ := [(⟨13, "twice_requires_a_b"⟩, twice_requires_a_b₁₃_fn.clos), (⟨12, "twice_equiv"⟩, twice_equiv₁₂_fn.clos), (⟨10, "twice"⟩, twice₁₀_val), (⟨6, "clamp"⟩, clamp₆_fn.clos), (⟨2, "twice"⟩, twice₂_val)]
  spec := twice_requires_b_a₁₄_spec

/-- The proof obligation of `twice_requires_b_a`. If the proof fails, write one by hand. -/
theorem twice_requires_b_a₁₄_body : twice_requires_b_a₁₄_fn.BodyOk .none [twice_requires_b_a₁₄_fn, twice_requires_a_b₁₃_fn, twice_equiv₁₂_fn, clamp₆_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit_st [⟨0, "x"⟩] [] [] []
    (fun μ' : Store => True)
    [(⟨14, "twice_requires_b_a"⟩, none), (⟨13, "twice_requires_a_b"⟩, none), (⟨12, "twice_equiv"⟩, none), (⟨6, "clamp"⟩, none)] [.value, .value, .value, .value] [] []
    (.appS 0 [.init] [])
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ h => .intro x₀ (⟨rfl, h⟩))
  kernel_show ((True))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice_requires_b_a` meets its contract: every call of `twice_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_requires_b_a₁₄_correct : twice_requires_b_a₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_requires_b_a₁₄_fn, twice_requires_a_b₁₃_fn, twice_equiv₁₂_fn, clamp₆_fn]) (.cons (.cons (.cons (.cons .nil clamp₆_body) twice_equiv₁₂_body) twice_requires_a_b₁₃_body) twice_requires_b_a₁₄_body) (by simp)
