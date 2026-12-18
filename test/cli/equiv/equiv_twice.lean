import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `twice`, which has no contract. -/
def twice₂_val : Value := .clos [] ⟨0, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) []

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₆_fn : RecFun where
  name := ⟨6, "clamp"⟩
  recursive := false
  x := ⟨3, "x"⟩
  rest := [⟨4, "lo"⟩, ⟨5, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨3, "x"⟩) (.var ⟨4, "lo"⟩)) (.var ⟨4, "lo"⟩) (.ite (.binop .gt (.var ⟨3, "x"⟩) (.var ⟨5, "hi"⟩)) (.var ⟨5, "hi"⟩) (.var ⟨3, "x"⟩)))
  ρ := [(⟨2, "twice"⟩, twice₂_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₃ : Int) (lo₄ : Int) (hi₅ : Int), arg0 = .int x₃ ∧ arg1 = .int lo₄ ∧ arg2 = .int hi₅ ∧ (lo₄ ≤ hi₅)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₃ : Int) (lo₄ : Int) (hi₅ : Int) (r₇ : Int), arg0 = .int x₃ ∧ arg1 = .int lo₄ ∧ arg2 = .int hi₅ ∧ res = .int r₇ ∧ ((lo₄ ≤ r₇) ∧ (r₇ ≤ hi₅))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₆_body : clamp₆_fn.BodyOk .none [clamp₆_fn] := by
  intro va0 va1 va2 μ ⟨x₃, lo₄, hi₅, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body [⟨3, "x"⟩, ⟨4, "lo"⟩, ⟨5, "hi"⟩] (fun r₇ : Int => ((lo₄ ≤ r₇) ∧ (r₇ ≤ hi₅)))
    (.allTmp (.and (.imp (.lt (.var ⟨5, "hi"⟩) (.var ⟨3, "x"⟩)) (.eq (.tmp 0) (.var ⟨5, "hi"⟩))) (.imp (.not (.lt (.var ⟨5, "hi"⟩) (.var ⟨3, "x"⟩))) (.eq (.tmp 0) (.var ⟨3, "x"⟩)))) (.allTmp (.and (.imp (.lt (.var ⟨3, "x"⟩) (.var ⟨4, "lo"⟩)) (.eq (.tmp 1) (.var ⟨4, "lo"⟩))) (.imp (.not (.lt (.var ⟨3, "x"⟩) (.var ⟨4, "lo"⟩))) (.eq (.tmp 1) (.tmp 0)))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.var ⟨3, "x"⟩) (.var ⟨4, "lo"⟩)) .tt) (.imp (.not (.lt (.var ⟨3, "x"⟩) (.var ⟨4, "lo"⟩))) (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.var ⟨5, "hi"⟩) (.var ⟨3, "x"⟩)) .tt) (.imp (.not (.lt (.var ⟨5, "hi"⟩) (.var ⟨3, "x"⟩))) .tt)))))) (.app 0 [(.tmp 1)]))))
    (by decide +kernel) rfl (fun r h => .intro x₃ (.intro lo₄ (.intro hi₅ (.intro r (⟨rfl, rfl, rfl, rfl, h⟩)))))
  kernel_show (∀ t0 : Int, (((hi₅ < x₃) → (t0 = hi₅)) ∧ ((¬ (hi₅ < x₃)) → (t0 = x₃))) → (∀ t1 : Int, (((x₃ < lo₄) → (t1 = lo₄)) ∧ ((¬ (x₃ < lo₄)) → (t1 = t0))) → (((True ∧ (True ∧ True)) ∧ (((x₃ < lo₄) → True) ∧ ((¬ (x₃ < lo₄)) → ((True ∧ (True ∧ True)) ∧ (((hi₅ < x₃) → True) ∧ ((¬ (hi₅ < x₃)) → True)))))) ∧ ((lo₄ ≤ t1) ∧ (t1 ≤ hi₅)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₆_correct : clamp₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₆_fn]) (.cons .nil clamp₆_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₁₀_val : Value := .clos [] ⟨8, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) [(⟨6, "clamp"⟩, clamp₆_fn.clos), (⟨2, "twice"⟩, twice₂_val)]

/-- `let twice_equiv x = ...`, with its contract. -/
def twice_equiv₁₂_fn : RecFun where
  name := ⟨12, "twice_equiv"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .eq (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨8, "x"⟩ (.var ⟨0, "x"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := [(⟨10, "twice"⟩, twice₁₀_val), (⟨6, "clamp"⟩, clamp₆_fn.clos), (⟨2, "twice"⟩, twice₂_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt64 x₀)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₁₁ : Bool), arg0 = .int x₀ ∧ res = .bool r₁₁ ∧ (r₁₁ = true)
      | _, _, _, _ => False }

/-- The proof obligation of `twice_equiv`. If the proof fails, write one by hand. -/
theorem twice_equiv₁₂_body : twice_equiv₁₂_fn.BodyOk .none [twice_equiv₁₂_fn, clamp₆_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  simp [twice_equiv₁₂_fn, twice₁₀_val, clamp₆_fn, twice₂_val, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice_equiv` meets its contract: every call of `twice_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_equiv₁₂_correct : twice_equiv₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_equiv₁₂_fn, clamp₆_fn]) (.cons (.cons .nil clamp₆_body) twice_equiv₁₂_body) (by simp)

/-- `let twice_requires_a_b x = ...`, with its contract. -/
def twice_requires_a_b₁₃_fn : RecFun where
  name := ⟨13, "twice_requires_a_b"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := .unit
  ρ := [(⟨12, "twice_equiv"⟩, twice_equiv₁₂_fn.clos), (⟨10, "twice"⟩, twice₁₀_val), (⟨6, "clamp"⟩, clamp₆_fn.clos), (⟨2, "twice"⟩, twice₂_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt64 x₀)
      | _, _ => False
    post := fun
      | [arg0], _, _, _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `twice_requires_a_b`. If the proof fails, write one by hand. -/
theorem twice_requires_a_b₁₃_body : twice_requires_a_b₁₃_fn.BodyOk .none [twice_requires_a_b₁₃_fn, twice_equiv₁₂_fn, clamp₆_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  simp [twice_requires_a_b₁₃_fn, twice_equiv₁₂_fn, twice₁₀_val, clamp₆_fn, twice₂_val, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice_requires_a_b` meets its contract: every call of `twice_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_requires_a_b₁₃_correct : twice_requires_a_b₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_requires_a_b₁₃_fn, twice_equiv₁₂_fn, clamp₆_fn]) (.cons (.cons (.cons .nil clamp₆_body) twice_equiv₁₂_body) twice_requires_a_b₁₃_body) (by simp)

/-- `let twice_requires_b_a x = ...`, with its contract. -/
def twice_requires_b_a₁₄_fn : RecFun where
  name := ⟨14, "twice_requires_b_a"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := .unit
  ρ := [(⟨13, "twice_requires_a_b"⟩, twice_requires_a_b₁₃_fn.clos), (⟨12, "twice_equiv"⟩, twice_equiv₁₂_fn.clos), (⟨10, "twice"⟩, twice₁₀_val), (⟨6, "clamp"⟩, clamp₆_fn.clos), (⟨2, "twice"⟩, twice₂_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt64 x₀)
      | _, _ => False
    post := fun
      | [arg0], _, _, _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `twice_requires_b_a`. If the proof fails, write one by hand. -/
theorem twice_requires_b_a₁₄_body : twice_requires_b_a₁₄_fn.BodyOk .none [twice_requires_b_a₁₄_fn, twice_requires_a_b₁₃_fn, twice_equiv₁₂_fn, clamp₆_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  simp [twice_requires_b_a₁₄_fn, twice_requires_a_b₁₃_fn, twice_equiv₁₂_fn, twice₁₀_val, clamp₆_fn, twice₂_val, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice_requires_b_a` meets its contract: every call of `twice_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_requires_b_a₁₄_correct : twice_requires_b_a₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_requires_b_a₁₄_fn, twice_requires_a_b₁₃_fn, twice_equiv₁₂_fn, clamp₆_fn]) (.cons (.cons (.cons (.cons .nil clamp₆_body) twice_equiv₁₂_body) twice_requires_a_b₁₃_body) twice_requires_b_a₁₄_body) (by simp)
