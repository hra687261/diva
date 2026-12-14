import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `twice`, which has no contract. -/
def twice₉_val : Value := .clos [] ⟨7, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "x"⟩) (.var ⟨7, "x"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) []

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₁₃_fn : RecFun where
  name := ⟨13, "clamp"⟩
  recursive := false
  x := ⟨10, "x"⟩
  rest := [⟨11, "lo"⟩, ⟨12, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨10, "x"⟩) (.var ⟨11, "lo"⟩)) (.var ⟨11, "lo"⟩) (.ite (.binop .gt (.var ⟨10, "x"⟩) (.var ⟨12, "hi"⟩)) (.var ⟨12, "hi"⟩) (.var ⟨10, "x"⟩)))
  ρ := [(⟨9, "twice"⟩, twice₉_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₁₀ : Int) (lo₁₁ : Int) (hi₁₂ : Int), arg0 = .int x₁₀ ∧ arg1 = .int lo₁₁ ∧ arg2 = .int hi₁₂ ∧ (lo₁₁ ≤ hi₁₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₁₀ : Int) (lo₁₁ : Int) (hi₁₂ : Int) (r₁₄ : Int), arg0 = .int x₁₀ ∧ arg1 = .int lo₁₁ ∧ arg2 = .int hi₁₂ ∧ res = .int r₁₄ ∧ ((lo₁₁ ≤ r₁₄) ∧ (r₁₄ ≤ hi₁₂))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₁₃_body : clamp₁₃_fn.BodyOk .none [clamp₁₃_fn] := by
  intro va0 va1 va2 μ ⟨x₁₀, lo₁₁, hi₁₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp₁₃_fn, twice₉_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁₃_correct : clamp₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁₃_fn]) (.cons .nil clamp₁₃_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₁₇_val : Value := .clos [] ⟨15, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨15, "x"⟩) (.var ⟨15, "x"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) [(⟨13, "clamp"⟩, clamp₁₃_fn.clos), (⟨9, "twice"⟩, twice₉_val)]

/-- `let twice_equiv x = ...`, with its contract. -/
def twice_equiv₁₉_fn : RecFun where
  name := ⟨19, "twice_equiv"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.binop .eq (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "x"⟩) (.var ⟨7, "x"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨15, "x"⟩ (.var ⟨7, "x"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨15, "x"⟩) (.var ⟨15, "x"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := [(⟨17, "twice"⟩, twice₁₇_val), (⟨13, "clamp"⟩, clamp₁₃_fn.clos), (⟨9, "twice"⟩, twice₉_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ (isSInt64 x₇)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (r₁₈ : Bool), arg0 = .int x₇ ∧ res = .bool r₁₈ ∧ (r₁₈ = true)
      | _, _, _, _ => False }

/-- The proof obligation of `twice_equiv`. If the proof fails, write one by hand. -/
theorem twice_equiv₁₉_body : twice_equiv₁₉_fn.BodyOk .none [twice_equiv₁₉_fn, clamp₁₃_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [twice_equiv₁₉_fn, twice₁₇_val, clamp₁₃_fn, twice₉_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice_equiv` meets its contract: every call of `twice_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_equiv₁₉_correct : twice_equiv₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_equiv₁₉_fn, clamp₁₃_fn]) (.cons (.cons .nil clamp₁₃_body) twice_equiv₁₉_body) (by simp)

/-- `let twice_requires_a_b x = ...`, with its contract. -/
def twice_requires_a_b₂₀_fn : RecFun where
  name := ⟨20, "twice_requires_a_b"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := .unit
  ρ := [(⟨19, "twice_equiv"⟩, twice_equiv₁₉_fn.clos), (⟨17, "twice"⟩, twice₁₇_val), (⟨13, "clamp"⟩, clamp₁₃_fn.clos), (⟨9, "twice"⟩, twice₉_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ (isSInt64 x₇)
      | _, _ => False
    post := fun
      | [arg0], _, _, _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `twice_requires_a_b`. If the proof fails, write one by hand. -/
theorem twice_requires_a_b₂₀_body : twice_requires_a_b₂₀_fn.BodyOk .none [twice_requires_a_b₂₀_fn, twice_equiv₁₉_fn, clamp₁₃_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [twice_requires_a_b₂₀_fn, twice_equiv₁₉_fn, twice₁₇_val, clamp₁₃_fn, twice₉_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice_requires_a_b` meets its contract: every call of `twice_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_requires_a_b₂₀_correct : twice_requires_a_b₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_requires_a_b₂₀_fn, twice_equiv₁₉_fn, clamp₁₃_fn]) (.cons (.cons (.cons .nil clamp₁₃_body) twice_equiv₁₉_body) twice_requires_a_b₂₀_body) (by simp)

/-- `let twice_requires_b_a x = ...`, with its contract. -/
def twice_requires_b_a₂₁_fn : RecFun where
  name := ⟨21, "twice_requires_b_a"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := .unit
  ρ := [(⟨20, "twice_requires_a_b"⟩, twice_requires_a_b₂₀_fn.clos), (⟨19, "twice_equiv"⟩, twice_equiv₁₉_fn.clos), (⟨17, "twice"⟩, twice₁₇_val), (⟨13, "clamp"⟩, clamp₁₃_fn.clos), (⟨9, "twice"⟩, twice₉_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ (isSInt64 x₇)
      | _, _ => False
    post := fun
      | [arg0], _, _, _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `twice_requires_b_a`. If the proof fails, write one by hand. -/
theorem twice_requires_b_a₂₁_body : twice_requires_b_a₂₁_fn.BodyOk .none [twice_requires_b_a₂₁_fn, twice_requires_a_b₂₀_fn, twice_equiv₁₉_fn, clamp₁₃_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [twice_requires_b_a₂₁_fn, twice_requires_a_b₂₀_fn, twice_equiv₁₉_fn, twice₁₇_val, clamp₁₃_fn, twice₉_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice_requires_b_a` meets its contract: every call of `twice_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_requires_b_a₂₁_correct : twice_requires_b_a₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_requires_b_a₂₁_fn, twice_requires_a_b₂₀_fn, twice_equiv₁₉_fn, clamp₁₃_fn]) (.cons (.cons (.cons (.cons .nil clamp₁₃_body) twice_equiv₁₉_body) twice_requires_a_b₂₀_body) twice_requires_b_a₂₁_body) (by simp)
