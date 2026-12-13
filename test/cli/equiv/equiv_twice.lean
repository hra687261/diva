import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `twice`, which has no contract. -/
def twice₈_val : Value := .clos [] ⟨6, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "x"⟩) (.var ⟨6, "x"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) []

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₁₂_fn : RecFun where
  name := ⟨12, "clamp"⟩
  recursive := false
  x := ⟨9, "x"⟩
  rest := [⟨10, "lo"⟩, ⟨11, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨9, "x"⟩) (.var ⟨10, "lo"⟩)) (.var ⟨10, "lo"⟩) (.ite (.binop .gt (.var ⟨9, "x"⟩) (.var ⟨11, "hi"⟩)) (.var ⟨11, "hi"⟩) (.var ⟨9, "x"⟩)))
  ρ := [(⟨8, "twice"⟩, twice₈_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₉ : Int) (lo₁₀ : Int) (hi₁₁ : Int), arg0 = .int x₉ ∧ arg1 = .int lo₁₀ ∧ arg2 = .int hi₁₁ ∧ (lo₁₀ ≤ hi₁₁)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₉ : Int) (lo₁₀ : Int) (hi₁₁ : Int) (r₁₃ : Int), arg0 = .int x₉ ∧ arg1 = .int lo₁₀ ∧ arg2 = .int hi₁₁ ∧ res = .int r₁₃ ∧ ((lo₁₀ ≤ r₁₃) ∧ (r₁₃ ≤ hi₁₁))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₁₂_body : clamp₁₂_fn.BodyOk .none [clamp₁₂_fn] := by
  intro va0 va1 va2 μ ⟨x₉, lo₁₀, hi₁₁, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp₁₂_fn, twice₈_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁₂_correct : clamp₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁₂_fn]) (.cons .nil clamp₁₂_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₁₆_val : Value := .clos [] ⟨14, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨14, "x"⟩) (.var ⟨14, "x"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) [(⟨12, "clamp"⟩, clamp₁₂_fn.clos), (⟨8, "twice"⟩, twice₈_val)]

/-- `let twice_equiv x = ...`, with its contract. -/
def twice_equiv₁₈_fn : RecFun where
  name := ⟨18, "twice_equiv"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.binop .eq (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "x"⟩) (.var ⟨6, "x"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨14, "x"⟩ (.var ⟨6, "x"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨14, "x"⟩) (.var ⟨14, "x"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := [(⟨16, "twice"⟩, twice₁₆_val), (⟨12, "clamp"⟩, clamp₁₂_fn.clos), (⟨8, "twice"⟩, twice₈_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ (isSInt64 x₆)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (r₁₇ : Bool), arg0 = .int x₆ ∧ res = .bool r₁₇ ∧ (r₁₇ = true)
      | _, _, _, _ => False }

/-- The proof obligation of `twice_equiv`. If the proof fails, write one by hand. -/
theorem twice_equiv₁₈_body : twice_equiv₁₈_fn.BodyOk .none [twice_equiv₁₈_fn, clamp₁₂_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [twice_equiv₁₈_fn, twice₁₆_val, clamp₁₂_fn, twice₈_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice_equiv` meets its contract: every call of `twice_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_equiv₁₈_correct : twice_equiv₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_equiv₁₈_fn, clamp₁₂_fn]) (.cons (.cons .nil clamp₁₂_body) twice_equiv₁₈_body) (by simp)

/-- `let twice_requires_a_b x = ...`, with its contract. -/
def twice_requires_a_b₁₉_fn : RecFun where
  name := ⟨19, "twice_requires_a_b"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := .unit
  ρ := [(⟨18, "twice_equiv"⟩, twice_equiv₁₈_fn.clos), (⟨16, "twice"⟩, twice₁₆_val), (⟨12, "clamp"⟩, clamp₁₂_fn.clos), (⟨8, "twice"⟩, twice₈_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ (isSInt64 x₆)
      | _, _ => False
    post := fun
      | [arg0], _, _, _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `twice_requires_a_b`. If the proof fails, write one by hand. -/
theorem twice_requires_a_b₁₉_body : twice_requires_a_b₁₉_fn.BodyOk .none [twice_requires_a_b₁₉_fn, twice_equiv₁₈_fn, clamp₁₂_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [twice_requires_a_b₁₉_fn, twice_equiv₁₈_fn, twice₁₆_val, clamp₁₂_fn, twice₈_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice_requires_a_b` meets its contract: every call of `twice_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_requires_a_b₁₉_correct : twice_requires_a_b₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_requires_a_b₁₉_fn, twice_equiv₁₈_fn, clamp₁₂_fn]) (.cons (.cons (.cons .nil clamp₁₂_body) twice_equiv₁₈_body) twice_requires_a_b₁₉_body) (by simp)

/-- `let twice_requires_b_a x = ...`, with its contract. -/
def twice_requires_b_a₂₀_fn : RecFun where
  name := ⟨20, "twice_requires_b_a"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := .unit
  ρ := [(⟨19, "twice_requires_a_b"⟩, twice_requires_a_b₁₉_fn.clos), (⟨18, "twice_equiv"⟩, twice_equiv₁₈_fn.clos), (⟨16, "twice"⟩, twice₁₆_val), (⟨12, "clamp"⟩, clamp₁₂_fn.clos), (⟨8, "twice"⟩, twice₈_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ (isSInt64 x₆)
      | _, _ => False
    post := fun
      | [arg0], _, _, _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `twice_requires_b_a`. If the proof fails, write one by hand. -/
theorem twice_requires_b_a₂₀_body : twice_requires_b_a₂₀_fn.BodyOk .none [twice_requires_b_a₂₀_fn, twice_requires_a_b₁₉_fn, twice_equiv₁₈_fn, clamp₁₂_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [twice_requires_b_a₂₀_fn, twice_requires_a_b₁₉_fn, twice_equiv₁₈_fn, twice₁₆_val, clamp₁₂_fn, twice₈_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice_requires_b_a` meets its contract: every call of `twice_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_requires_b_a₂₀_correct : twice_requires_b_a₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_requires_b_a₂₀_fn, twice_requires_a_b₁₉_fn, twice_equiv₁₈_fn, clamp₁₂_fn]) (.cons (.cons (.cons (.cons .nil clamp₁₂_body) twice_equiv₁₈_body) twice_requires_a_b₁₉_body) twice_requires_b_a₂₀_body) (by simp)
