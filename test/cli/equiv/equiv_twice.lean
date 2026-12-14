import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `twice`, which has no contract. -/
def twice₁₀_val : Value := .clos [] ⟨8, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) []

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₁₄_fn : RecFun where
  name := ⟨14, "clamp"⟩
  recursive := false
  x := ⟨11, "x"⟩
  rest := [⟨12, "lo"⟩, ⟨13, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨11, "x"⟩) (.var ⟨12, "lo"⟩)) (.var ⟨12, "lo"⟩) (.ite (.binop .gt (.var ⟨11, "x"⟩) (.var ⟨13, "hi"⟩)) (.var ⟨13, "hi"⟩) (.var ⟨11, "x"⟩)))
  ρ := [(⟨10, "twice"⟩, twice₁₀_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₁₁ : Int) (lo₁₂ : Int) (hi₁₃ : Int), arg0 = .int x₁₁ ∧ arg1 = .int lo₁₂ ∧ arg2 = .int hi₁₃ ∧ (lo₁₂ ≤ hi₁₃)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₁₁ : Int) (lo₁₂ : Int) (hi₁₃ : Int) (r₁₅ : Int), arg0 = .int x₁₁ ∧ arg1 = .int lo₁₂ ∧ arg2 = .int hi₁₃ ∧ res = .int r₁₅ ∧ ((lo₁₂ ≤ r₁₅) ∧ (r₁₅ ≤ hi₁₃))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₁₄_body : clamp₁₄_fn.BodyOk .none [clamp₁₄_fn] := by
  intro va0 va1 va2 μ ⟨x₁₁, lo₁₂, hi₁₃, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp₁₄_fn, twice₁₀_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁₄_correct : clamp₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁₄_fn]) (.cons .nil clamp₁₄_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₁₈_val : Value := .clos [] ⟨16, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨16, "x"⟩) (.var ⟨16, "x"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) [(⟨14, "clamp"⟩, clamp₁₄_fn.clos), (⟨10, "twice"⟩, twice₁₀_val)]

/-- `let twice_equiv x = ...`, with its contract. -/
def twice_equiv₂₀_fn : RecFun where
  name := ⟨20, "twice_equiv"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.binop .eq (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨16, "x"⟩ (.var ⟨8, "x"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨16, "x"⟩) (.var ⟨16, "x"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := [(⟨18, "twice"⟩, twice₁₈_val), (⟨14, "clamp"⟩, clamp₁₄_fn.clos), (⟨10, "twice"⟩, twice₁₀_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (isSInt64 x₈)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (r₁₉ : Bool), arg0 = .int x₈ ∧ res = .bool r₁₉ ∧ (r₁₉ = true)
      | _, _, _, _ => False }

/-- The proof obligation of `twice_equiv`. If the proof fails, write one by hand. -/
theorem twice_equiv₂₀_body : twice_equiv₂₀_fn.BodyOk .none [twice_equiv₂₀_fn, clamp₁₄_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [twice_equiv₂₀_fn, twice₁₈_val, clamp₁₄_fn, twice₁₀_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice_equiv` meets its contract: every call of `twice_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_equiv₂₀_correct : twice_equiv₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_equiv₂₀_fn, clamp₁₄_fn]) (.cons (.cons .nil clamp₁₄_body) twice_equiv₂₀_body) (by simp)

/-- `let twice_requires_a_b x = ...`, with its contract. -/
def twice_requires_a_b₂₁_fn : RecFun where
  name := ⟨21, "twice_requires_a_b"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := .unit
  ρ := [(⟨20, "twice_equiv"⟩, twice_equiv₂₀_fn.clos), (⟨18, "twice"⟩, twice₁₈_val), (⟨14, "clamp"⟩, clamp₁₄_fn.clos), (⟨10, "twice"⟩, twice₁₀_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (isSInt64 x₈)
      | _, _ => False
    post := fun
      | [arg0], _, _, _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `twice_requires_a_b`. If the proof fails, write one by hand. -/
theorem twice_requires_a_b₂₁_body : twice_requires_a_b₂₁_fn.BodyOk .none [twice_requires_a_b₂₁_fn, twice_equiv₂₀_fn, clamp₁₄_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [twice_requires_a_b₂₁_fn, twice_equiv₂₀_fn, twice₁₈_val, clamp₁₄_fn, twice₁₀_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice_requires_a_b` meets its contract: every call of `twice_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_requires_a_b₂₁_correct : twice_requires_a_b₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_requires_a_b₂₁_fn, twice_equiv₂₀_fn, clamp₁₄_fn]) (.cons (.cons (.cons .nil clamp₁₄_body) twice_equiv₂₀_body) twice_requires_a_b₂₁_body) (by simp)

/-- `let twice_requires_b_a x = ...`, with its contract. -/
def twice_requires_b_a₂₂_fn : RecFun where
  name := ⟨22, "twice_requires_b_a"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := .unit
  ρ := [(⟨21, "twice_requires_a_b"⟩, twice_requires_a_b₂₁_fn.clos), (⟨20, "twice_equiv"⟩, twice_equiv₂₀_fn.clos), (⟨18, "twice"⟩, twice₁₈_val), (⟨14, "clamp"⟩, clamp₁₄_fn.clos), (⟨10, "twice"⟩, twice₁₀_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (isSInt64 x₈)
      | _, _ => False
    post := fun
      | [arg0], _, _, _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `twice_requires_b_a`. If the proof fails, write one by hand. -/
theorem twice_requires_b_a₂₂_body : twice_requires_b_a₂₂_fn.BodyOk .none [twice_requires_b_a₂₂_fn, twice_requires_a_b₂₁_fn, twice_equiv₂₀_fn, clamp₁₄_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [twice_requires_b_a₂₂_fn, twice_requires_a_b₂₁_fn, twice_equiv₂₀_fn, twice₁₈_val, clamp₁₄_fn, twice₁₀_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice_requires_b_a` meets its contract: every call of `twice_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice_requires_b_a₂₂_correct : twice_requires_b_a₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice_requires_b_a₂₂_fn, twice_requires_a_b₂₁_fn, twice_equiv₂₀_fn, clamp₁₄_fn]) (.cons (.cons (.cons (.cons .nil clamp₁₄_body) twice_equiv₂₀_body) twice_requires_a_b₂₁_body) twice_requires_b_a₂₂_body) (by simp)
