import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `clamp`, which has no contract. -/
def clamp₁₁_val : Value := .clos [] ⟨8, "x"⟩ (.lam ⟨9, "lo"⟩ (.lam ⟨10, "hi"⟩ (.ite (.binop .gt (.var ⟨8, "x"⟩) (.var ⟨10, "hi"⟩)) (.var ⟨10, "hi"⟩) (.ite (.binop .lt (.var ⟨8, "x"⟩) (.var ⟨9, "lo"⟩)) (.var ⟨9, "lo"⟩) (.var ⟨8, "x"⟩))))) []

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₁₅_fn : RecFun where
  name := ⟨15, "clamp"⟩
  recursive := false
  x := ⟨12, "x"⟩
  rest := [⟨13, "lo"⟩, ⟨14, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨12, "x"⟩) (.var ⟨13, "lo"⟩)) (.var ⟨13, "lo"⟩) (.ite (.binop .gt (.var ⟨12, "x"⟩) (.var ⟨14, "hi"⟩)) (.var ⟨14, "hi"⟩) (.var ⟨12, "x"⟩)))
  ρ := [(⟨11, "clamp"⟩, clamp₁₁_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₁₂ : Int) (lo₁₃ : Int) (hi₁₄ : Int), arg0 = .int x₁₂ ∧ arg1 = .int lo₁₃ ∧ arg2 = .int hi₁₄ ∧ (lo₁₃ ≤ hi₁₄)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₁₂ : Int) (lo₁₃ : Int) (hi₁₄ : Int) (r₁₆ : Int), arg0 = .int x₁₂ ∧ arg1 = .int lo₁₃ ∧ arg2 = .int hi₁₄ ∧ res = .int r₁₆ ∧ ((lo₁₃ ≤ r₁₆) ∧ (r₁₆ ≤ hi₁₄))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₁₅_body : clamp₁₅_fn.BodyOk .none [clamp₁₅_fn] := by
  intro va0 va1 va2 μ ⟨x₁₂, lo₁₃, hi₁₄, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp₁₅_fn, clamp₁₁_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁₅_correct : clamp₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁₅_fn]) (.cons .nil clamp₁₅_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₁₉_val : Value := .clos [] ⟨17, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨17, "x"⟩) (.var ⟨17, "x"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) [(⟨15, "clamp"⟩, clamp₁₅_fn.clos), (⟨11, "clamp"⟩, clamp₁₁_val)]

/-- `let clamp_equiv x lo hi = ...`, with its contract. -/
def clamp_equiv₂₁_fn : RecFun where
  name := ⟨21, "clamp_equiv"⟩
  recursive := false
  x := ⟨8, "x"⟩
  rest := [⟨9, "lo"⟩, ⟨10, "hi"⟩]
  body := (.binop .eq (.ite (.binop .gt (.var ⟨8, "x"⟩) (.var ⟨10, "hi"⟩)) (.var ⟨10, "hi"⟩) (.ite (.binop .lt (.var ⟨8, "x"⟩) (.var ⟨9, "lo"⟩)) (.var ⟨9, "lo"⟩) (.var ⟨8, "x"⟩))) (.letin ⟨12, "x"⟩ (.var ⟨8, "x"⟩) (.letin ⟨13, "lo"⟩ (.var ⟨9, "lo"⟩) (.letin ⟨14, "hi"⟩ (.var ⟨10, "hi"⟩) (.ite (.binop .lt (.var ⟨12, "x"⟩) (.var ⟨13, "lo"⟩)) (.var ⟨13, "lo"⟩) (.ite (.binop .gt (.var ⟨12, "x"⟩) (.var ⟨14, "hi"⟩)) (.var ⟨14, "hi"⟩) (.var ⟨12, "x"⟩)))))))
  ρ := [(⟨19, "twice"⟩, twice₁₉_val), (⟨15, "clamp"⟩, clamp₁₅_fn.clos), (⟨11, "clamp"⟩, clamp₁₁_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (isSInt32 x₈) ∧ (isSInt32 lo₉) ∧ (isSInt32 hi₁₀)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int) (r₂₀ : Bool), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ res = .bool r₂₀ ∧ (r₂₀ = true)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_equiv`. If the proof fails, write one by hand. -/
theorem clamp_equiv₂₁_body : clamp_equiv₂₁_fn.BodyOk .none [clamp_equiv₂₁_fn, clamp₁₅_fn] := by
  intro va0 va1 va2 μ ⟨x₈, lo₉, hi₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_equiv₂₁_fn, twice₁₉_val, clamp₁₅_fn, clamp₁₁_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_equiv` meets its contract: every call of `clamp_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_equiv₂₁_correct : clamp_equiv₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_equiv₂₁_fn, clamp₁₅_fn]) (.cons (.cons .nil clamp₁₅_body) clamp_equiv₂₁_body) (by simp)

/-- `let clamp_requires_a_b x lo hi = ...`, with its contract. -/
def clamp_requires_a_b₂₂_fn : RecFun where
  name := ⟨22, "clamp_requires_a_b"⟩
  recursive := false
  x := ⟨8, "x"⟩
  rest := [⟨9, "lo"⟩, ⟨10, "hi"⟩]
  body := .unit
  ρ := [(⟨21, "clamp_equiv"⟩, clamp_equiv₂₁_fn.clos), (⟨19, "twice"⟩, twice₁₉_val), (⟨15, "clamp"⟩, clamp₁₅_fn.clos), (⟨11, "clamp"⟩, clamp₁₁_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (isSInt32 x₈) ∧ (isSInt32 lo₉) ∧ (isSInt32 hi₁₀)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (lo₉ ≤ hi₁₀)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_a_b`. If the proof fails, write one by hand. -/
theorem clamp_requires_a_b₂₂_body : clamp_requires_a_b₂₂_fn.BodyOk .none [clamp_requires_a_b₂₂_fn, clamp_equiv₂₁_fn, clamp₁₅_fn] := by
  intro va0 va1 va2 μ ⟨x₈, lo₉, hi₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_a_b₂₂_fn, clamp_equiv₂₁_fn, twice₁₉_val, clamp₁₅_fn, clamp₁₁_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_a_b` meets its contract: every call of `clamp_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_a_b₂₂_correct : clamp_requires_a_b₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_a_b₂₂_fn, clamp_equiv₂₁_fn, clamp₁₅_fn]) (.cons (.cons (.cons .nil clamp₁₅_body) clamp_equiv₂₁_body) clamp_requires_a_b₂₂_body) (by simp)

/-- `let clamp_requires_b_a x lo hi = ...`, with its contract. -/
def clamp_requires_b_a₂₃_fn : RecFun where
  name := ⟨23, "clamp_requires_b_a"⟩
  recursive := false
  x := ⟨8, "x"⟩
  rest := [⟨9, "lo"⟩, ⟨10, "hi"⟩]
  body := .unit
  ρ := [(⟨22, "clamp_requires_a_b"⟩, clamp_requires_a_b₂₂_fn.clos), (⟨21, "clamp_equiv"⟩, clamp_equiv₂₁_fn.clos), (⟨19, "twice"⟩, twice₁₉_val), (⟨15, "clamp"⟩, clamp₁₅_fn.clos), (⟨11, "clamp"⟩, clamp₁₁_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (isSInt32 x₈) ∧ (isSInt32 lo₉) ∧ (isSInt32 hi₁₀) ∧ (lo₉ ≤ hi₁₀)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_b_a`. If the proof fails, write one by hand. -/
theorem clamp_requires_b_a₂₃_body : clamp_requires_b_a₂₃_fn.BodyOk .none [clamp_requires_b_a₂₃_fn, clamp_requires_a_b₂₂_fn, clamp_equiv₂₁_fn, clamp₁₅_fn] := by
  intro va0 va1 va2 μ ⟨x₈, lo₉, hi₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_b_a₂₃_fn, clamp_requires_a_b₂₂_fn, clamp_equiv₂₁_fn, twice₁₉_val, clamp₁₅_fn, clamp₁₁_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_b_a` meets its contract: every call of `clamp_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_b_a₂₃_correct : clamp_requires_b_a₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_b_a₂₃_fn, clamp_requires_a_b₂₂_fn, clamp_equiv₂₁_fn, clamp₁₅_fn]) (.cons (.cons (.cons (.cons .nil clamp₁₅_body) clamp_equiv₂₁_body) clamp_requires_a_b₂₂_body) clamp_requires_b_a₂₃_body) (by simp)
