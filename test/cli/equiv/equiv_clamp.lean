import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₁₀_fn : RecFun where
  name := ⟨10, "clamp"⟩
  recursive := false
  x := ⟨7, "x"⟩
  rest := [⟨8, "lo"⟩, ⟨9, "hi"⟩]
  body := (.ite (.binop .gt (.var ⟨7, "x"⟩) (.var ⟨9, "hi"⟩)) (.var ⟨9, "hi"⟩) (.ite (.binop .lt (.var ⟨7, "x"⟩) (.var ⟨8, "lo"⟩)) (.var ⟨8, "lo"⟩) (.var ⟨7, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₇ : Int) (lo₈ : Int) (hi₉ : Int), arg0 = .int x₇ ∧ arg1 = .int lo₈ ∧ arg2 = .int hi₉ ∧ (isSInt32 x₇) ∧ (isSInt32 lo₈) ∧ (isSInt32 hi₉) ∧ (lo₈ ≤ hi₉)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₇ : Int) (lo₈ : Int) (hi₉ : Int) («%result₁₁» : Int), arg0 = .int x₇ ∧ arg1 = .int lo₈ ∧ arg2 = .int hi₉ ∧ res = .int «%result₁₁» ∧ (isSInt32 «%result₁₁»)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₁₀_body : clamp₁₀_fn.BodyOk .none [clamp₁₀_fn] := by
  intro va0 va1 va2 μ ⟨x₇, lo₈, hi₉, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁₀_correct : clamp₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁₀_fn]) (.cons .nil clamp₁₀_body) (by simp)

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₁₅_fn : RecFun where
  name := ⟨15, "clamp"⟩
  recursive := false
  x := ⟨12, "x"⟩
  rest := [⟨13, "lo"⟩, ⟨14, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨12, "x"⟩) (.var ⟨13, "lo"⟩)) (.var ⟨13, "lo"⟩) (.ite (.binop .gt (.var ⟨12, "x"⟩) (.var ⟨14, "hi"⟩)) (.var ⟨14, "hi"⟩) (.var ⟨12, "x"⟩)))
  ρ := [(⟨10, "clamp"⟩, clamp₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₁₂ : Int) (lo₁₃ : Int) (hi₁₄ : Int), arg0 = .int x₁₂ ∧ arg1 = .int lo₁₃ ∧ arg2 = .int hi₁₄ ∧ (lo₁₃ ≤ hi₁₄)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₁₂ : Int) (lo₁₃ : Int) (hi₁₄ : Int) (r₁₆ : Int), arg0 = .int x₁₂ ∧ arg1 = .int lo₁₃ ∧ arg2 = .int hi₁₄ ∧ res = .int r₁₆ ∧ ((lo₁₃ ≤ r₁₆) ∧ (r₁₆ ≤ hi₁₄))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₁₅_body : clamp₁₅_fn.BodyOk .none [clamp₁₅_fn, clamp₁₀_fn] := by
  intro va0 va1 va2 μ ⟨x₁₂, lo₁₃, hi₁₄, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp₁₅_fn, clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁₅_correct : clamp₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁₅_fn, clamp₁₀_fn]) (.cons (.cons .nil clamp₁₀_body) clamp₁₅_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₁₉_val : Value := .clos [] ⟨17, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨17, "x"⟩) (.var ⟨17, "x"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) [(⟨15, "clamp"⟩, clamp₁₅_fn.clos), (⟨10, "clamp"⟩, clamp₁₀_fn.clos)]

/-- `let clamp_equiv x lo hi = ...`, with its contract. -/
def clamp_equiv₂₁_fn : RecFun where
  name := ⟨21, "clamp_equiv"⟩
  recursive := false
  x := ⟨7, "x"⟩
  rest := [⟨8, "lo"⟩, ⟨9, "hi"⟩]
  body := (.binop .eq (.ite (.binop .gt (.var ⟨7, "x"⟩) (.var ⟨9, "hi"⟩)) (.var ⟨9, "hi"⟩) (.ite (.binop .lt (.var ⟨7, "x"⟩) (.var ⟨8, "lo"⟩)) (.var ⟨8, "lo"⟩) (.var ⟨7, "x"⟩))) (.letin ⟨12, "x"⟩ (.var ⟨7, "x"⟩) (.letin ⟨13, "lo"⟩ (.var ⟨8, "lo"⟩) (.letin ⟨14, "hi"⟩ (.var ⟨9, "hi"⟩) (.ite (.binop .lt (.var ⟨12, "x"⟩) (.var ⟨13, "lo"⟩)) (.var ⟨13, "lo"⟩) (.ite (.binop .gt (.var ⟨12, "x"⟩) (.var ⟨14, "hi"⟩)) (.var ⟨14, "hi"⟩) (.var ⟨12, "x"⟩)))))))
  ρ := [(⟨19, "twice"⟩, twice₁₉_val), (⟨15, "clamp"⟩, clamp₁₅_fn.clos), (⟨10, "clamp"⟩, clamp₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₇ : Int) (lo₈ : Int) (hi₉ : Int), arg0 = .int x₇ ∧ arg1 = .int lo₈ ∧ arg2 = .int hi₉ ∧ (isSInt32 x₇) ∧ (isSInt32 lo₈) ∧ (isSInt32 hi₉) ∧ (lo₈ ≤ hi₉)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₇ : Int) (lo₈ : Int) (hi₉ : Int) (r₂₀ : Bool), arg0 = .int x₇ ∧ arg1 = .int lo₈ ∧ arg2 = .int hi₉ ∧ res = .bool r₂₀ ∧ (r₂₀ = true)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_equiv`. If the proof fails, write one by hand. -/
theorem clamp_equiv₂₁_body : clamp_equiv₂₁_fn.BodyOk .none [clamp_equiv₂₁_fn, clamp₁₅_fn, clamp₁₀_fn] := by
  intro va0 va1 va2 μ ⟨x₇, lo₈, hi₉, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_equiv₂₁_fn, twice₁₉_val, clamp₁₅_fn, clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_equiv` meets its contract: every call of `clamp_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_equiv₂₁_correct : clamp_equiv₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_equiv₂₁_fn, clamp₁₅_fn, clamp₁₀_fn]) (.cons (.cons (.cons .nil clamp₁₀_body) clamp₁₅_body) clamp_equiv₂₁_body) (by simp)

/-- `let clamp_requires_a_b x lo hi = ...`, with its contract. -/
def clamp_requires_a_b₂₂_fn : RecFun where
  name := ⟨22, "clamp_requires_a_b"⟩
  recursive := false
  x := ⟨7, "x"⟩
  rest := [⟨8, "lo"⟩, ⟨9, "hi"⟩]
  body := .unit
  ρ := [(⟨21, "clamp_equiv"⟩, clamp_equiv₂₁_fn.clos), (⟨19, "twice"⟩, twice₁₉_val), (⟨15, "clamp"⟩, clamp₁₅_fn.clos), (⟨10, "clamp"⟩, clamp₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₇ : Int) (lo₈ : Int) (hi₉ : Int), arg0 = .int x₇ ∧ arg1 = .int lo₈ ∧ arg2 = .int hi₉ ∧ (isSInt32 x₇) ∧ (isSInt32 lo₈) ∧ (isSInt32 hi₉) ∧ (lo₈ ≤ hi₉)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₇ : Int) (lo₈ : Int) (hi₉ : Int), arg0 = .int x₇ ∧ arg1 = .int lo₈ ∧ arg2 = .int hi₉ ∧ (lo₈ ≤ hi₉)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_a_b`. If the proof fails, write one by hand. -/
theorem clamp_requires_a_b₂₂_body : clamp_requires_a_b₂₂_fn.BodyOk .none [clamp_requires_a_b₂₂_fn, clamp_equiv₂₁_fn, clamp₁₅_fn, clamp₁₀_fn] := by
  intro va0 va1 va2 μ ⟨x₇, lo₈, hi₉, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_a_b₂₂_fn, clamp_equiv₂₁_fn, twice₁₉_val, clamp₁₅_fn, clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_a_b` meets its contract: every call of `clamp_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_a_b₂₂_correct : clamp_requires_a_b₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_a_b₂₂_fn, clamp_equiv₂₁_fn, clamp₁₅_fn, clamp₁₀_fn]) (.cons (.cons (.cons (.cons .nil clamp₁₀_body) clamp₁₅_body) clamp_equiv₂₁_body) clamp_requires_a_b₂₂_body) (by simp)

/-- `let clamp_requires_b_a x lo hi = ...`, with its contract. -/
def clamp_requires_b_a₂₃_fn : RecFun where
  name := ⟨23, "clamp_requires_b_a"⟩
  recursive := false
  x := ⟨7, "x"⟩
  rest := [⟨8, "lo"⟩, ⟨9, "hi"⟩]
  body := .unit
  ρ := [(⟨22, "clamp_requires_a_b"⟩, clamp_requires_a_b₂₂_fn.clos), (⟨21, "clamp_equiv"⟩, clamp_equiv₂₁_fn.clos), (⟨19, "twice"⟩, twice₁₉_val), (⟨15, "clamp"⟩, clamp₁₅_fn.clos), (⟨10, "clamp"⟩, clamp₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₇ : Int) (lo₈ : Int) (hi₉ : Int), arg0 = .int x₇ ∧ arg1 = .int lo₈ ∧ arg2 = .int hi₉ ∧ (isSInt32 x₇) ∧ (isSInt32 lo₈) ∧ (isSInt32 hi₉) ∧ (lo₈ ≤ hi₉)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₇ : Int) (lo₈ : Int) (hi₉ : Int), arg0 = .int x₇ ∧ arg1 = .int lo₈ ∧ arg2 = .int hi₉ ∧ (lo₈ ≤ hi₉)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_b_a`. If the proof fails, write one by hand. -/
theorem clamp_requires_b_a₂₃_body : clamp_requires_b_a₂₃_fn.BodyOk .none [clamp_requires_b_a₂₃_fn, clamp_requires_a_b₂₂_fn, clamp_equiv₂₁_fn, clamp₁₅_fn, clamp₁₀_fn] := by
  intro va0 va1 va2 μ ⟨x₇, lo₈, hi₉, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_b_a₂₃_fn, clamp_requires_a_b₂₂_fn, clamp_equiv₂₁_fn, twice₁₉_val, clamp₁₅_fn, clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_b_a` meets its contract: every call of `clamp_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_b_a₂₃_correct : clamp_requires_b_a₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_b_a₂₃_fn, clamp_requires_a_b₂₂_fn, clamp_equiv₂₁_fn, clamp₁₅_fn, clamp₁₀_fn]) (.cons (.cons (.cons (.cons (.cons .nil clamp₁₀_body) clamp₁₅_body) clamp_equiv₂₁_body) clamp_requires_a_b₂₂_body) clamp_requires_b_a₂₃_body) (by simp)
