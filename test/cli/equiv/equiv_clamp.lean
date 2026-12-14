import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₁₁_fn : RecFun where
  name := ⟨11, "clamp"⟩
  recursive := false
  x := ⟨8, "x"⟩
  rest := [⟨9, "lo"⟩, ⟨10, "hi"⟩]
  body := (.ite (.binop .gt (.var ⟨8, "x"⟩) (.var ⟨10, "hi"⟩)) (.var ⟨10, "hi"⟩) (.ite (.binop .lt (.var ⟨8, "x"⟩) (.var ⟨9, "lo"⟩)) (.var ⟨9, "lo"⟩) (.var ⟨8, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (isSInt32 x₈) ∧ (isSInt32 lo₉) ∧ (isSInt32 hi₁₀) ∧ (lo₉ ≤ hi₁₀)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int) («%result₁₂» : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ res = .int «%result₁₂» ∧ (isSInt32 «%result₁₂»)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₁₁_body : clamp₁₁_fn.BodyOk .none [clamp₁₁_fn] := by
  intro va0 va1 va2 μ ⟨x₈, lo₉, hi₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁₁_correct : clamp₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁₁_fn]) (.cons .nil clamp₁₁_body) (by simp)

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₁₆_fn : RecFun where
  name := ⟨16, "clamp"⟩
  recursive := false
  x := ⟨13, "x"⟩
  rest := [⟨14, "lo"⟩, ⟨15, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨13, "x"⟩) (.var ⟨14, "lo"⟩)) (.var ⟨14, "lo"⟩) (.ite (.binop .gt (.var ⟨13, "x"⟩) (.var ⟨15, "hi"⟩)) (.var ⟨15, "hi"⟩) (.var ⟨13, "x"⟩)))
  ρ := [(⟨11, "clamp"⟩, clamp₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₁₃ : Int) (lo₁₄ : Int) (hi₁₅ : Int), arg0 = .int x₁₃ ∧ arg1 = .int lo₁₄ ∧ arg2 = .int hi₁₅ ∧ (lo₁₄ ≤ hi₁₅)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₁₃ : Int) (lo₁₄ : Int) (hi₁₅ : Int) (r₁₇ : Int), arg0 = .int x₁₃ ∧ arg1 = .int lo₁₄ ∧ arg2 = .int hi₁₅ ∧ res = .int r₁₇ ∧ ((lo₁₄ ≤ r₁₇) ∧ (r₁₇ ≤ hi₁₅))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₁₆_body : clamp₁₆_fn.BodyOk .none [clamp₁₆_fn, clamp₁₁_fn] := by
  intro va0 va1 va2 μ ⟨x₁₃, lo₁₄, hi₁₅, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp₁₆_fn, clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁₆_correct : clamp₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁₆_fn, clamp₁₁_fn]) (.cons (.cons .nil clamp₁₁_body) clamp₁₆_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₂₀_val : Value := .clos [] ⟨18, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨18, "x"⟩) (.var ⟨18, "x"⟩)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) [(⟨16, "clamp"⟩, clamp₁₆_fn.clos), (⟨11, "clamp"⟩, clamp₁₁_fn.clos)]

/-- `let clamp_equiv x lo hi = ...`, with its contract. -/
def clamp_equiv₂₂_fn : RecFun where
  name := ⟨22, "clamp_equiv"⟩
  recursive := false
  x := ⟨8, "x"⟩
  rest := [⟨9, "lo"⟩, ⟨10, "hi"⟩]
  body := (.binop .eq (.ite (.binop .gt (.var ⟨8, "x"⟩) (.var ⟨10, "hi"⟩)) (.var ⟨10, "hi"⟩) (.ite (.binop .lt (.var ⟨8, "x"⟩) (.var ⟨9, "lo"⟩)) (.var ⟨9, "lo"⟩) (.var ⟨8, "x"⟩))) (.letin ⟨13, "x"⟩ (.var ⟨8, "x"⟩) (.letin ⟨14, "lo"⟩ (.var ⟨9, "lo"⟩) (.letin ⟨15, "hi"⟩ (.var ⟨10, "hi"⟩) (.ite (.binop .lt (.var ⟨13, "x"⟩) (.var ⟨14, "lo"⟩)) (.var ⟨14, "lo"⟩) (.ite (.binop .gt (.var ⟨13, "x"⟩) (.var ⟨15, "hi"⟩)) (.var ⟨15, "hi"⟩) (.var ⟨13, "x"⟩)))))))
  ρ := [(⟨20, "twice"⟩, twice₂₀_val), (⟨16, "clamp"⟩, clamp₁₆_fn.clos), (⟨11, "clamp"⟩, clamp₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (isSInt32 x₈) ∧ (isSInt32 lo₉) ∧ (isSInt32 hi₁₀) ∧ (lo₉ ≤ hi₁₀)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int) (r₂₁ : Bool), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ res = .bool r₂₁ ∧ (r₂₁ = true)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_equiv`. If the proof fails, write one by hand. -/
theorem clamp_equiv₂₂_body : clamp_equiv₂₂_fn.BodyOk .none [clamp_equiv₂₂_fn, clamp₁₆_fn, clamp₁₁_fn] := by
  intro va0 va1 va2 μ ⟨x₈, lo₉, hi₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_equiv₂₂_fn, twice₂₀_val, clamp₁₆_fn, clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_equiv` meets its contract: every call of `clamp_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_equiv₂₂_correct : clamp_equiv₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_equiv₂₂_fn, clamp₁₆_fn, clamp₁₁_fn]) (.cons (.cons (.cons .nil clamp₁₁_body) clamp₁₆_body) clamp_equiv₂₂_body) (by simp)

/-- `let clamp_requires_a_b x lo hi = ...`, with its contract. -/
def clamp_requires_a_b₂₃_fn : RecFun where
  name := ⟨23, "clamp_requires_a_b"⟩
  recursive := false
  x := ⟨8, "x"⟩
  rest := [⟨9, "lo"⟩, ⟨10, "hi"⟩]
  body := .unit
  ρ := [(⟨22, "clamp_equiv"⟩, clamp_equiv₂₂_fn.clos), (⟨20, "twice"⟩, twice₂₀_val), (⟨16, "clamp"⟩, clamp₁₆_fn.clos), (⟨11, "clamp"⟩, clamp₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (isSInt32 x₈) ∧ (isSInt32 lo₉) ∧ (isSInt32 hi₁₀) ∧ (lo₉ ≤ hi₁₀)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (lo₉ ≤ hi₁₀)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_a_b`. If the proof fails, write one by hand. -/
theorem clamp_requires_a_b₂₃_body : clamp_requires_a_b₂₃_fn.BodyOk .none [clamp_requires_a_b₂₃_fn, clamp_equiv₂₂_fn, clamp₁₆_fn, clamp₁₁_fn] := by
  intro va0 va1 va2 μ ⟨x₈, lo₉, hi₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_a_b₂₃_fn, clamp_equiv₂₂_fn, twice₂₀_val, clamp₁₆_fn, clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_a_b` meets its contract: every call of `clamp_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_a_b₂₃_correct : clamp_requires_a_b₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_a_b₂₃_fn, clamp_equiv₂₂_fn, clamp₁₆_fn, clamp₁₁_fn]) (.cons (.cons (.cons (.cons .nil clamp₁₁_body) clamp₁₆_body) clamp_equiv₂₂_body) clamp_requires_a_b₂₃_body) (by simp)

/-- `let clamp_requires_b_a x lo hi = ...`, with its contract. -/
def clamp_requires_b_a₂₄_fn : RecFun where
  name := ⟨24, "clamp_requires_b_a"⟩
  recursive := false
  x := ⟨8, "x"⟩
  rest := [⟨9, "lo"⟩, ⟨10, "hi"⟩]
  body := .unit
  ρ := [(⟨23, "clamp_requires_a_b"⟩, clamp_requires_a_b₂₃_fn.clos), (⟨22, "clamp_equiv"⟩, clamp_equiv₂₂_fn.clos), (⟨20, "twice"⟩, twice₂₀_val), (⟨16, "clamp"⟩, clamp₁₆_fn.clos), (⟨11, "clamp"⟩, clamp₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (isSInt32 x₈) ∧ (isSInt32 lo₉) ∧ (isSInt32 hi₁₀) ∧ (lo₉ ≤ hi₁₀)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (lo₉ ≤ hi₁₀)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_b_a`. If the proof fails, write one by hand. -/
theorem clamp_requires_b_a₂₄_body : clamp_requires_b_a₂₄_fn.BodyOk .none [clamp_requires_b_a₂₄_fn, clamp_requires_a_b₂₃_fn, clamp_equiv₂₂_fn, clamp₁₆_fn, clamp₁₁_fn] := by
  intro va0 va1 va2 μ ⟨x₈, lo₉, hi₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_b_a₂₄_fn, clamp_requires_a_b₂₃_fn, clamp_equiv₂₂_fn, twice₂₀_val, clamp₁₆_fn, clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_b_a` meets its contract: every call of `clamp_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_b_a₂₄_correct : clamp_requires_b_a₂₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_b_a₂₄_fn, clamp_requires_a_b₂₃_fn, clamp_equiv₂₂_fn, clamp₁₆_fn, clamp₁₁_fn]) (.cons (.cons (.cons (.cons (.cons .nil clamp₁₁_body) clamp₁₆_body) clamp_equiv₂₂_body) clamp_requires_a_b₂₃_body) clamp_requires_b_a₂₄_body) (by simp)
