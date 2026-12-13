import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₉_fn : RecFun where
  name := ⟨9, "clamp"⟩
  recursive := false
  x := ⟨6, "x"⟩
  rest := [⟨7, "lo"⟩, ⟨8, "hi"⟩]
  body := (.ite (.binop .gt (.var ⟨6, "x"⟩) (.var ⟨8, "hi"⟩)) (.var ⟨8, "hi"⟩) (.ite (.binop .lt (.var ⟨6, "x"⟩) (.var ⟨7, "lo"⟩)) (.var ⟨7, "lo"⟩) (.var ⟨6, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ (isSInt32 x₆) ∧ (isSInt32 lo₇) ∧ (isSInt32 hi₈) ∧ (lo₇ ≤ hi₈)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int) («%result₁₀» : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ res = .int «%result₁₀» ∧ (isSInt32 «%result₁₀»)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₉_body : clamp₉_fn.BodyOk .none [clamp₉_fn] := by
  intro va0 va1 va2 μ ⟨x₆, lo₇, hi₈, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₉_correct : clamp₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₉_fn]) (.cons .nil clamp₉_body) (by simp)

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₁₄_fn : RecFun where
  name := ⟨14, "clamp"⟩
  recursive := false
  x := ⟨11, "x"⟩
  rest := [⟨12, "lo"⟩, ⟨13, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨11, "x"⟩) (.var ⟨12, "lo"⟩)) (.var ⟨12, "lo"⟩) (.ite (.binop .gt (.var ⟨11, "x"⟩) (.var ⟨13, "hi"⟩)) (.var ⟨13, "hi"⟩) (.var ⟨11, "x"⟩)))
  ρ := [(⟨9, "clamp"⟩, clamp₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₁₁ : Int) (lo₁₂ : Int) (hi₁₃ : Int), arg0 = .int x₁₁ ∧ arg1 = .int lo₁₂ ∧ arg2 = .int hi₁₃ ∧ (lo₁₂ ≤ hi₁₃)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₁₁ : Int) (lo₁₂ : Int) (hi₁₃ : Int) (r₁₅ : Int), arg0 = .int x₁₁ ∧ arg1 = .int lo₁₂ ∧ arg2 = .int hi₁₃ ∧ res = .int r₁₅ ∧ ((lo₁₂ ≤ r₁₅) ∧ (r₁₅ ≤ hi₁₃))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₁₄_body : clamp₁₄_fn.BodyOk .none [clamp₁₄_fn, clamp₉_fn] := by
  intro va0 va1 va2 μ ⟨x₁₁, lo₁₂, hi₁₃, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp₁₄_fn, clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁₄_correct : clamp₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁₄_fn, clamp₉_fn]) (.cons (.cons .nil clamp₉_body) clamp₁₄_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₁₈_val : Value := .clos [] ⟨16, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨16, "x"⟩) (.var ⟨16, "x"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) [(⟨14, "clamp"⟩, clamp₁₄_fn.clos), (⟨9, "clamp"⟩, clamp₉_fn.clos)]

/-- `let clamp_equiv x lo hi = ...`, with its contract. -/
def clamp_equiv₂₀_fn : RecFun where
  name := ⟨20, "clamp_equiv"⟩
  recursive := false
  x := ⟨6, "x"⟩
  rest := [⟨7, "lo"⟩, ⟨8, "hi"⟩]
  body := (.binop .eq (.ite (.binop .gt (.var ⟨6, "x"⟩) (.var ⟨8, "hi"⟩)) (.var ⟨8, "hi"⟩) (.ite (.binop .lt (.var ⟨6, "x"⟩) (.var ⟨7, "lo"⟩)) (.var ⟨7, "lo"⟩) (.var ⟨6, "x"⟩))) (.letin ⟨11, "x"⟩ (.var ⟨6, "x"⟩) (.letin ⟨12, "lo"⟩ (.var ⟨7, "lo"⟩) (.letin ⟨13, "hi"⟩ (.var ⟨8, "hi"⟩) (.ite (.binop .lt (.var ⟨11, "x"⟩) (.var ⟨12, "lo"⟩)) (.var ⟨12, "lo"⟩) (.ite (.binop .gt (.var ⟨11, "x"⟩) (.var ⟨13, "hi"⟩)) (.var ⟨13, "hi"⟩) (.var ⟨11, "x"⟩)))))))
  ρ := [(⟨18, "twice"⟩, twice₁₈_val), (⟨14, "clamp"⟩, clamp₁₄_fn.clos), (⟨9, "clamp"⟩, clamp₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ (isSInt32 x₆) ∧ (isSInt32 lo₇) ∧ (isSInt32 hi₈) ∧ (lo₇ ≤ hi₈)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int) (r₁₉ : Bool), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ res = .bool r₁₉ ∧ (r₁₉ = true)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_equiv`. If the proof fails, write one by hand. -/
theorem clamp_equiv₂₀_body : clamp_equiv₂₀_fn.BodyOk .none [clamp_equiv₂₀_fn, clamp₁₄_fn, clamp₉_fn] := by
  intro va0 va1 va2 μ ⟨x₆, lo₇, hi₈, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_equiv₂₀_fn, twice₁₈_val, clamp₁₄_fn, clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_equiv` meets its contract: every call of `clamp_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_equiv₂₀_correct : clamp_equiv₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_equiv₂₀_fn, clamp₁₄_fn, clamp₉_fn]) (.cons (.cons (.cons .nil clamp₉_body) clamp₁₄_body) clamp_equiv₂₀_body) (by simp)

/-- `let clamp_requires_a_b x lo hi = ...`, with its contract. -/
def clamp_requires_a_b₂₁_fn : RecFun where
  name := ⟨21, "clamp_requires_a_b"⟩
  recursive := false
  x := ⟨6, "x"⟩
  rest := [⟨7, "lo"⟩, ⟨8, "hi"⟩]
  body := .unit
  ρ := [(⟨20, "clamp_equiv"⟩, clamp_equiv₂₀_fn.clos), (⟨18, "twice"⟩, twice₁₈_val), (⟨14, "clamp"⟩, clamp₁₄_fn.clos), (⟨9, "clamp"⟩, clamp₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ (isSInt32 x₆) ∧ (isSInt32 lo₇) ∧ (isSInt32 hi₈) ∧ (lo₇ ≤ hi₈)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ (lo₇ ≤ hi₈)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_a_b`. If the proof fails, write one by hand. -/
theorem clamp_requires_a_b₂₁_body : clamp_requires_a_b₂₁_fn.BodyOk .none [clamp_requires_a_b₂₁_fn, clamp_equiv₂₀_fn, clamp₁₄_fn, clamp₉_fn] := by
  intro va0 va1 va2 μ ⟨x₆, lo₇, hi₈, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_a_b₂₁_fn, clamp_equiv₂₀_fn, twice₁₈_val, clamp₁₄_fn, clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_a_b` meets its contract: every call of `clamp_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_a_b₂₁_correct : clamp_requires_a_b₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_a_b₂₁_fn, clamp_equiv₂₀_fn, clamp₁₄_fn, clamp₉_fn]) (.cons (.cons (.cons (.cons .nil clamp₉_body) clamp₁₄_body) clamp_equiv₂₀_body) clamp_requires_a_b₂₁_body) (by simp)

/-- `let clamp_requires_b_a x lo hi = ...`, with its contract. -/
def clamp_requires_b_a₂₂_fn : RecFun where
  name := ⟨22, "clamp_requires_b_a"⟩
  recursive := false
  x := ⟨6, "x"⟩
  rest := [⟨7, "lo"⟩, ⟨8, "hi"⟩]
  body := .unit
  ρ := [(⟨21, "clamp_requires_a_b"⟩, clamp_requires_a_b₂₁_fn.clos), (⟨20, "clamp_equiv"⟩, clamp_equiv₂₀_fn.clos), (⟨18, "twice"⟩, twice₁₈_val), (⟨14, "clamp"⟩, clamp₁₄_fn.clos), (⟨9, "clamp"⟩, clamp₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ (isSInt32 x₆) ∧ (isSInt32 lo₇) ∧ (isSInt32 hi₈) ∧ (lo₇ ≤ hi₈)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ (lo₇ ≤ hi₈)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_b_a`. If the proof fails, write one by hand. -/
theorem clamp_requires_b_a₂₂_body : clamp_requires_b_a₂₂_fn.BodyOk .none [clamp_requires_b_a₂₂_fn, clamp_requires_a_b₂₁_fn, clamp_equiv₂₀_fn, clamp₁₄_fn, clamp₉_fn] := by
  intro va0 va1 va2 μ ⟨x₆, lo₇, hi₈, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_b_a₂₂_fn, clamp_requires_a_b₂₁_fn, clamp_equiv₂₀_fn, twice₁₈_val, clamp₁₄_fn, clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_b_a` meets its contract: every call of `clamp_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_b_a₂₂_correct : clamp_requires_b_a₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_b_a₂₂_fn, clamp_requires_a_b₂₁_fn, clamp_equiv₂₀_fn, clamp₁₄_fn, clamp₉_fn]) (.cons (.cons (.cons (.cons (.cons .nil clamp₉_body) clamp₁₄_body) clamp_equiv₂₀_body) clamp_requires_a_b₂₁_body) clamp_requires_b_a₂₂_body) (by simp)
