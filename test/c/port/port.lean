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
  body := (.ite (.binop .lt (.var ⟨8, "x"⟩) (.var ⟨9, "lo"⟩)) (.var ⟨9, "lo"⟩) (.ite (.binop .gt (.var ⟨8, "x"⟩) (.var ⟨10, "hi"⟩)) (.var ⟨10, "hi"⟩) (.var ⟨8, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (isSInt32 x₈) ∧ (isSInt32 lo₉) ∧ (isSInt32 hi₁₀) ∧ (lo₉ ≤ hi₁₀)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int) (result₁₂ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ res = .int result₁₂ ∧ (isSInt32 result₁₂) ∧ ((lo₉ ≤ result₁₂) ∧ (result₁₂ ≤ hi₁₀))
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
  body := (.ite (.binop .gt (.var ⟨13, "x"⟩) (.var ⟨15, "hi"⟩)) (.var ⟨15, "hi"⟩) (.ite (.binop .lt (.var ⟨13, "x"⟩) (.var ⟨14, "lo"⟩)) (.var ⟨14, "lo"⟩) (.var ⟨13, "x"⟩)))
  ρ := [(⟨11, "clamp"⟩, clamp₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₁₃ : Int) (lo₁₄ : Int) (hi₁₅ : Int), arg0 = .int x₁₃ ∧ arg1 = .int lo₁₄ ∧ arg2 = .int hi₁₅ ∧ (isSInt32 x₁₃) ∧ (isSInt32 lo₁₄) ∧ (isSInt32 hi₁₅) ∧ (lo₁₄ ≤ hi₁₅)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₁₃ : Int) (lo₁₄ : Int) (hi₁₅ : Int) («%result₁₇» : Int), arg0 = .int x₁₃ ∧ arg1 = .int lo₁₄ ∧ arg2 = .int hi₁₅ ∧ res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇»)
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

/-- `let clamp_equiv x lo hi = ...`, with its contract. -/
def clamp_equiv₁₉_fn : RecFun where
  name := ⟨19, "clamp_equiv"⟩
  recursive := false
  x := ⟨8, "x"⟩
  rest := [⟨9, "lo"⟩, ⟨10, "hi"⟩]
  body := (.binop .eq (.ite (.binop .lt (.var ⟨8, "x"⟩) (.var ⟨9, "lo"⟩)) (.var ⟨9, "lo"⟩) (.ite (.binop .gt (.var ⟨8, "x"⟩) (.var ⟨10, "hi"⟩)) (.var ⟨10, "hi"⟩) (.var ⟨8, "x"⟩))) (.letin ⟨13, "x"⟩ (.var ⟨8, "x"⟩) (.letin ⟨14, "lo"⟩ (.var ⟨9, "lo"⟩) (.letin ⟨15, "hi"⟩ (.var ⟨10, "hi"⟩) (.ite (.binop .gt (.var ⟨13, "x"⟩) (.var ⟨15, "hi"⟩)) (.var ⟨15, "hi"⟩) (.ite (.binop .lt (.var ⟨13, "x"⟩) (.var ⟨14, "lo"⟩)) (.var ⟨14, "lo"⟩) (.var ⟨13, "x"⟩)))))))
  ρ := [(⟨16, "clamp"⟩, clamp₁₆_fn.clos), (⟨11, "clamp"⟩, clamp₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (isSInt32 x₈) ∧ (isSInt32 lo₉) ∧ (isSInt32 hi₁₀) ∧ (lo₉ ≤ hi₁₀)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int) (r₁₈ : Bool), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ res = .bool r₁₈ ∧ (r₁₈ = true)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_equiv`. If the proof fails, write one by hand. -/
theorem clamp_equiv₁₉_body : clamp_equiv₁₉_fn.BodyOk .none [clamp_equiv₁₉_fn, clamp₁₆_fn, clamp₁₁_fn] := by
  intro va0 va1 va2 μ ⟨x₈, lo₉, hi₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_equiv₁₉_fn, clamp₁₆_fn, clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_equiv` meets its contract: every call of `clamp_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_equiv₁₉_correct : clamp_equiv₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_equiv₁₉_fn, clamp₁₆_fn, clamp₁₁_fn]) (.cons (.cons (.cons .nil clamp₁₁_body) clamp₁₆_body) clamp_equiv₁₉_body) (by simp)

/-- `let clamp_requires_a_b x lo hi = ...`, with its contract. -/
def clamp_requires_a_b₂₀_fn : RecFun where
  name := ⟨20, "clamp_requires_a_b"⟩
  recursive := false
  x := ⟨8, "x"⟩
  rest := [⟨9, "lo"⟩, ⟨10, "hi"⟩]
  body := .unit
  ρ := [(⟨19, "clamp_equiv"⟩, clamp_equiv₁₉_fn.clos), (⟨16, "clamp"⟩, clamp₁₆_fn.clos), (⟨11, "clamp"⟩, clamp₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (isSInt32 x₈) ∧ (isSInt32 lo₉) ∧ (isSInt32 hi₁₀) ∧ (lo₉ ≤ hi₁₀)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (lo₉ ≤ hi₁₀)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_a_b`. If the proof fails, write one by hand. -/
theorem clamp_requires_a_b₂₀_body : clamp_requires_a_b₂₀_fn.BodyOk .none [clamp_requires_a_b₂₀_fn, clamp_equiv₁₉_fn, clamp₁₆_fn, clamp₁₁_fn] := by
  intro va0 va1 va2 μ ⟨x₈, lo₉, hi₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_a_b₂₀_fn, clamp_equiv₁₉_fn, clamp₁₆_fn, clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_a_b` meets its contract: every call of `clamp_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_a_b₂₀_correct : clamp_requires_a_b₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_a_b₂₀_fn, clamp_equiv₁₉_fn, clamp₁₆_fn, clamp₁₁_fn]) (.cons (.cons (.cons (.cons .nil clamp₁₁_body) clamp₁₆_body) clamp_equiv₁₉_body) clamp_requires_a_b₂₀_body) (by simp)

/-- `let clamp_requires_b_a x lo hi = ...`, with its contract. -/
def clamp_requires_b_a₂₁_fn : RecFun where
  name := ⟨21, "clamp_requires_b_a"⟩
  recursive := false
  x := ⟨8, "x"⟩
  rest := [⟨9, "lo"⟩, ⟨10, "hi"⟩]
  body := .unit
  ρ := [(⟨20, "clamp_requires_a_b"⟩, clamp_requires_a_b₂₀_fn.clos), (⟨19, "clamp_equiv"⟩, clamp_equiv₁₉_fn.clos), (⟨16, "clamp"⟩, clamp₁₆_fn.clos), (⟨11, "clamp"⟩, clamp₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (isSInt32 x₈) ∧ (isSInt32 lo₉) ∧ (isSInt32 hi₁₀) ∧ (lo₉ ≤ hi₁₀)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (lo₉ ≤ hi₁₀)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_b_a`. If the proof fails, write one by hand. -/
theorem clamp_requires_b_a₂₁_body : clamp_requires_b_a₂₁_fn.BodyOk .none [clamp_requires_b_a₂₁_fn, clamp_requires_a_b₂₀_fn, clamp_equiv₁₉_fn, clamp₁₆_fn, clamp₁₁_fn] := by
  intro va0 va1 va2 μ ⟨x₈, lo₉, hi₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_b_a₂₁_fn, clamp_requires_a_b₂₀_fn, clamp_equiv₁₉_fn, clamp₁₆_fn, clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_b_a` meets its contract: every call of `clamp_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_b_a₂₁_correct : clamp_requires_b_a₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_b_a₂₁_fn, clamp_requires_a_b₂₀_fn, clamp_equiv₁₉_fn, clamp₁₆_fn, clamp₁₁_fn]) (.cons (.cons (.cons (.cons (.cons .nil clamp₁₁_body) clamp₁₆_body) clamp_equiv₁₉_body) clamp_requires_a_b₂₀_body) clamp_requires_b_a₂₁_body) (by simp)
