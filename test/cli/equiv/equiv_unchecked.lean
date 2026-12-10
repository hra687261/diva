import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `clamp`, which has no contract. -/
def clamp₉_val : Value := .clos [] ⟨6, "x"⟩ (.lam ⟨7, "lo"⟩ (.lam ⟨8, "hi"⟩ (.ite (.binop .gt (.var ⟨6, "x"⟩) (.var ⟨8, "hi"⟩)) (.var ⟨8, "hi"⟩) (.ite (.binop .lt (.var ⟨6, "x"⟩) (.var ⟨7, "lo"⟩)) (.var ⟨7, "lo"⟩) (.var ⟨6, "x"⟩))))) []

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₁₃_fn : RecFun where
  name := ⟨13, "clamp"⟩
  recursive := false
  x := ⟨10, "x"⟩
  rest := [⟨11, "lo"⟩, ⟨12, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨10, "x"⟩) (.var ⟨11, "lo"⟩)) (.var ⟨11, "lo"⟩) (.ite (.binop .gt (.var ⟨10, "x"⟩) (.var ⟨12, "hi"⟩)) (.var ⟨12, "hi"⟩) (.var ⟨10, "x"⟩)))
  ρ := [(⟨9, "clamp"⟩, clamp₉_val)]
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
  simp [clamp₁₃_fn, clamp₉_val, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁₃_correct : clamp₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁₃_fn]) (.cons .nil clamp₁₃_body) (by simp)

/-- `let clamp_equiv x lo hi = ...`, with its contract. -/
def clamp_equiv₁₆_fn : RecFun where
  name := ⟨16, "clamp_equiv"⟩
  recursive := false
  x := ⟨6, "x"⟩
  rest := [⟨7, "lo"⟩, ⟨8, "hi"⟩]
  body := (.binop .eq (.ite (.binop .gt (.var ⟨6, "x"⟩) (.var ⟨8, "hi"⟩)) (.var ⟨8, "hi"⟩) (.ite (.binop .lt (.var ⟨6, "x"⟩) (.var ⟨7, "lo"⟩)) (.var ⟨7, "lo"⟩) (.var ⟨6, "x"⟩))) (.letin ⟨10, "x"⟩ (.var ⟨6, "x"⟩) (.letin ⟨11, "lo"⟩ (.var ⟨7, "lo"⟩) (.letin ⟨12, "hi"⟩ (.var ⟨8, "hi"⟩) (.ite (.binop .lt (.var ⟨10, "x"⟩) (.var ⟨11, "lo"⟩)) (.var ⟨11, "lo"⟩) (.ite (.binop .gt (.var ⟨10, "x"⟩) (.var ⟨12, "hi"⟩)) (.var ⟨12, "hi"⟩) (.var ⟨10, "x"⟩)))))))
  ρ := [(⟨13, "clamp"⟩, clamp₁₃_fn.clos), (⟨9, "clamp"⟩, clamp₉_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ (isSInt32 x₆) ∧ (isSInt32 lo₇) ∧ (isSInt32 hi₈)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int) (r₁₅ : Bool), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ res = .bool r₁₅ ∧ (r₁₅ = true)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_equiv`. If the proof fails, write one by hand. -/
theorem clamp_equiv₁₆_body : clamp_equiv₁₆_fn.BodyOk .none [clamp_equiv₁₆_fn, clamp₁₃_fn] := by
  intro va0 va1 va2 μ ⟨x₆, lo₇, hi₈, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_equiv₁₆_fn, clamp₁₃_fn, clamp₉_val, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `clamp_equiv` meets its contract: every call of `clamp_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_equiv₁₆_correct : clamp_equiv₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_equiv₁₆_fn, clamp₁₃_fn]) (.cons (.cons .nil clamp₁₃_body) clamp_equiv₁₆_body) (by simp)

/-- `let clamp_requires_a_b x lo hi = ...`, with its contract. -/
def clamp_requires_a_b₁₇_fn : RecFun where
  name := ⟨17, "clamp_requires_a_b"⟩
  recursive := false
  x := ⟨6, "x"⟩
  rest := [⟨7, "lo"⟩, ⟨8, "hi"⟩]
  body := .unit
  ρ := [(⟨16, "clamp_equiv"⟩, clamp_equiv₁₆_fn.clos), (⟨13, "clamp"⟩, clamp₁₃_fn.clos), (⟨9, "clamp"⟩, clamp₉_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ (isSInt32 x₆) ∧ (isSInt32 lo₇) ∧ (isSInt32 hi₈)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ (lo₇ ≤ hi₈)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_a_b`. If the proof fails, write one by hand. -/
theorem clamp_requires_a_b₁₇_body : clamp_requires_a_b₁₇_fn.BodyOk .none [clamp_requires_a_b₁₇_fn, clamp_equiv₁₆_fn, clamp₁₃_fn] := by
  intro va0 va1 va2 μ ⟨x₆, lo₇, hi₈, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_a_b₁₇_fn, clamp_equiv₁₆_fn, clamp₁₃_fn, clamp₉_val, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_a_b` meets its contract: every call of `clamp_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_a_b₁₇_correct : clamp_requires_a_b₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_a_b₁₇_fn, clamp_equiv₁₆_fn, clamp₁₃_fn]) (.cons (.cons (.cons .nil clamp₁₃_body) clamp_equiv₁₆_body) clamp_requires_a_b₁₇_body) (by simp)

/-- `let clamp_requires_b_a x lo hi = ...`, with its contract. -/
def clamp_requires_b_a₁₈_fn : RecFun where
  name := ⟨18, "clamp_requires_b_a"⟩
  recursive := false
  x := ⟨6, "x"⟩
  rest := [⟨7, "lo"⟩, ⟨8, "hi"⟩]
  body := .unit
  ρ := [(⟨17, "clamp_requires_a_b"⟩, clamp_requires_a_b₁₇_fn.clos), (⟨16, "clamp_equiv"⟩, clamp_equiv₁₆_fn.clos), (⟨13, "clamp"⟩, clamp₁₃_fn.clos), (⟨9, "clamp"⟩, clamp₉_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ (isSInt32 x₆) ∧ (isSInt32 lo₇) ∧ (isSInt32 hi₈) ∧ (lo₇ ≤ hi₈)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_b_a`. If the proof fails, write one by hand. -/
theorem clamp_requires_b_a₁₈_body : clamp_requires_b_a₁₈_fn.BodyOk .none [clamp_requires_b_a₁₈_fn, clamp_requires_a_b₁₇_fn, clamp_equiv₁₆_fn, clamp₁₃_fn] := by
  intro va0 va1 va2 μ ⟨x₆, lo₇, hi₈, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_b_a₁₈_fn, clamp_requires_a_b₁₇_fn, clamp_equiv₁₆_fn, clamp₁₃_fn, clamp₉_val, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_b_a` meets its contract: every call of `clamp_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_b_a₁₈_correct : clamp_requires_b_a₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_b_a₁₈_fn, clamp_requires_a_b₁₇_fn, clamp_equiv₁₆_fn, clamp₁₃_fn]) (.cons (.cons (.cons (.cons .nil clamp₁₃_body) clamp_equiv₁₆_body) clamp_requires_a_b₁₇_body) clamp_requires_b_a₁₈_body) (by simp)
