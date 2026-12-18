import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `clamp`, which has no contract. -/
def clamp₃_val : Value := .clos [] ⟨0, "x"⟩ (.lam ⟨1, "lo"⟩ (.lam ⟨2, "hi"⟩ (.ite (.binop .gt (.var ⟨0, "x"⟩) (.var ⟨2, "hi"⟩)) (.var ⟨2, "hi"⟩) (.ite (.binop .lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.var ⟨1, "lo"⟩) (.var ⟨0, "x"⟩))))) []

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₇_fn : RecFun where
  name := ⟨7, "clamp"⟩
  recursive := false
  x := ⟨4, "x"⟩
  rest := [⟨5, "lo"⟩, ⟨6, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨4, "x"⟩) (.var ⟨5, "lo"⟩)) (.var ⟨5, "lo"⟩) (.ite (.binop .gt (.var ⟨4, "x"⟩) (.var ⟨6, "hi"⟩)) (.var ⟨6, "hi"⟩) (.var ⟨4, "x"⟩)))
  ρ := [(⟨3, "clamp"⟩, clamp₃_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₄ : Int) (lo₅ : Int) (hi₆ : Int), arg0 = .int x₄ ∧ arg1 = .int lo₅ ∧ arg2 = .int hi₆ ∧ (lo₅ ≤ hi₆)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₄ : Int) (lo₅ : Int) (hi₆ : Int) (r₈ : Int), arg0 = .int x₄ ∧ arg1 = .int lo₅ ∧ arg2 = .int hi₆ ∧ res = .int r₈ ∧ ((lo₅ ≤ r₈) ∧ (r₈ ≤ hi₆))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₇_body : clamp₇_fn.BodyOk .none [clamp₇_fn] := by
  intro va0 va1 va2 μ ⟨x₄, lo₅, hi₆, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body [⟨4, "x"⟩, ⟨5, "lo"⟩, ⟨6, "hi"⟩] (fun r₈ : Int => ((lo₅ ≤ r₈) ∧ (r₈ ≤ hi₆)))
    (.allTmp (.and (.imp (.lt (.var ⟨6, "hi"⟩) (.var ⟨4, "x"⟩)) (.eq (.tmp 0) (.var ⟨6, "hi"⟩))) (.imp (.not (.lt (.var ⟨6, "hi"⟩) (.var ⟨4, "x"⟩))) (.eq (.tmp 0) (.var ⟨4, "x"⟩)))) (.allTmp (.and (.imp (.lt (.var ⟨4, "x"⟩) (.var ⟨5, "lo"⟩)) (.eq (.tmp 1) (.var ⟨5, "lo"⟩))) (.imp (.not (.lt (.var ⟨4, "x"⟩) (.var ⟨5, "lo"⟩))) (.eq (.tmp 1) (.tmp 0)))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.var ⟨4, "x"⟩) (.var ⟨5, "lo"⟩)) .tt) (.imp (.not (.lt (.var ⟨4, "x"⟩) (.var ⟨5, "lo"⟩))) (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.var ⟨6, "hi"⟩) (.var ⟨4, "x"⟩)) .tt) (.imp (.not (.lt (.var ⟨6, "hi"⟩) (.var ⟨4, "x"⟩))) .tt)))))) (.app 0 [(.tmp 1)]))))
    (by decide +kernel) rfl (fun r h => .intro x₄ (.intro lo₅ (.intro hi₆ (.intro r (⟨rfl, rfl, rfl, rfl, h⟩)))))
  kernel_show (∀ t0 : Int, (((hi₆ < x₄) → (t0 = hi₆)) ∧ ((¬ (hi₆ < x₄)) → (t0 = x₄))) → (∀ t1 : Int, (((x₄ < lo₅) → (t1 = lo₅)) ∧ ((¬ (x₄ < lo₅)) → (t1 = t0))) → (((True ∧ (True ∧ True)) ∧ (((x₄ < lo₅) → True) ∧ ((¬ (x₄ < lo₅)) → ((True ∧ (True ∧ True)) ∧ (((hi₆ < x₄) → True) ∧ ((¬ (hi₆ < x₄)) → True)))))) ∧ ((lo₅ ≤ t1) ∧ (t1 ≤ hi₆)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₇_correct : clamp₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₇_fn]) (.cons .nil clamp₇_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₁₁_val : Value := .clos [] ⟨9, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨9, "x"⟩) (.var ⟨9, "x"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) [(⟨7, "clamp"⟩, clamp₇_fn.clos), (⟨3, "clamp"⟩, clamp₃_val)]

/-- `let clamp_equiv x lo hi = ...`, with its contract. -/
def clamp_equiv₁₃_fn : RecFun where
  name := ⟨13, "clamp_equiv"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := (.binop .eq (.ite (.binop .gt (.var ⟨0, "x"⟩) (.var ⟨2, "hi"⟩)) (.var ⟨2, "hi"⟩) (.ite (.binop .lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.var ⟨1, "lo"⟩) (.var ⟨0, "x"⟩))) (.letin ⟨4, "x"⟩ (.var ⟨0, "x"⟩) (.letin ⟨5, "lo"⟩ (.var ⟨1, "lo"⟩) (.letin ⟨6, "hi"⟩ (.var ⟨2, "hi"⟩) (.ite (.binop .lt (.var ⟨4, "x"⟩) (.var ⟨5, "lo"⟩)) (.var ⟨5, "lo"⟩) (.ite (.binop .gt (.var ⟨4, "x"⟩) (.var ⟨6, "hi"⟩)) (.var ⟨6, "hi"⟩) (.var ⟨4, "x"⟩)))))))
  ρ := [(⟨11, "twice"⟩, twice₁₁_val), (⟨7, "clamp"⟩, clamp₇_fn.clos), (⟨3, "clamp"⟩, clamp₃_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int) (r₁₂ : Bool), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ res = .bool r₁₂ ∧ (r₁₂ = true)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_equiv`. If the proof fails, write one by hand. -/
theorem clamp_equiv₁₃_body : clamp_equiv₁₃_fn.BodyOk .none [clamp_equiv₁₃_fn, clamp₇_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_equiv₁₃_fn, twice₁₁_val, clamp₇_fn, clamp₃_val, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_equiv` meets its contract: every call of `clamp_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_equiv₁₃_correct : clamp_equiv₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_equiv₁₃_fn, clamp₇_fn]) (.cons (.cons .nil clamp₇_body) clamp_equiv₁₃_body) (by simp)

/-- `let clamp_requires_a_b x lo hi = ...`, with its contract. -/
def clamp_requires_a_b₁₄_fn : RecFun where
  name := ⟨14, "clamp_requires_a_b"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := .unit
  ρ := [(⟨13, "clamp_equiv"⟩, clamp_equiv₁₃_fn.clos), (⟨11, "twice"⟩, twice₁₁_val), (⟨7, "clamp"⟩, clamp₇_fn.clos), (⟨3, "clamp"⟩, clamp₃_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (lo₁ ≤ hi₂)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_a_b`. If the proof fails, write one by hand. -/
theorem clamp_requires_a_b₁₄_body : clamp_requires_a_b₁₄_fn.BodyOk .none [clamp_requires_a_b₁₄_fn, clamp_equiv₁₃_fn, clamp₇_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_a_b₁₄_fn, clamp_equiv₁₃_fn, twice₁₁_val, clamp₇_fn, clamp₃_val, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_a_b` meets its contract: every call of `clamp_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_a_b₁₄_correct : clamp_requires_a_b₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_a_b₁₄_fn, clamp_equiv₁₃_fn, clamp₇_fn]) (.cons (.cons (.cons .nil clamp₇_body) clamp_equiv₁₃_body) clamp_requires_a_b₁₄_body) (by simp)

/-- `let clamp_requires_b_a x lo hi = ...`, with its contract. -/
def clamp_requires_b_a₁₅_fn : RecFun where
  name := ⟨15, "clamp_requires_b_a"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := .unit
  ρ := [(⟨14, "clamp_requires_a_b"⟩, clamp_requires_a_b₁₄_fn.clos), (⟨13, "clamp_equiv"⟩, clamp_equiv₁₃_fn.clos), (⟨11, "twice"⟩, twice₁₁_val), (⟨7, "clamp"⟩, clamp₇_fn.clos), (⟨3, "clamp"⟩, clamp₃_val)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂) ∧ (lo₁ ≤ hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ True
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_b_a`. If the proof fails, write one by hand. -/
theorem clamp_requires_b_a₁₅_body : clamp_requires_b_a₁₅_fn.BodyOk .none [clamp_requires_b_a₁₅_fn, clamp_requires_a_b₁₄_fn, clamp_equiv₁₃_fn, clamp₇_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_b_a₁₅_fn, clamp_requires_a_b₁₄_fn, clamp_equiv₁₃_fn, twice₁₁_val, clamp₇_fn, clamp₃_val, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_b_a` meets its contract: every call of `clamp_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_b_a₁₅_correct : clamp_requires_b_a₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_b_a₁₅_fn, clamp_requires_a_b₁₄_fn, clamp_equiv₁₃_fn, clamp₇_fn]) (.cons (.cons (.cons (.cons .nil clamp₇_body) clamp_equiv₁₃_body) clamp_requires_a_b₁₄_body) clamp_requires_b_a₁₅_body) (by simp)
