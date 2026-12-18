import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₃_fn : RecFun where
  name := ⟨3, "clamp"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := (.ite (.binop .gt (.var ⟨0, "x"⟩) (.var ⟨2, "hi"⟩)) (.var ⟨2, "hi"⟩) (.ite (.binop .lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.var ⟨1, "lo"⟩) (.var ⟨0, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂) ∧ (lo₁ ≤ hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int) («%result₄» : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ res = .int «%result₄» ∧ (isSInt32 «%result₄»)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₃_body : clamp₃_fn.BodyOk .none [clamp₃_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body [⟨0, "x"⟩, ⟨1, "lo"⟩, ⟨2, "hi"⟩] (fun «%result₄» : Int => (isSInt32 «%result₄»))
    (.allTmp (.and (.imp (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.eq (.tmp 0) (.var ⟨1, "lo"⟩))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩))) (.eq (.tmp 0) (.var ⟨0, "x"⟩)))) (.allTmp (.and (.imp (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩)) (.eq (.tmp 1) (.var ⟨2, "hi"⟩))) (.imp (.not (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩))) (.eq (.tmp 1) (.tmp 0)))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩)) .tt) (.imp (.not (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩))) (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) .tt) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩))) .tt)))))) (.app 0 [(.tmp 1)]))))
    (by decide +kernel) rfl (fun r h => .intro x₀ (.intro lo₁ (.intro hi₂ (.intro r (⟨rfl, rfl, rfl, rfl, h⟩)))))
  kernel_show (∀ t0 : Int, (((x₀ < lo₁) → (t0 = lo₁)) ∧ ((¬ (x₀ < lo₁)) → (t0 = x₀))) → (∀ t1 : Int, (((hi₂ < x₀) → (t1 = hi₂)) ∧ ((¬ (hi₂ < x₀)) → (t1 = t0))) → (((True ∧ (True ∧ True)) ∧ (((hi₂ < x₀) → True) ∧ ((¬ (hi₂ < x₀)) → ((True ∧ (True ∧ True)) ∧ (((x₀ < lo₁) → True) ∧ ((¬ (x₀ < lo₁)) → True)))))) ∧ (isSInt32 t1))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₃_correct : clamp₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₃_fn]) (.cons .nil clamp₃_body) (by simp)

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₈_fn : RecFun where
  name := ⟨8, "clamp"⟩
  recursive := false
  x := ⟨5, "x"⟩
  rest := [⟨6, "lo"⟩, ⟨7, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨5, "x"⟩) (.var ⟨6, "lo"⟩)) (.var ⟨6, "lo"⟩) (.ite (.binop .gt (.var ⟨5, "x"⟩) (.var ⟨7, "hi"⟩)) (.var ⟨7, "hi"⟩) (.var ⟨5, "x"⟩)))
  ρ := [(⟨3, "clamp"⟩, clamp₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₅ : Int) (lo₆ : Int) (hi₇ : Int), arg0 = .int x₅ ∧ arg1 = .int lo₆ ∧ arg2 = .int hi₇ ∧ (lo₆ ≤ hi₇)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₅ : Int) (lo₆ : Int) (hi₇ : Int) (r₉ : Int), arg0 = .int x₅ ∧ arg1 = .int lo₆ ∧ arg2 = .int hi₇ ∧ res = .int r₉ ∧ ((lo₆ ≤ r₉) ∧ (r₉ ≤ hi₇))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₈_body : clamp₈_fn.BodyOk .none [clamp₈_fn, clamp₃_fn] := by
  intro va0 va1 va2 μ ⟨x₅, lo₆, hi₇, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body [⟨5, "x"⟩, ⟨6, "lo"⟩, ⟨7, "hi"⟩] (fun r₉ : Int => ((lo₆ ≤ r₉) ∧ (r₉ ≤ hi₇)))
    (.allTmp (.and (.imp (.lt (.var ⟨7, "hi"⟩) (.var ⟨5, "x"⟩)) (.eq (.tmp 0) (.var ⟨7, "hi"⟩))) (.imp (.not (.lt (.var ⟨7, "hi"⟩) (.var ⟨5, "x"⟩))) (.eq (.tmp 0) (.var ⟨5, "x"⟩)))) (.allTmp (.and (.imp (.lt (.var ⟨5, "x"⟩) (.var ⟨6, "lo"⟩)) (.eq (.tmp 1) (.var ⟨6, "lo"⟩))) (.imp (.not (.lt (.var ⟨5, "x"⟩) (.var ⟨6, "lo"⟩))) (.eq (.tmp 1) (.tmp 0)))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.var ⟨5, "x"⟩) (.var ⟨6, "lo"⟩)) .tt) (.imp (.not (.lt (.var ⟨5, "x"⟩) (.var ⟨6, "lo"⟩))) (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.var ⟨7, "hi"⟩) (.var ⟨5, "x"⟩)) .tt) (.imp (.not (.lt (.var ⟨7, "hi"⟩) (.var ⟨5, "x"⟩))) .tt)))))) (.app 0 [(.tmp 1)]))))
    (by decide +kernel) rfl (fun r h => .intro x₅ (.intro lo₆ (.intro hi₇ (.intro r (⟨rfl, rfl, rfl, rfl, h⟩)))))
  kernel_show (∀ t0 : Int, (((hi₇ < x₅) → (t0 = hi₇)) ∧ ((¬ (hi₇ < x₅)) → (t0 = x₅))) → (∀ t1 : Int, (((x₅ < lo₆) → (t1 = lo₆)) ∧ ((¬ (x₅ < lo₆)) → (t1 = t0))) → (((True ∧ (True ∧ True)) ∧ (((x₅ < lo₆) → True) ∧ ((¬ (x₅ < lo₆)) → ((True ∧ (True ∧ True)) ∧ (((hi₇ < x₅) → True) ∧ ((¬ (hi₇ < x₅)) → True)))))) ∧ ((lo₆ ≤ t1) ∧ (t1 ≤ hi₇)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₈_correct : clamp₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₈_fn, clamp₃_fn]) (.cons (.cons .nil clamp₃_body) clamp₈_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₁₂_val : Value := .clos [] ⟨10, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨10, "x"⟩) (.var ⟨10, "x"⟩)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) [(⟨8, "clamp"⟩, clamp₈_fn.clos), (⟨3, "clamp"⟩, clamp₃_fn.clos)]

/-- `let clamp_equiv x lo hi = ...`, with its contract. -/
def clamp_equiv₁₄_fn : RecFun where
  name := ⟨14, "clamp_equiv"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := (.binop .eq (.ite (.binop .gt (.var ⟨0, "x"⟩) (.var ⟨2, "hi"⟩)) (.var ⟨2, "hi"⟩) (.ite (.binop .lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.var ⟨1, "lo"⟩) (.var ⟨0, "x"⟩))) (.letin ⟨5, "x"⟩ (.var ⟨0, "x"⟩) (.letin ⟨6, "lo"⟩ (.var ⟨1, "lo"⟩) (.letin ⟨7, "hi"⟩ (.var ⟨2, "hi"⟩) (.ite (.binop .lt (.var ⟨5, "x"⟩) (.var ⟨6, "lo"⟩)) (.var ⟨6, "lo"⟩) (.ite (.binop .gt (.var ⟨5, "x"⟩) (.var ⟨7, "hi"⟩)) (.var ⟨7, "hi"⟩) (.var ⟨5, "x"⟩)))))))
  ρ := [(⟨12, "twice"⟩, twice₁₂_val), (⟨8, "clamp"⟩, clamp₈_fn.clos), (⟨3, "clamp"⟩, clamp₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂) ∧ (lo₁ ≤ hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int) (r₁₃ : Bool), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ res = .bool r₁₃ ∧ (r₁₃ = true)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_equiv`. If the proof fails, write one by hand. -/
theorem clamp_equiv₁₄_body : clamp_equiv₁₄_fn.BodyOk .none [clamp_equiv₁₄_fn, clamp₈_fn, clamp₃_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_equiv₁₄_fn, twice₁₂_val, clamp₈_fn, clamp₃_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_equiv` meets its contract: every call of `clamp_equiv` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_equiv₁₄_correct : clamp_equiv₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_equiv₁₄_fn, clamp₈_fn, clamp₃_fn]) (.cons (.cons (.cons .nil clamp₃_body) clamp₈_body) clamp_equiv₁₄_body) (by simp)

/-- `let clamp_requires_a_b x lo hi = ...`, with its contract. -/
def clamp_requires_a_b₁₅_fn : RecFun where
  name := ⟨15, "clamp_requires_a_b"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := .unit
  ρ := [(⟨14, "clamp_equiv"⟩, clamp_equiv₁₄_fn.clos), (⟨12, "twice"⟩, twice₁₂_val), (⟨8, "clamp"⟩, clamp₈_fn.clos), (⟨3, "clamp"⟩, clamp₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂) ∧ (lo₁ ≤ hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (lo₁ ≤ hi₂)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_a_b`. If the proof fails, write one by hand. -/
theorem clamp_requires_a_b₁₅_body : clamp_requires_a_b₁₅_fn.BodyOk .none [clamp_requires_a_b₁₅_fn, clamp_equiv₁₄_fn, clamp₈_fn, clamp₃_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_a_b₁₅_fn, clamp_equiv₁₄_fn, twice₁₂_val, clamp₈_fn, clamp₃_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_a_b` meets its contract: every call of `clamp_requires_a_b` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_a_b₁₅_correct : clamp_requires_a_b₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_a_b₁₅_fn, clamp_equiv₁₄_fn, clamp₈_fn, clamp₃_fn]) (.cons (.cons (.cons (.cons .nil clamp₃_body) clamp₈_body) clamp_equiv₁₄_body) clamp_requires_a_b₁₅_body) (by simp)

/-- `let clamp_requires_b_a x lo hi = ...`, with its contract. -/
def clamp_requires_b_a₁₆_fn : RecFun where
  name := ⟨16, "clamp_requires_b_a"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := .unit
  ρ := [(⟨15, "clamp_requires_a_b"⟩, clamp_requires_a_b₁₅_fn.clos), (⟨14, "clamp_equiv"⟩, clamp_equiv₁₄_fn.clos), (⟨12, "twice"⟩, twice₁₂_val), (⟨8, "clamp"⟩, clamp₈_fn.clos), (⟨3, "clamp"⟩, clamp₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂) ∧ (lo₁ ≤ hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, _, _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (lo₁ ≤ hi₂)
      | _, _, _, _ => False }

/-- The proof obligation of `clamp_requires_b_a`. If the proof fails, write one by hand. -/
theorem clamp_requires_b_a₁₆_body : clamp_requires_b_a₁₆_fn.BodyOk .none [clamp_requires_b_a₁₆_fn, clamp_requires_a_b₁₅_fn, clamp_equiv₁₄_fn, clamp₈_fn, clamp₃_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp_requires_b_a₁₆_fn, clamp_requires_a_b₁₅_fn, clamp_equiv₁₄_fn, twice₁₂_val, clamp₈_fn, clamp₃_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp_requires_b_a` meets its contract: every call of `clamp_requires_b_a` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp_requires_b_a₁₆_correct : clamp_requires_b_a₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp_requires_b_a₁₆_fn, clamp_requires_a_b₁₅_fn, clamp_equiv₁₄_fn, clamp₈_fn, clamp₃_fn]) (.cons (.cons (.cons (.cons (.cons .nil clamp₃_body) clamp₈_body) clamp_equiv₁₄_body) clamp_requires_a_b₁₅_body) clamp_requires_b_a₁₆_body) (by simp)
