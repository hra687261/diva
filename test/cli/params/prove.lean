import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec mul a b = ...`, with its contract. -/
def mul₀_fn : RecFun where
  name := ⟨0, "mul"⟩
  recursive := true
  x := ⟨1, "a"⟩
  rest := [⟨2, "b"⟩]
  body := (.ite (.binop .le (.var ⟨2, "b"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨1, "a"⟩) (.app (.app (.var ⟨0, "mul"⟩) (.var ⟨1, "a"⟩)) (.binop .sub (.var ⟨2, "b"⟩) (.int 1)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₁ : Int) (b₂ : Int), arg0 = .int a₁ ∧ arg1 = .int b₂ ∧ (a₁ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₁ : Int) (b₂ : Int) (r₃ : Int), arg0 = .int a₁ ∧ arg1 = .int b₂ ∧ res = .int r₃ ∧ (r₃ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `mul`. If the proof fails, write one by hand. -/
theorem mul₀_body : mul₀_fn.BodyOk .none [mul₀_fn] := by
  intro va0 va1 μ ⟨a₁, b₂, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [mul₀_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `mul` meets its contract: every call of `mul` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem mul₀_correct : mul₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [mul₀_fn]) (.cons .nil mul₀_body) (by simp)

/-- `let max a b = ...`, with its contract. -/
def max₆_fn : RecFun where
  name := ⟨6, "max"⟩
  recursive := false
  x := ⟨4, "a"⟩
  rest := [⟨5, "b"⟩]
  body := (.ite (.binop .lt (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩))
  ρ := [(⟨0, "mul"⟩, mul₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₄ : Int) (b₅ : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₄ : Int) (b₅ : Int) (r₇ : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ res = .int r₇ ∧ ((r₇ ≥ a₄) ∧ (r₇ ≥ b₅))
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₆_body : max₆_fn.BodyOk .none [max₆_fn, mul₀_fn] := by
  intro va0 va1 μ ⟨a₄, b₅, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [⟨4, "a"⟩, ⟨5, "b"⟩] (fun r₇ : Int => ((r₇ ≥ a₄) ∧ (r₇ ≥ b₅)))
    (.allTmp (.and (.imp (.lt (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) (.eq (.tmp 0) (.var ⟨5, "b"⟩))) (.imp (.not (.lt (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩))) (.eq (.tmp 0) (.var ⟨4, "a"⟩)))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) .tt) (.imp (.not (.lt (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩))) .tt))) (.app 0 [(.tmp 0)])))
    (by decide +kernel) rfl (fun r h => .intro a₄ (.intro b₅ (.intro r (⟨rfl, rfl, rfl, h⟩))))
  kernel_show (∀ t0 : Int, (((a₄ < b₅) → (t0 = b₅)) ∧ ((¬ (a₄ < b₅)) → (t0 = a₄))) → (((True ∧ (True ∧ True)) ∧ (((a₄ < b₅) → True) ∧ ((¬ (a₄ < b₅)) → True))) ∧ ((t0 ≥ a₄) ∧ (t0 ≥ b₅))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₆_correct : max₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₆_fn, mul₀_fn]) (.cons (.cons .nil mul₀_body) max₆_body) (by simp)

/-- `let max3 a b c = ...`, with its contract. -/
def max3₁₁_fn : RecFun where
  name := ⟨11, "max3"⟩
  recursive := false
  x := ⟨8, "a"⟩
  rest := [⟨9, "b"⟩, ⟨10, "c"⟩]
  body := (.app (.app (.var ⟨6, "max"⟩) (.app (.app (.var ⟨6, "max"⟩) (.var ⟨8, "a"⟩)) (.var ⟨9, "b"⟩))) (.var ⟨10, "c"⟩))
  ρ := [(⟨6, "max"⟩, max₆_fn.clos), (⟨0, "mul"⟩, mul₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (a₈ : Int) (b₉ : Int) (c₁₀ : Int), arg0 = .int a₈ ∧ arg1 = .int b₉ ∧ arg2 = .int c₁₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (a₈ : Int) (b₉ : Int) (c₁₀ : Int) (r₁₂ : Int), arg0 = .int a₈ ∧ arg1 = .int b₉ ∧ arg2 = .int c₁₀ ∧ res = .int r₁₂ ∧ ((r₁₂ ≥ a₈) ∧ ((r₁₂ ≥ b₉) ∧ (r₁₂ ≥ c₁₀)))
      | _, _, _, _ => False }

/-- The proof obligation of `max3`. If the proof fails, write one by hand. -/
theorem max3₁₁_body : max3₁₁_fn.BodyOk .none [max3₁₁_fn, max₆_fn, mul₀_fn] := by
  intro va0 va1 va2 μ ⟨a₈, b₉, c₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [max3₁₁_fn, max₆_fn, mul₀_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `max3` meets its contract: every call of `max3` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max3₁₁_correct : max3₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max3₁₁_fn, max₆_fn, mul₀_fn]) (.cons (.cons (.cons .nil mul₀_body) max₆_body) max3₁₁_body) (by simp)

/-- `let area w h = ...`, with its contract. -/
def area₁₅_fn : RecFun where
  name := ⟨15, "area"⟩
  recursive := false
  x := ⟨13, "w"⟩
  rest := [⟨14, "h"⟩]
  body := (.app (.app (.var ⟨0, "mul"⟩) (.app (.app (.var ⟨6, "max"⟩) (.var ⟨13, "w"⟩)) (.int 0))) (.var ⟨14, "h"⟩))
  ρ := [(⟨11, "max3"⟩, max3₁₁_fn.clos), (⟨6, "max"⟩, max₆_fn.clos), (⟨0, "mul"⟩, mul₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (w₁₃ : Int) (h₁₄ : Int), arg0 = .int w₁₃ ∧ arg1 = .int h₁₄ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (w₁₃ : Int) (h₁₄ : Int) (r₁₆ : Int), arg0 = .int w₁₃ ∧ arg1 = .int h₁₄ ∧ res = .int r₁₆ ∧ (r₁₆ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `area`. If the proof fails, write one by hand. -/
theorem area₁₅_body : area₁₅_fn.BodyOk .none [area₁₅_fn, max3₁₁_fn, max₆_fn, mul₀_fn] := by
  intro va0 va1 μ ⟨w₁₃, h₁₄, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [area₁₅_fn, max3₁₁_fn, max₆_fn, mul₀_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `area` meets its contract: every call of `area` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem area₁₅_correct : area₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [area₁₅_fn, max3₁₁_fn, max₆_fn, mul₀_fn]) (.cons (.cons (.cons (.cons .nil mul₀_body) max₆_body) max3₁₁_body) area₁₅_body) (by simp)

/-- The proof obligation of the top-level expression `((area (((max3 1) 5) 2)) 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [area₁₅_fn, max3₁₁_fn, max₆_fn, mul₀_fn] (.app (.app (.var ⟨15, "area"⟩) (.app (.app (.app (.var ⟨11, "max3"⟩) (.int 1)) (.int 5)) (.int 2))) (.int 3)) (fun _ _ => True) [(⟨15, "area"⟩, area₁₅_fn.clos), (⟨11, "max3"⟩, max3₁₁_fn.clos), (⟨6, "max"⟩, max₆_fn.clos), (⟨0, "mul"⟩, mul₀_fn.clos)] μ := by
  simp [area₁₅_fn, max3₁₁_fn, max₆_fn, mul₀_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `((area (((max3 1) 5) 2)) 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨15, "area"⟩) (.app (.app (.app (.var ⟨11, "max3"⟩) (.int 1)) (.int 5)) (.int 2))) (.int 3)) (fun _ _ => True) [(⟨15, "area"⟩, area₁₅_fn.clos), (⟨11, "max3"⟩, max3₁₁_fn.clos), (⟨6, "max"⟩, max₆_fn.clos), (⟨0, "mul"⟩, mul₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [area₁₅_fn, max3₁₁_fn, max₆_fn, mul₀_fn]) (.cons (.cons (.cons (.cons .nil mul₀_body) max₆_body) max3₁₁_body) area₁₅_body) (top1_wp μ)
