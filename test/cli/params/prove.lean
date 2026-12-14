import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec mul a b = ...`, with its contract. -/
def mul₈_fn : RecFun where
  name := ⟨8, "mul"⟩
  recursive := true
  x := ⟨9, "a"⟩
  rest := [⟨10, "b"⟩]
  body := (.ite (.binop .le (.var ⟨10, "b"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨9, "a"⟩) (.app (.app (.var ⟨8, "mul"⟩) (.var ⟨9, "a"⟩)) (.binop .sub (.var ⟨10, "b"⟩) (.int 1)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₉ : Int) (b₁₀ : Int), arg0 = .int a₉ ∧ arg1 = .int b₁₀ ∧ (a₉ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₉ : Int) (b₁₀ : Int) (r₁₁ : Int), arg0 = .int a₉ ∧ arg1 = .int b₁₀ ∧ res = .int r₁₁ ∧ (r₁₁ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `mul`. If the proof fails, write one by hand. -/
theorem mul₈_body : mul₈_fn.BodyOk .none [mul₈_fn] := by
  intro va0 va1 μ ⟨a₉, b₁₀, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [mul₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `mul` meets its contract: every call of `mul` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem mul₈_correct : mul₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [mul₈_fn]) (.cons .nil mul₈_body) (by simp)

/-- `let max a b = ...`, with its contract. -/
def max₁₄_fn : RecFun where
  name := ⟨14, "max"⟩
  recursive := false
  x := ⟨12, "a"⟩
  rest := [⟨13, "b"⟩]
  body := (.ite (.binop .lt (.var ⟨12, "a"⟩) (.var ⟨13, "b"⟩)) (.var ⟨13, "b"⟩) (.var ⟨12, "a"⟩))
  ρ := [(⟨8, "mul"⟩, mul₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₁₂ : Int) (b₁₃ : Int), arg0 = .int a₁₂ ∧ arg1 = .int b₁₃ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₁₂ : Int) (b₁₃ : Int) (r₁₅ : Int), arg0 = .int a₁₂ ∧ arg1 = .int b₁₃ ∧ res = .int r₁₅ ∧ ((r₁₅ ≥ a₁₂) ∧ (r₁₅ ≥ b₁₃))
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₁₄_body : max₁₄_fn.BodyOk .none [max₁₄_fn, mul₈_fn] := by
  intro va0 va1 μ ⟨a₁₂, b₁₃, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [max₁₄_fn, mul₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₁₄_correct : max₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₁₄_fn, mul₈_fn]) (.cons (.cons .nil mul₈_body) max₁₄_body) (by simp)

/-- `let max3 a b c = ...`, with its contract. -/
def max3₁₉_fn : RecFun where
  name := ⟨19, "max3"⟩
  recursive := false
  x := ⟨16, "a"⟩
  rest := [⟨17, "b"⟩, ⟨18, "c"⟩]
  body := (.app (.app (.var ⟨14, "max"⟩) (.app (.app (.var ⟨14, "max"⟩) (.var ⟨16, "a"⟩)) (.var ⟨17, "b"⟩))) (.var ⟨18, "c"⟩))
  ρ := [(⟨14, "max"⟩, max₁₄_fn.clos), (⟨8, "mul"⟩, mul₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (a₁₆ : Int) (b₁₇ : Int) (c₁₈ : Int), arg0 = .int a₁₆ ∧ arg1 = .int b₁₇ ∧ arg2 = .int c₁₈ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (a₁₆ : Int) (b₁₇ : Int) (c₁₈ : Int) (r₂₀ : Int), arg0 = .int a₁₆ ∧ arg1 = .int b₁₇ ∧ arg2 = .int c₁₈ ∧ res = .int r₂₀ ∧ ((r₂₀ ≥ a₁₆) ∧ ((r₂₀ ≥ b₁₇) ∧ (r₂₀ ≥ c₁₈)))
      | _, _, _, _ => False }

/-- The proof obligation of `max3`. If the proof fails, write one by hand. -/
theorem max3₁₉_body : max3₁₉_fn.BodyOk .none [max3₁₉_fn, max₁₄_fn, mul₈_fn] := by
  intro va0 va1 va2 μ ⟨a₁₆, b₁₇, c₁₈, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [max3₁₉_fn, max₁₄_fn, mul₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `max3` meets its contract: every call of `max3` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max3₁₉_correct : max3₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max3₁₉_fn, max₁₄_fn, mul₈_fn]) (.cons (.cons (.cons .nil mul₈_body) max₁₄_body) max3₁₉_body) (by simp)

/-- `let area w h = ...`, with its contract. -/
def area₂₃_fn : RecFun where
  name := ⟨23, "area"⟩
  recursive := false
  x := ⟨21, "w"⟩
  rest := [⟨22, "h"⟩]
  body := (.app (.app (.var ⟨8, "mul"⟩) (.app (.app (.var ⟨14, "max"⟩) (.var ⟨21, "w"⟩)) (.int 0))) (.var ⟨22, "h"⟩))
  ρ := [(⟨19, "max3"⟩, max3₁₉_fn.clos), (⟨14, "max"⟩, max₁₄_fn.clos), (⟨8, "mul"⟩, mul₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (w₂₁ : Int) (h₂₂ : Int), arg0 = .int w₂₁ ∧ arg1 = .int h₂₂ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (w₂₁ : Int) (h₂₂ : Int) (r₂₄ : Int), arg0 = .int w₂₁ ∧ arg1 = .int h₂₂ ∧ res = .int r₂₄ ∧ (r₂₄ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `area`. If the proof fails, write one by hand. -/
theorem area₂₃_body : area₂₃_fn.BodyOk .none [area₂₃_fn, max3₁₉_fn, max₁₄_fn, mul₈_fn] := by
  intro va0 va1 μ ⟨w₂₁, h₂₂, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [area₂₃_fn, max3₁₉_fn, max₁₄_fn, mul₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `area` meets its contract: every call of `area` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem area₂₃_correct : area₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [area₂₃_fn, max3₁₉_fn, max₁₄_fn, mul₈_fn]) (.cons (.cons (.cons (.cons .nil mul₈_body) max₁₄_body) max3₁₉_body) area₂₃_body) (by simp)

/-- The proof obligation of the top-level expression `((area (((max3 1) 5) 2)) 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [area₂₃_fn, max3₁₉_fn, max₁₄_fn, mul₈_fn] (.app (.app (.var ⟨23, "area"⟩) (.app (.app (.app (.var ⟨19, "max3"⟩) (.int 1)) (.int 5)) (.int 2))) (.int 3)) (fun _ _ => True) [(⟨23, "area"⟩, area₂₃_fn.clos), (⟨19, "max3"⟩, max3₁₉_fn.clos), (⟨14, "max"⟩, max₁₄_fn.clos), (⟨8, "mul"⟩, mul₈_fn.clos)] μ := by
  simp [area₂₃_fn, max3₁₉_fn, max₁₄_fn, mul₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `((area (((max3 1) 5) 2)) 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨23, "area"⟩) (.app (.app (.app (.var ⟨19, "max3"⟩) (.int 1)) (.int 5)) (.int 2))) (.int 3)) (fun _ _ => True) [(⟨23, "area"⟩, area₂₃_fn.clos), (⟨19, "max3"⟩, max3₁₉_fn.clos), (⟨14, "max"⟩, max₁₄_fn.clos), (⟨8, "mul"⟩, mul₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [area₂₃_fn, max3₁₉_fn, max₁₄_fn, mul₈_fn]) (.cons (.cons (.cons (.cons .nil mul₈_body) max₁₄_body) max3₁₉_body) area₂₃_body) (top1_wp μ)
