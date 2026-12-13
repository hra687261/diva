import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec mul a b = ...`, with its contract. -/
def mul₆_fn : RecFun where
  name := ⟨6, "mul"⟩
  recursive := true
  x := ⟨7, "a"⟩
  rest := [⟨8, "b"⟩]
  body := (.ite (.binop .le (.var ⟨8, "b"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨7, "a"⟩) (.app (.app (.var ⟨6, "mul"⟩) (.var ⟨7, "a"⟩)) (.binop .sub (.var ⟨8, "b"⟩) (.int 1)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₇ : Int) (b₈ : Int), arg0 = .int a₇ ∧ arg1 = .int b₈ ∧ (a₇ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₇ : Int) (b₈ : Int) (r₉ : Int), arg0 = .int a₇ ∧ arg1 = .int b₈ ∧ res = .int r₉ ∧ (r₉ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `mul`. If the proof fails, write one by hand. -/
theorem mul₆_body : mul₆_fn.BodyOk .none [mul₆_fn] := by
  intro va0 va1 μ ⟨a₇, b₈, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [mul₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `mul` meets its contract: every call of `mul` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem mul₆_correct : mul₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [mul₆_fn]) (.cons .nil mul₆_body) (by simp)

/-- `let max a b = ...`, with its contract. -/
def max₁₂_fn : RecFun where
  name := ⟨12, "max"⟩
  recursive := false
  x := ⟨10, "a"⟩
  rest := [⟨11, "b"⟩]
  body := (.ite (.binop .lt (.var ⟨10, "a"⟩) (.var ⟨11, "b"⟩)) (.var ⟨11, "b"⟩) (.var ⟨10, "a"⟩))
  ρ := [(⟨6, "mul"⟩, mul₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₁₀ : Int) (b₁₁ : Int), arg0 = .int a₁₀ ∧ arg1 = .int b₁₁ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₁₀ : Int) (b₁₁ : Int) (r₁₃ : Int), arg0 = .int a₁₀ ∧ arg1 = .int b₁₁ ∧ res = .int r₁₃ ∧ ((r₁₃ ≥ a₁₀) ∧ (r₁₃ ≥ b₁₁))
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₁₂_body : max₁₂_fn.BodyOk .none [max₁₂_fn, mul₆_fn] := by
  intro va0 va1 μ ⟨a₁₀, b₁₁, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [max₁₂_fn, mul₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₁₂_correct : max₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₁₂_fn, mul₆_fn]) (.cons (.cons .nil mul₆_body) max₁₂_body) (by simp)

/-- `let max3 a b c = ...`, with its contract. -/
def max3₁₇_fn : RecFun where
  name := ⟨17, "max3"⟩
  recursive := false
  x := ⟨14, "a"⟩
  rest := [⟨15, "b"⟩, ⟨16, "c"⟩]
  body := (.app (.app (.var ⟨12, "max"⟩) (.app (.app (.var ⟨12, "max"⟩) (.var ⟨14, "a"⟩)) (.var ⟨15, "b"⟩))) (.var ⟨16, "c"⟩))
  ρ := [(⟨12, "max"⟩, max₁₂_fn.clos), (⟨6, "mul"⟩, mul₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (a₁₄ : Int) (b₁₅ : Int) (c₁₆ : Int), arg0 = .int a₁₄ ∧ arg1 = .int b₁₅ ∧ arg2 = .int c₁₆ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (a₁₄ : Int) (b₁₅ : Int) (c₁₆ : Int) (r₁₈ : Int), arg0 = .int a₁₄ ∧ arg1 = .int b₁₅ ∧ arg2 = .int c₁₆ ∧ res = .int r₁₈ ∧ ((r₁₈ ≥ a₁₄) ∧ ((r₁₈ ≥ b₁₅) ∧ (r₁₈ ≥ c₁₆)))
      | _, _, _, _ => False }

/-- The proof obligation of `max3`. If the proof fails, write one by hand. -/
theorem max3₁₇_body : max3₁₇_fn.BodyOk .none [max3₁₇_fn, max₁₂_fn, mul₆_fn] := by
  intro va0 va1 va2 μ ⟨a₁₄, b₁₅, c₁₆, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [max3₁₇_fn, max₁₂_fn, mul₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `max3` meets its contract: every call of `max3` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max3₁₇_correct : max3₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max3₁₇_fn, max₁₂_fn, mul₆_fn]) (.cons (.cons (.cons .nil mul₆_body) max₁₂_body) max3₁₇_body) (by simp)

/-- `let area w h = ...`, with its contract. -/
def area₂₁_fn : RecFun where
  name := ⟨21, "area"⟩
  recursive := false
  x := ⟨19, "w"⟩
  rest := [⟨20, "h"⟩]
  body := (.app (.app (.var ⟨6, "mul"⟩) (.app (.app (.var ⟨12, "max"⟩) (.var ⟨19, "w"⟩)) (.int 0))) (.var ⟨20, "h"⟩))
  ρ := [(⟨17, "max3"⟩, max3₁₇_fn.clos), (⟨12, "max"⟩, max₁₂_fn.clos), (⟨6, "mul"⟩, mul₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (w₁₉ : Int) (h₂₀ : Int), arg0 = .int w₁₉ ∧ arg1 = .int h₂₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (w₁₉ : Int) (h₂₀ : Int) (r₂₂ : Int), arg0 = .int w₁₉ ∧ arg1 = .int h₂₀ ∧ res = .int r₂₂ ∧ (r₂₂ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `area`. If the proof fails, write one by hand. -/
theorem area₂₁_body : area₂₁_fn.BodyOk .none [area₂₁_fn, max3₁₇_fn, max₁₂_fn, mul₆_fn] := by
  intro va0 va1 μ ⟨w₁₉, h₂₀, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [area₂₁_fn, max3₁₇_fn, max₁₂_fn, mul₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `area` meets its contract: every call of `area` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem area₂₁_correct : area₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [area₂₁_fn, max3₁₇_fn, max₁₂_fn, mul₆_fn]) (.cons (.cons (.cons (.cons .nil mul₆_body) max₁₂_body) max3₁₇_body) area₂₁_body) (by simp)

/-- The proof obligation of the top-level expression `((area (((max3 1) 5) 2)) 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [area₂₁_fn, max3₁₇_fn, max₁₂_fn, mul₆_fn] (.app (.app (.var ⟨21, "area"⟩) (.app (.app (.app (.var ⟨17, "max3"⟩) (.int 1)) (.int 5)) (.int 2))) (.int 3)) (fun _ _ => True) [(⟨21, "area"⟩, area₂₁_fn.clos), (⟨17, "max3"⟩, max3₁₇_fn.clos), (⟨12, "max"⟩, max₁₂_fn.clos), (⟨6, "mul"⟩, mul₆_fn.clos)] μ := by
  simp [area₂₁_fn, max3₁₇_fn, max₁₂_fn, mul₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `((area (((max3 1) 5) 2)) 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨21, "area"⟩) (.app (.app (.app (.var ⟨17, "max3"⟩) (.int 1)) (.int 5)) (.int 2))) (.int 3)) (fun _ _ => True) [(⟨21, "area"⟩, area₂₁_fn.clos), (⟨17, "max3"⟩, max3₁₇_fn.clos), (⟨12, "max"⟩, max₁₂_fn.clos), (⟨6, "mul"⟩, mul₆_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [area₂₁_fn, max3₁₇_fn, max₁₂_fn, mul₆_fn]) (.cons (.cons (.cons (.cons .nil mul₆_body) max₁₂_body) max3₁₇_body) area₂₁_body) (top1_wp μ)
