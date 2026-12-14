import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec mul a b = ...`, with its contract. -/
def mul₇_fn : RecFun where
  name := ⟨7, "mul"⟩
  recursive := true
  x := ⟨8, "a"⟩
  rest := [⟨9, "b"⟩]
  body := (.ite (.binop .le (.var ⟨9, "b"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨8, "a"⟩) (.app (.app (.var ⟨7, "mul"⟩) (.var ⟨8, "a"⟩)) (.binop .sub (.var ⟨9, "b"⟩) (.int 1)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₈ : Int) (b₉ : Int), arg0 = .int a₈ ∧ arg1 = .int b₉ ∧ (a₈ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₈ : Int) (b₉ : Int) (r₁₀ : Int), arg0 = .int a₈ ∧ arg1 = .int b₉ ∧ res = .int r₁₀ ∧ (r₁₀ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `mul`. If the proof fails, write one by hand. -/
theorem mul₇_body : mul₇_fn.BodyOk .none [mul₇_fn] := by
  intro va0 va1 μ ⟨a₈, b₉, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [mul₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `mul` meets its contract: every call of `mul` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem mul₇_correct : mul₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [mul₇_fn]) (.cons .nil mul₇_body) (by simp)

/-- `let max a b = ...`, with its contract. -/
def max₁₃_fn : RecFun where
  name := ⟨13, "max"⟩
  recursive := false
  x := ⟨11, "a"⟩
  rest := [⟨12, "b"⟩]
  body := (.ite (.binop .lt (.var ⟨11, "a"⟩) (.var ⟨12, "b"⟩)) (.var ⟨12, "b"⟩) (.var ⟨11, "a"⟩))
  ρ := [(⟨7, "mul"⟩, mul₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₁₁ : Int) (b₁₂ : Int), arg0 = .int a₁₁ ∧ arg1 = .int b₁₂ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₁₁ : Int) (b₁₂ : Int) (r₁₄ : Int), arg0 = .int a₁₁ ∧ arg1 = .int b₁₂ ∧ res = .int r₁₄ ∧ ((r₁₄ ≥ a₁₁) ∧ (r₁₄ ≥ b₁₂))
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₁₃_body : max₁₃_fn.BodyOk .none [max₁₃_fn, mul₇_fn] := by
  intro va0 va1 μ ⟨a₁₁, b₁₂, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [max₁₃_fn, mul₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₁₃_correct : max₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₁₃_fn, mul₇_fn]) (.cons (.cons .nil mul₇_body) max₁₃_body) (by simp)

/-- `let max3 a b c = ...`, with its contract. -/
def max3₁₈_fn : RecFun where
  name := ⟨18, "max3"⟩
  recursive := false
  x := ⟨15, "a"⟩
  rest := [⟨16, "b"⟩, ⟨17, "c"⟩]
  body := (.app (.app (.var ⟨13, "max"⟩) (.app (.app (.var ⟨13, "max"⟩) (.var ⟨15, "a"⟩)) (.var ⟨16, "b"⟩))) (.var ⟨17, "c"⟩))
  ρ := [(⟨13, "max"⟩, max₁₃_fn.clos), (⟨7, "mul"⟩, mul₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (a₁₅ : Int) (b₁₆ : Int) (c₁₇ : Int), arg0 = .int a₁₅ ∧ arg1 = .int b₁₆ ∧ arg2 = .int c₁₇ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (a₁₅ : Int) (b₁₆ : Int) (c₁₇ : Int) (r₁₉ : Int), arg0 = .int a₁₅ ∧ arg1 = .int b₁₆ ∧ arg2 = .int c₁₇ ∧ res = .int r₁₉ ∧ ((r₁₉ ≥ a₁₅) ∧ ((r₁₉ ≥ b₁₆) ∧ (r₁₉ ≥ c₁₇)))
      | _, _, _, _ => False }

/-- The proof obligation of `max3`. If the proof fails, write one by hand. -/
theorem max3₁₈_body : max3₁₈_fn.BodyOk .none [max3₁₈_fn, max₁₃_fn, mul₇_fn] := by
  intro va0 va1 va2 μ ⟨a₁₅, b₁₆, c₁₇, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [max3₁₈_fn, max₁₃_fn, mul₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `max3` meets its contract: every call of `max3` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max3₁₈_correct : max3₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max3₁₈_fn, max₁₃_fn, mul₇_fn]) (.cons (.cons (.cons .nil mul₇_body) max₁₃_body) max3₁₈_body) (by simp)

/-- `let area w h = ...`, with its contract. -/
def area₂₂_fn : RecFun where
  name := ⟨22, "area"⟩
  recursive := false
  x := ⟨20, "w"⟩
  rest := [⟨21, "h"⟩]
  body := (.app (.app (.var ⟨7, "mul"⟩) (.app (.app (.var ⟨13, "max"⟩) (.var ⟨20, "w"⟩)) (.int 0))) (.var ⟨21, "h"⟩))
  ρ := [(⟨18, "max3"⟩, max3₁₈_fn.clos), (⟨13, "max"⟩, max₁₃_fn.clos), (⟨7, "mul"⟩, mul₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (w₂₀ : Int) (h₂₁ : Int), arg0 = .int w₂₀ ∧ arg1 = .int h₂₁ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (w₂₀ : Int) (h₂₁ : Int) (r₂₃ : Int), arg0 = .int w₂₀ ∧ arg1 = .int h₂₁ ∧ res = .int r₂₃ ∧ (r₂₃ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `area`. If the proof fails, write one by hand. -/
theorem area₂₂_body : area₂₂_fn.BodyOk .none [area₂₂_fn, max3₁₈_fn, max₁₃_fn, mul₇_fn] := by
  intro va0 va1 μ ⟨w₂₀, h₂₁, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [area₂₂_fn, max3₁₈_fn, max₁₃_fn, mul₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `area` meets its contract: every call of `area` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem area₂₂_correct : area₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [area₂₂_fn, max3₁₈_fn, max₁₃_fn, mul₇_fn]) (.cons (.cons (.cons (.cons .nil mul₇_body) max₁₃_body) max3₁₈_body) area₂₂_body) (by simp)

/-- The proof obligation of the top-level expression `((area (((max3 1) 5) 2)) 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [area₂₂_fn, max3₁₈_fn, max₁₃_fn, mul₇_fn] (.app (.app (.var ⟨22, "area"⟩) (.app (.app (.app (.var ⟨18, "max3"⟩) (.int 1)) (.int 5)) (.int 2))) (.int 3)) (fun _ _ => True) [(⟨22, "area"⟩, area₂₂_fn.clos), (⟨18, "max3"⟩, max3₁₈_fn.clos), (⟨13, "max"⟩, max₁₃_fn.clos), (⟨7, "mul"⟩, mul₇_fn.clos)] μ := by
  simp [area₂₂_fn, max3₁₈_fn, max₁₃_fn, mul₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `((area (((max3 1) 5) 2)) 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨22, "area"⟩) (.app (.app (.app (.var ⟨18, "max3"⟩) (.int 1)) (.int 5)) (.int 2))) (.int 3)) (fun _ _ => True) [(⟨22, "area"⟩, area₂₂_fn.clos), (⟨18, "max3"⟩, max3₁₈_fn.clos), (⟨13, "max"⟩, max₁₃_fn.clos), (⟨7, "mul"⟩, mul₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [area₂₂_fn, max3₁₈_fn, max₁₃_fn, mul₇_fn]) (.cons (.cons (.cons (.cons .nil mul₇_body) max₁₃_body) max3₁₈_body) area₂₂_body) (top1_wp μ)
