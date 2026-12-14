import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let abs x = ...`, with its contract. -/
def abs₉_fn : RecFun where
  name := ⟨9, "abs"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.ite (.binop .lt (.var ⟨7, "x"⟩) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.var ⟨7, "x"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨7, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ ((-4611686018427387904) ≤ x₇) ∧ (x₇ ≤ 4611686018427387903) ∧ (x₇ > (0 - 10000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (r₁₀ : Int), arg0 = .int x₇ ∧ res = .int r₁₀ ∧ ((-4611686018427387904) ≤ r₁₀) ∧ (r₁₀ ≤ 4611686018427387903) ∧ ((r₁₀ ≥ 0) ∧ ((r₁₀ = x₇) ∨ (r₁₀ = (0 - x₇))))
      | _, _, _, _ => False }

/-- The proof obligation of `abs`. If the proof fails, write one by hand. -/
theorem abs₉_body : abs₉_fn.BodyOk .none [abs₉_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [abs₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `abs` meets its contract: every call of `abs` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem abs₉_correct : abs₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [abs₉_fn]) (.cons .nil abs₉_body) (by simp)

/-- `let dist a b = ...`, with its contract. -/
def dist₁₄_fn : RecFun where
  name := ⟨14, "dist"⟩
  recursive := false
  x := ⟨11, "a"⟩
  rest := [⟨12, "b"⟩]
  body := (.app (.var ⟨9, "abs"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨11, "a"⟩) (.var ⟨12, "b"⟩)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨9, "abs"⟩, abs₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₁₁ : Int) (b₁₂ : Int), arg0 = .int a₁₁ ∧ arg1 = .int b₁₂ ∧ ((-4611686018427387904) ≤ a₁₁) ∧ (a₁₁ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₁₂) ∧ (b₁₂ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₁₁) ∧ ((a₁₁ ≤ 1000) ∧ (((0 - 1000) ≤ b₁₂) ∧ (b₁₂ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₁₁ : Int) (b₁₂ : Int) (r₁₅ : Int), arg0 = .int a₁₁ ∧ arg1 = .int b₁₂ ∧ res = .int r₁₅ ∧ ((-4611686018427387904) ≤ r₁₅) ∧ (r₁₅ ≤ 4611686018427387903) ∧ ((r₁₅ ≥ 0) ∧ ((r₁₅ = (a₁₁ - b₁₂)) ∨ (r₁₅ = (b₁₂ - a₁₁))))
      | _, _, _, _ => False }

/-- The proof obligation of `dist`. If the proof fails, write one by hand. -/
theorem dist₁₄_body : dist₁₄_fn.BodyOk .none [dist₁₄_fn, abs₉_fn] := by
  intro va0 va1 μ ⟨a₁₁, b₁₂, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [dist₁₄_fn, abs₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist₁₄_correct : dist₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist₁₄_fn, abs₉_fn]) (.cons (.cons .nil abs₉_body) dist₁₄_body) (by simp)

/-- `let close a b d = ...`, with its contract. -/
def close₁₉_fn : RecFun where
  name := ⟨19, "close"⟩
  recursive := false
  x := ⟨16, "a"⟩
  rest := [⟨17, "b"⟩, ⟨18, "d"⟩]
  body := (.binop .le (.app (.app (.var ⟨14, "dist"⟩) (.var ⟨16, "a"⟩)) (.var ⟨17, "b"⟩)) (.var ⟨18, "d"⟩))
  ρ := [(⟨14, "dist"⟩, dist₁₄_fn.clos), (⟨9, "abs"⟩, abs₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (a₁₆ : Int) (b₁₇ : Int) (d₁₈ : Int), arg0 = .int a₁₆ ∧ arg1 = .int b₁₇ ∧ arg2 = .int d₁₈ ∧ ((-4611686018427387904) ≤ a₁₆) ∧ (a₁₆ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₁₇) ∧ (b₁₇ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ d₁₈) ∧ (d₁₈ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₁₆) ∧ ((a₁₆ ≤ 1000) ∧ (((0 - 1000) ≤ b₁₇) ∧ (b₁₇ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (a₁₆ : Int) (b₁₇ : Int) (d₁₈ : Int) (r₂₀ : Bool), arg0 = .int a₁₆ ∧ arg1 = .int b₁₇ ∧ arg2 = .int d₁₈ ∧ res = .bool r₂₀ ∧ ((r₂₀ = true) ↔ (((a₁₆ - b₁₇) ≤ d₁₈) ∧ ((b₁₇ - a₁₆) ≤ d₁₈)))
      | _, _, _, _ => False }

/-- The proof obligation of `close`. If the proof fails, write one by hand. -/
theorem close₁₉_body : close₁₉_fn.BodyOk .none [close₁₉_fn, dist₁₄_fn, abs₉_fn] := by
  intro va0 va1 va2 μ ⟨a₁₆, b₁₇, d₁₈, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [close₁₉_fn, dist₁₄_fn, abs₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `close` meets its contract: every call of `close` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem close₁₉_correct : close₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [close₁₉_fn, dist₁₄_fn, abs₉_fn]) (.cons (.cons (.cons .nil abs₉_body) dist₁₄_body) close₁₉_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [close₁₉_fn, dist₁₄_fn, abs₉_fn] (.letin ⟨21, "_"⟩ (.ite (.app (.app (.app (.var ⟨19, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨19, "close"⟩, close₁₉_fn.clos), (⟨14, "dist"⟩, dist₁₄_fn.clos), (⟨9, "abs"⟩, abs₉_fn.clos)] μ := by
  simp [close₁₉_fn, dist₁₄_fn, abs₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨21, "_"⟩ (.ite (.app (.app (.app (.var ⟨19, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨19, "close"⟩, close₁₉_fn.clos), (⟨14, "dist"⟩, dist₁₄_fn.clos), (⟨9, "abs"⟩, abs₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [close₁₉_fn, dist₁₄_fn, abs₉_fn]) (.cons (.cons (.cons .nil abs₉_body) dist₁₄_body) close₁₉_body) (top1_wp μ)
