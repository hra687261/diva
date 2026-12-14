import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let abs x = ...`, with its contract. -/
def abs₁₀_fn : RecFun where
  name := ⟨10, "abs"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.ite (.binop .lt (.var ⟨8, "x"⟩) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨8, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ ((-4611686018427387904) ≤ x₈) ∧ (x₈ ≤ 4611686018427387903) ∧ (x₈ > (0 - 10000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (r₁₁ : Int), arg0 = .int x₈ ∧ res = .int r₁₁ ∧ ((-4611686018427387904) ≤ r₁₁) ∧ (r₁₁ ≤ 4611686018427387903) ∧ ((r₁₁ ≥ 0) ∧ ((r₁₁ = x₈) ∨ (r₁₁ = (0 - x₈))))
      | _, _, _, _ => False }

/-- The proof obligation of `abs`. If the proof fails, write one by hand. -/
theorem abs₁₀_body : abs₁₀_fn.BodyOk .none [abs₁₀_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [abs₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `abs` meets its contract: every call of `abs` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem abs₁₀_correct : abs₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [abs₁₀_fn]) (.cons .nil abs₁₀_body) (by simp)

/-- `let dist a b = ...`, with its contract. -/
def dist₁₅_fn : RecFun where
  name := ⟨15, "dist"⟩
  recursive := false
  x := ⟨12, "a"⟩
  rest := [⟨13, "b"⟩]
  body := (.app (.var ⟨10, "abs"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨12, "a"⟩) (.var ⟨13, "b"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨10, "abs"⟩, abs₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₁₂ : Int) (b₁₃ : Int), arg0 = .int a₁₂ ∧ arg1 = .int b₁₃ ∧ ((-4611686018427387904) ≤ a₁₂) ∧ (a₁₂ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₁₃) ∧ (b₁₃ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₁₂) ∧ ((a₁₂ ≤ 1000) ∧ (((0 - 1000) ≤ b₁₃) ∧ (b₁₃ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₁₂ : Int) (b₁₃ : Int) (r₁₆ : Int), arg0 = .int a₁₂ ∧ arg1 = .int b₁₃ ∧ res = .int r₁₆ ∧ ((-4611686018427387904) ≤ r₁₆) ∧ (r₁₆ ≤ 4611686018427387903) ∧ ((r₁₆ ≥ 0) ∧ ((r₁₆ = (a₁₂ - b₁₃)) ∨ (r₁₆ = (b₁₃ - a₁₂))))
      | _, _, _, _ => False }

/-- The proof obligation of `dist`. If the proof fails, write one by hand. -/
theorem dist₁₅_body : dist₁₅_fn.BodyOk .none [dist₁₅_fn, abs₁₀_fn] := by
  intro va0 va1 μ ⟨a₁₂, b₁₃, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [dist₁₅_fn, abs₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist₁₅_correct : dist₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist₁₅_fn, abs₁₀_fn]) (.cons (.cons .nil abs₁₀_body) dist₁₅_body) (by simp)

/-- `let close a b d = ...`, with its contract. -/
def close₂₀_fn : RecFun where
  name := ⟨20, "close"⟩
  recursive := false
  x := ⟨17, "a"⟩
  rest := [⟨18, "b"⟩, ⟨19, "d"⟩]
  body := (.binop .le (.app (.app (.var ⟨15, "dist"⟩) (.var ⟨17, "a"⟩)) (.var ⟨18, "b"⟩)) (.var ⟨19, "d"⟩))
  ρ := [(⟨15, "dist"⟩, dist₁₅_fn.clos), (⟨10, "abs"⟩, abs₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (a₁₇ : Int) (b₁₈ : Int) (d₁₉ : Int), arg0 = .int a₁₇ ∧ arg1 = .int b₁₈ ∧ arg2 = .int d₁₉ ∧ ((-4611686018427387904) ≤ a₁₇) ∧ (a₁₇ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₁₈) ∧ (b₁₈ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ d₁₉) ∧ (d₁₉ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₁₇) ∧ ((a₁₇ ≤ 1000) ∧ (((0 - 1000) ≤ b₁₈) ∧ (b₁₈ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (a₁₇ : Int) (b₁₈ : Int) (d₁₉ : Int) (r₂₁ : Bool), arg0 = .int a₁₇ ∧ arg1 = .int b₁₈ ∧ arg2 = .int d₁₉ ∧ res = .bool r₂₁ ∧ ((r₂₁ = true) ↔ (((a₁₇ - b₁₈) ≤ d₁₉) ∧ ((b₁₈ - a₁₇) ≤ d₁₉)))
      | _, _, _, _ => False }

/-- The proof obligation of `close`. If the proof fails, write one by hand. -/
theorem close₂₀_body : close₂₀_fn.BodyOk .none [close₂₀_fn, dist₁₅_fn, abs₁₀_fn] := by
  intro va0 va1 va2 μ ⟨a₁₇, b₁₈, d₁₉, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [close₂₀_fn, dist₁₅_fn, abs₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `close` meets its contract: every call of `close` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem close₂₀_correct : close₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [close₂₀_fn, dist₁₅_fn, abs₁₀_fn]) (.cons (.cons (.cons .nil abs₁₀_body) dist₁₅_body) close₂₀_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [close₂₀_fn, dist₁₅_fn, abs₁₀_fn] (.letin ⟨22, "_"⟩ (.ite (.app (.app (.app (.var ⟨20, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨20, "close"⟩, close₂₀_fn.clos), (⟨15, "dist"⟩, dist₁₅_fn.clos), (⟨10, "abs"⟩, abs₁₀_fn.clos)] μ := by
  simp [close₂₀_fn, dist₁₅_fn, abs₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨22, "_"⟩ (.ite (.app (.app (.app (.var ⟨20, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨20, "close"⟩, close₂₀_fn.clos), (⟨15, "dist"⟩, dist₁₅_fn.clos), (⟨10, "abs"⟩, abs₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [close₂₀_fn, dist₁₅_fn, abs₁₀_fn]) (.cons (.cons (.cons .nil abs₁₀_body) dist₁₅_body) close₂₀_body) (top1_wp μ)
