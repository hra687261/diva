import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let abs x = ...`, with its contract. -/
def abs₂_fn : RecFun where
  name := ⟨2, "abs"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨0, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ (x₀ > (0 - 10000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₃ : Int), arg0 = .int x₀ ∧ res = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ ((r₃ ≥ 0) ∧ ((r₃ = x₀) ∨ (r₃ = (0 - x₀))))
      | _, _, _, _ => False }

/-- The proof obligation of `abs`. If the proof fails, write one by hand. -/
theorem abs₂_body : abs₂_fn.BodyOk .none [abs₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  simp [abs₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `abs` meets its contract: every call of `abs` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem abs₂_correct : abs₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [abs₂_fn]) (.cons .nil abs₂_body) (by simp)

/-- `let dist a b = ...`, with its contract. -/
def dist₇_fn : RecFun where
  name := ⟨7, "dist"⟩
  recursive := false
  x := ⟨4, "a"⟩
  rest := [⟨5, "b"⟩]
  body := (.app (.var ⟨2, "abs"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨2, "abs"⟩, abs₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₄ : Int) (b₅ : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ ((-4611686018427387904) ≤ a₄) ∧ (a₄ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₅) ∧ (b₅ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₄) ∧ ((a₄ ≤ 1000) ∧ (((0 - 1000) ≤ b₅) ∧ (b₅ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₄ : Int) (b₅ : Int) (r₈ : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ res = .int r₈ ∧ ((-4611686018427387904) ≤ r₈) ∧ (r₈ ≤ 4611686018427387903) ∧ ((r₈ ≥ 0) ∧ ((r₈ = (a₄ - b₅)) ∨ (r₈ = (b₅ - a₄))))
      | _, _, _, _ => False }

/-- The proof obligation of `dist`. If the proof fails, write one by hand. -/
theorem dist₇_body : dist₇_fn.BodyOk .none [dist₇_fn, abs₂_fn] := by
  intro va0 va1 μ ⟨a₄, b₅, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [dist₇_fn, abs₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist₇_correct : dist₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist₇_fn, abs₂_fn]) (.cons (.cons .nil abs₂_body) dist₇_body) (by simp)

/-- `let close a b d = ...`, with its contract. -/
def close₁₂_fn : RecFun where
  name := ⟨12, "close"⟩
  recursive := false
  x := ⟨9, "a"⟩
  rest := [⟨10, "b"⟩, ⟨11, "d"⟩]
  body := (.binop .le (.app (.app (.var ⟨7, "dist"⟩) (.var ⟨9, "a"⟩)) (.var ⟨10, "b"⟩)) (.var ⟨11, "d"⟩))
  ρ := [(⟨7, "dist"⟩, dist₇_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (a₉ : Int) (b₁₀ : Int) (d₁₁ : Int), arg0 = .int a₉ ∧ arg1 = .int b₁₀ ∧ arg2 = .int d₁₁ ∧ ((-4611686018427387904) ≤ a₉) ∧ (a₉ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₁₀) ∧ (b₁₀ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ d₁₁) ∧ (d₁₁ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₉) ∧ ((a₉ ≤ 1000) ∧ (((0 - 1000) ≤ b₁₀) ∧ (b₁₀ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (a₉ : Int) (b₁₀ : Int) (d₁₁ : Int) (r₁₃ : Bool), arg0 = .int a₉ ∧ arg1 = .int b₁₀ ∧ arg2 = .int d₁₁ ∧ res = .bool r₁₃ ∧ ((r₁₃ = true) ↔ (((a₉ - b₁₀) ≤ d₁₁) ∧ ((b₁₀ - a₉) ≤ d₁₁)))
      | _, _, _, _ => False }

/-- The proof obligation of `close`. If the proof fails, write one by hand. -/
theorem close₁₂_body : close₁₂_fn.BodyOk .none [close₁₂_fn, dist₇_fn, abs₂_fn] := by
  intro va0 va1 va2 μ ⟨a₉, b₁₀, d₁₁, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [close₁₂_fn, dist₇_fn, abs₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `close` meets its contract: every call of `close` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem close₁₂_correct : close₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [close₁₂_fn, dist₇_fn, abs₂_fn]) (.cons (.cons (.cons .nil abs₂_body) dist₇_body) close₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [close₁₂_fn, dist₇_fn, abs₂_fn] (.letin ⟨14, "_"⟩ (.ite (.app (.app (.app (.var ⟨12, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨12, "close"⟩, close₁₂_fn.clos), (⟨7, "dist"⟩, dist₇_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)] μ := by
  simp [close₁₂_fn, dist₇_fn, abs₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨14, "_"⟩ (.ite (.app (.app (.app (.var ⟨12, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨12, "close"⟩, close₁₂_fn.clos), (⟨7, "dist"⟩, dist₇_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [close₁₂_fn, dist₇_fn, abs₂_fn]) (.cons (.cons (.cons .nil abs₂_body) dist₇_body) close₁₂_body) (top1_wp μ)
