import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let abs x = ...`, without a contract: it gets the empty contract. Its proof
    says that `abs` doesn't fail on integers. -/
def abs₈_fn : RecFun where
  name := ⟨8, "abs"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.ite (.binop .lt (.var ⟨6, "x"⟩) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.var ⟨6, "x"⟩)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨6, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ ((-4611686018427387904) ≤ x₆) ∧ (x₆ ≤ 4611686018427387903)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) (result₅ : Int), arg0 = .int x₆ ∧ res = .int result₅ ∧ ((-4611686018427387904) ≤ result₅) ∧ (result₅ ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The proof obligation of `abs`. If the proof fails, write one by hand. -/
theorem abs₈_body : abs₈_fn.BodyOk .none [abs₈_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [abs₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `abs` meets its contract: every call of `abs` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem abs₈_correct : abs₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [abs₈_fn]) (.cons .nil abs₈_body) (by simp)

/-- `let dist a b = ...`, with its contract. -/
def dist₁₂_fn : RecFun where
  name := ⟨12, "dist"⟩
  recursive := false
  x := ⟨9, "a"⟩
  rest := [⟨10, "b"⟩]
  body := (.app (.var ⟨8, "abs"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨9, "a"⟩) (.var ⟨10, "b"⟩)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨8, "abs"⟩, abs₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₉ : Int) (b₁₀ : Int), arg0 = .int a₉ ∧ arg1 = .int b₁₀ ∧ ((-4611686018427387904) ≤ a₉) ∧ (a₉ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₁₀) ∧ (b₁₀ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₉) ∧ ((a₉ ≤ 1000) ∧ (((0 - 1000) ≤ b₁₀) ∧ (b₁₀ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₉ : Int) (b₁₀ : Int) (r₁₃ : Int), arg0 = .int a₉ ∧ arg1 = .int b₁₀ ∧ res = .int r₁₃ ∧ ((-4611686018427387904) ≤ r₁₃) ∧ (r₁₃ ≤ 4611686018427387903) ∧ ((r₁₃ ≥ 0) ∧ ((r₁₃ = (a₉ - b₁₀)) ∨ (r₁₃ = (b₁₀ - a₉))))
      | _, _, _, _ => False }

/-- The proof obligation of `dist`. If the proof fails, write one by hand. -/
theorem dist₁₂_body : dist₁₂_fn.BodyOk .none [dist₁₂_fn, abs₈_fn] := by
  intro va0 va1 μ ⟨a₉, b₁₀, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [dist₁₂_fn, abs₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist₁₂_correct : dist₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist₁₂_fn, abs₈_fn]) (.cons (.cons .nil abs₈_body) dist₁₂_body) (by simp)

/-- `let close a b d = ...`, with its contract. -/
def close₁₇_fn : RecFun where
  name := ⟨17, "close"⟩
  recursive := false
  x := ⟨14, "a"⟩
  rest := [⟨15, "b"⟩, ⟨16, "d"⟩]
  body := (.assert (.bool false))
  ρ := [(⟨12, "dist"⟩, dist₁₂_fn.clos), (⟨8, "abs"⟩, abs₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (a₁₄ : Int) (b₁₅ : Int) (d₁₆ : Int), arg0 = .int a₁₄ ∧ arg1 = .int b₁₅ ∧ arg2 = .int d₁₆ ∧ (((0 - 1000) ≤ a₁₄) ∧ ((a₁₄ ≤ 1000) ∧ (((0 - 1000) ≤ b₁₅) ∧ (b₁₅ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (a₁₄ : Int) (b₁₅ : Int) (d₁₆ : Int) (r₁₈ : Bool), arg0 = .int a₁₄ ∧ arg1 = .int b₁₅ ∧ arg2 = .int d₁₆ ∧ res = .bool r₁₈ ∧ ((r₁₈ = true) ↔ (((a₁₄ - b₁₅) ≤ d₁₆) ∧ ((b₁₅ - a₁₄) ≤ d₁₆)))
      | _, _, _, _ => False }

/-- The proof obligation of `close`. If the proof fails, write one by hand. -/
theorem close₁₇_body : close₁₇_fn.BodyOk .none [close₁₇_fn, dist₁₂_fn, abs₈_fn] := by
  intro va0 va1 va2 μ ⟨a₁₄, b₁₅, d₁₆, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [close₁₇_fn, dist₁₂_fn, abs₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `close` meets its contract: every call of `close` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem close₁₇_correct : close₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [close₁₇_fn, dist₁₂_fn, abs₈_fn]) (.cons (.cons (.cons .nil abs₈_body) dist₁₂_body) close₁₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [close₁₇_fn, dist₁₂_fn, abs₈_fn] (.letin ⟨19, "_"⟩ (.ite (.app (.app (.app (.var ⟨17, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨17, "close"⟩, close₁₇_fn.clos), (⟨12, "dist"⟩, dist₁₂_fn.clos), (⟨8, "abs"⟩, abs₈_fn.clos)] μ := by
  simp [close₁₇_fn, dist₁₂_fn, abs₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨19, "_"⟩ (.ite (.app (.app (.app (.var ⟨17, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨17, "close"⟩, close₁₇_fn.clos), (⟨12, "dist"⟩, dist₁₂_fn.clos), (⟨8, "abs"⟩, abs₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [close₁₇_fn, dist₁₂_fn, abs₈_fn]) (.cons (.cons (.cons .nil abs₈_body) dist₁₂_body) close₁₇_body) (top1_wp μ)
