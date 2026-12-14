import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let abs x = ...`, without a contract: it gets the empty contract. Its proof
    says that `abs` doesn't fail on integers. -/
def abs₉_fn : RecFun where
  name := ⟨9, "abs"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.ite (.binop .lt (.var ⟨7, "x"⟩) (.int 0)) (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.var ⟨7, "x"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨7, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ ((-4611686018427387904) ≤ x₇) ∧ (x₇ ≤ 4611686018427387903)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (result₅ : Int), arg0 = .int x₇ ∧ res = .int result₅ ∧ ((-4611686018427387904) ≤ result₅) ∧ (result₅ ≤ 4611686018427387903)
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
def dist₁₃_fn : RecFun where
  name := ⟨13, "dist"⟩
  recursive := false
  x := ⟨10, "a"⟩
  rest := [⟨11, "b"⟩]
  body := (.app (.var ⟨9, "abs"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨10, "a"⟩) (.var ⟨11, "b"⟩)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨9, "abs"⟩, abs₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₁₀ : Int) (b₁₁ : Int), arg0 = .int a₁₀ ∧ arg1 = .int b₁₁ ∧ ((-4611686018427387904) ≤ a₁₀) ∧ (a₁₀ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₁₁) ∧ (b₁₁ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₁₀) ∧ ((a₁₀ ≤ 1000) ∧ (((0 - 1000) ≤ b₁₁) ∧ (b₁₁ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₁₀ : Int) (b₁₁ : Int) (r₁₄ : Int), arg0 = .int a₁₀ ∧ arg1 = .int b₁₁ ∧ res = .int r₁₄ ∧ ((-4611686018427387904) ≤ r₁₄) ∧ (r₁₄ ≤ 4611686018427387903) ∧ ((r₁₄ ≥ 0) ∧ ((r₁₄ = (a₁₀ - b₁₁)) ∨ (r₁₄ = (b₁₁ - a₁₀))))
      | _, _, _, _ => False }

/-- The proof obligation of `dist`. If the proof fails, write one by hand. -/
theorem dist₁₃_body : dist₁₃_fn.BodyOk .none [dist₁₃_fn, abs₉_fn] := by
  intro va0 va1 μ ⟨a₁₀, b₁₁, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [dist₁₃_fn, abs₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist₁₃_correct : dist₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist₁₃_fn, abs₉_fn]) (.cons (.cons .nil abs₉_body) dist₁₃_body) (by simp)

/-- `let close a b d = ...`, with its contract. -/
def close₁₈_fn : RecFun where
  name := ⟨18, "close"⟩
  recursive := false
  x := ⟨15, "a"⟩
  rest := [⟨16, "b"⟩, ⟨17, "d"⟩]
  body := (.assert (.bool false))
  ρ := [(⟨13, "dist"⟩, dist₁₃_fn.clos), (⟨9, "abs"⟩, abs₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (a₁₅ : Int) (b₁₆ : Int) (d₁₇ : Int), arg0 = .int a₁₅ ∧ arg1 = .int b₁₆ ∧ arg2 = .int d₁₇ ∧ (((0 - 1000) ≤ a₁₅) ∧ ((a₁₅ ≤ 1000) ∧ (((0 - 1000) ≤ b₁₆) ∧ (b₁₆ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (a₁₅ : Int) (b₁₆ : Int) (d₁₇ : Int) (r₁₉ : Bool), arg0 = .int a₁₅ ∧ arg1 = .int b₁₆ ∧ arg2 = .int d₁₇ ∧ res = .bool r₁₉ ∧ ((r₁₉ = true) ↔ (((a₁₅ - b₁₆) ≤ d₁₇) ∧ ((b₁₆ - a₁₅) ≤ d₁₇)))
      | _, _, _, _ => False }

/-- The proof obligation of `close`. If the proof fails, write one by hand. -/
theorem close₁₈_body : close₁₈_fn.BodyOk .none [close₁₈_fn, dist₁₃_fn, abs₉_fn] := by
  intro va0 va1 va2 μ ⟨a₁₅, b₁₆, d₁₇, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [close₁₈_fn, dist₁₃_fn, abs₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `close` meets its contract: every call of `close` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem close₁₈_correct : close₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [close₁₈_fn, dist₁₃_fn, abs₉_fn]) (.cons (.cons (.cons .nil abs₉_body) dist₁₃_body) close₁₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [close₁₈_fn, dist₁₃_fn, abs₉_fn] (.letin ⟨20, "_"⟩ (.ite (.app (.app (.app (.var ⟨18, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨18, "close"⟩, close₁₈_fn.clos), (⟨13, "dist"⟩, dist₁₃_fn.clos), (⟨9, "abs"⟩, abs₉_fn.clos)] μ := by
  simp [close₁₈_fn, dist₁₃_fn, abs₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨20, "_"⟩ (.ite (.app (.app (.app (.var ⟨18, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨18, "close"⟩, close₁₈_fn.clos), (⟨13, "dist"⟩, dist₁₃_fn.clos), (⟨9, "abs"⟩, abs₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [close₁₈_fn, dist₁₃_fn, abs₉_fn]) (.cons (.cons (.cons .nil abs₉_body) dist₁₃_body) close₁₈_body) (top1_wp μ)
