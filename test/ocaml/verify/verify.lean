import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let abs x = ...`, with its contract. -/
def abs_fn : RecFun where
  name := "abs"
  f := none
  x := "x"
  body := (.ite (.binop .lt (.var "x") (.int 0)) (.letin "%r" (.binop .sub (.int 0) (.var "x")) (.letin "_" (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var "%r")) (.binop .le (.var "%r") (.int 4611686018427387903)) (.bool false))) (.var "%r"))) (.var "x"))
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (x : Int), arg₀ = .int x ∧ (x > (0 - 10000))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (x : Int) (r : Int), arg₀ = .int x ∧ res₀ = .int r ∧ ((r ≥ 0) ∧ ((r = x) ∨ (r = (0 - x))))
      | _, _, _, _ => False }

/-- The proof obligation of `abs`. If the proof fails, write one by hand. -/
theorem abs_body : abs_fn.BodyOk .none [] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [abs_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `abs` meets its contract: every call of `abs` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem abs_correct : abs_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, abs_body⟩

/-- `let dist a b = ...`, with its contract. -/
def dist_fn : RecFun where
  name := "dist"
  f := none
  x := "a"
  rest := ["b"]
  body := (.app (.var "abs") (.letin "%r" (.binop .sub (.var "a") (.var "b")) (.letin "_" (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var "%r")) (.binop .le (.var "%r") (.int 4611686018427387903)) (.bool false))) (.var "%r"))))
  ρ := [("abs", abs_fn.clos)]
  spec := {
    pre := fun
      | [arg₀, arg₁], _ => ∃ (a : Int) (b : Int), arg₀ = .int a ∧ arg₁ = .int b ∧ (((0 - 1000) ≤ a) ∧ ((a ≤ 1000) ∧ (((0 - 1000) ≤ b) ∧ (b ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg₀, arg₁], _, res₀, _ => ∃ (a : Int) (b : Int) (r : Int), arg₀ = .int a ∧ arg₁ = .int b ∧ res₀ = .int r ∧ ((r ≥ 0) ∧ ((r = (a - b)) ∨ (r = (b - a))))
      | _, _, _, _ => False }

/-- The proof obligation of `dist`. If the proof fails, write one by hand. -/
theorem dist_body : dist_fn.BodyOk .none [abs_fn] := by
  intro va₀ va₁ μ ⟨a, b, hva₀, hva₁, hpre⟩
  subst hva₀ hva₁
  simp [dist_fn, abs_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist_correct : dist_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [abs_fn]) ⟨⟨trivial, abs_body⟩, dist_body⟩

/-- `let close a b d = ...`, with its contract. -/
def close_fn : RecFun where
  name := "close"
  f := none
  x := "a"
  rest := ["b", "d"]
  body := (.binop .le (.app (.app (.var "dist") (.var "a")) (.var "b")) (.var "d"))
  ρ := [("dist", dist_fn.clos), ("abs", abs_fn.clos)]
  spec := {
    pre := fun
      | [arg₀, arg₁, arg₂], _ => ∃ (a : Int) (b : Int) (d : Int), arg₀ = .int a ∧ arg₁ = .int b ∧ arg₂ = .int d ∧ (((0 - 1000) ≤ a) ∧ ((a ≤ 1000) ∧ (((0 - 1000) ≤ b) ∧ (b ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg₀, arg₁, arg₂], _, res₀, _ => ∃ (a : Int) (b : Int) (d : Int) (r : Bool), arg₀ = .int a ∧ arg₁ = .int b ∧ arg₂ = .int d ∧ res₀ = .bool r ∧ ((r = true) ↔ (((a - b) ≤ d) ∧ ((b - a) ≤ d)))
      | _, _, _, _ => False }

/-- The proof obligation of `close`. If the proof fails, write one by hand. -/
theorem close_body : close_fn.BodyOk .none [dist_fn, abs_fn] := by
  intro va₀ va₁ va₂ μ ⟨a, b, d, hva₀, hva₁, hva₂, hpre⟩
  subst hva₀ hva₁ hva₂
  simp [close_fn, dist_fn, abs_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `close` meets its contract: every call of `close` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem close_correct : close_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist_fn, abs_fn]) ⟨⟨⟨trivial, abs_body⟩, dist_body⟩, close_body⟩

/-- The proof obligation of the top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [close_fn, dist_fn, abs_fn] (.letin "_" (.ite (.app (.app (.app (.var "close") (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [("close", close_fn.clos), ("dist", dist_fn.clos), ("abs", abs_fn.clos)] μ := by
  simp [close_fn, dist_fn, abs_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin "_" (.ite (.app (.app (.app (.var "close") (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [("close", close_fn.clos), ("dist", dist_fn.clos), ("abs", abs_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [close_fn, dist_fn, abs_fn]) ⟨⟨⟨trivial, abs_body⟩, dist_body⟩, close_body⟩ (top1_wp μ)
