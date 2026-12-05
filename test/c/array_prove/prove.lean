import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let f x = ...`, with its contract. -/
def f_fn : RecFun where
  name := "f"
  f := none
  x := "x"
  body := (.letin "a" (.alloc 0 (.int 3) (.int 0)) (.letin "_" (.set (.var "a") (.int 0) (.int 1)) (.letin "_" (.set (.var "a") (.int 1) (.int 2)) (.letin "_" (.set (.var "a") (.int 2) (.int 3)) (.letin "_" (.letin "%i" (.int 1) (.set (.var "a") (.var "%i") (.var "x"))) (.letin "%r" (.binop .add (.get (.var "a") (.int 0)) (.get (.var "a") (.int 1))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))))))))
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (x : Int), arg₀ = .int x ∧ (isSInt32 x) ∧ ((0 ≤ x) ∧ (x < 100))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (x : Int) (result : Int), arg₀ = .int x ∧ res₀ = .int result ∧ (isSInt32 result) ∧ (result = (1 + x))
      | _, _, _, _ => False }

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f_body : f_fn.BodyOk .none [] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [f_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f_correct : f_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, f_body⟩

/-- `let g i = ...`, with its contract. -/
def g_fn : RecFun where
  name := "g"
  f := none
  x := "i"
  body := (.letin "a" (.alloc 0 (.int 3) (.int 0)) (.letin "_" (.letin "%i" (.var "i") (.set (.var "a") (.var "%i") (.int 7))) (.get (.var "a") (.var "i"))))
  ρ := [("f", f_fn.clos)]
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (i : Int), arg₀ = .int i ∧ (isSInt32 i) ∧ ((0 ≤ i) ∧ (i < 3))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (i : Int) (result : Int), arg₀ = .int i ∧ res₀ = .int result ∧ (isSInt32 result) ∧ (result = 7)
      | _, _, _, _ => False }

/-- The proof obligation of `g`. If the proof fails, write one by hand. -/
theorem g_body : g_fn.BodyOk .none [f_fn] := by
  intro va μ ⟨i, hva, hpre⟩
  subst hva
  simp [g_fn, f_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `g` meets its contract: every call of `g` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem g_correct : g_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f_fn]) ⟨⟨trivial, f_body⟩, g_body⟩

/-- `let h i = ...`, with its contract. -/
def h_fn : RecFun where
  name := "h"
  f := none
  x := "i"
  body := (.letin "a" (.alloc 0 (.int 3) (.int 0)) (.letin "_" (.set (.var "a") (.int 0) (.int 0)) (.letin "_" (.set (.var "a") (.int 1) (.int 0)) (.letin "_" (.set (.var "a") (.int 2) (.int 0)) (.get (.var "a") (.var "i"))))))
  ρ := [("g", g_fn.clos), ("f", f_fn.clos)]
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (i : Int), arg₀ = .int i ∧ (isSInt32 i) ∧ ((0 ≤ i) ∧ (i ≤ 3))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (i : Int) (result : Int), arg₀ = .int i ∧ res₀ = .int result ∧ (isSInt32 result) ∧ (result = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `h`. If the proof fails, write one by hand. -/
theorem h_body : h_fn.BodyOk .none [g_fn, f_fn] := by
  intro va μ ⟨i, hva, hpre⟩
  subst hva
  simp [h_fn, g_fn, f_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `h` meets its contract: every call of `h` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem h_correct : h_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [g_fn, f_fn]) ⟨⟨⟨trivial, f_body⟩, g_body⟩, h_body⟩

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [h_fn, g_fn, f_fn] (.letin "%r" (.binop .add (.letin "%r" (.binop .add (.app (.var "f") (.int 1)) (.app (.var "g") (.int 2))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "h") (.int 0))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (fun _ _ => True) [("h", h_fn.clos), ("g", g_fn.clos), ("f", f_fn.clos)] μ := by
  simp [h_fn, g_fn, f_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((f 1) + (g 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (h 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin "%r" (.binop .add (.letin "%r" (.binop .add (.app (.var "f") (.int 1)) (.app (.var "g") (.int 2))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (.app (.var "h") (.int 0))) (.letin "_" (.assert (.ite (.binop .le (.int (-2147483648)) (.var "%r")) (.binop .le (.var "%r") (.int 2147483647)) (.bool false))) (.var "%r"))) (fun _ _ => True) [("h", h_fn.clos), ("g", g_fn.clos), ("f", f_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [h_fn, g_fn, f_fn]) ⟨⟨⟨trivial, f_body⟩, g_body⟩, h_body⟩ (top1_wp μ)
