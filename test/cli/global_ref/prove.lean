import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let add x = ...`, with its contract. -/
def add_fn : RecFun where
  name := "add"
  f := none
  x := "x"
  body := (.letin "_" (.assign (.var "total") (.binop .add (.deref (.var "total")) (.var "x"))) (.deref (.var "total")))
  ρ := [("total", (.ref 0))]
  spec := {
    pre := fun
      | [arg₀], μ => ∃ (x : Int) (total : Int), μ[0]? = some [.int total] ∧ arg₀ = .int x ∧ ((0 ≤ x) ∧ (0 ≤ total))
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, μ' => ∃ (x : Int) (result : Int) (total : Int), μ'[0]? = some [.int total] ∧ arg₀ = .int x ∧ res₀ = .int result ∧ ((result = total) ∧ (total ≥ x))
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add_body : add_fn.BodyOk .none [] := by
  intro va μ ⟨x, total, hg₀, hva, hpre⟩
  subst hva
  simp [add_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, hg₀] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add_correct : add_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, add_body⟩

/-- `let double x = ...`, with its contract. -/
def double_fn : RecFun where
  name := "double"
  f := none
  x := "x"
  body := (.binop .mul (.int 2) (.var "x"))
  ρ := [("add", add_fn.clos), ("total", (.ref 0))]
  spec := {
    pre := fun
      | [arg₀], μ => ∃ (x : Int) (total : Int), μ[0]? = some [.int total] ∧ arg₀ = .int x ∧ True
      | _, _ => False
    post := fun
      | [arg₀], μ, res₀, μ' => ∃ (x : Int) (result : Int) (total : Int), μ'[0]? = some [.int total] ∧ μ'[0]? = μ[0]? ∧ arg₀ = .int x ∧ res₀ = .int result ∧ (result = (2 * x))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double_body : double_fn.BodyOk .none [add_fn] := by
  intro va μ ⟨x, total, hg₀, hva, hpre⟩
  subst hva
  simp [double_fn, add_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, hg₀] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double_correct : double_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add_fn]) ⟨⟨trivial, add_body⟩, double_body⟩

/-- The proof obligation of the top-level expression `(let _ = (add 5) in (let _ = (double 3) in (add 1)))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [double_fn, add_fn] (.letin "_" (.app (.var "add") (.int 5)) (.letin "_" (.app (.var "double") (.int 3)) (.app (.var "add") (.int 1)))) (fun _ _ => True) [("double", double_fn.clos), ("add", add_fn.clos), ("total", (.ref 0))] [[(.int 0)]] := by
  simp [double_fn, add_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(let _ = (add 5) in (let _ = (double 3) in (add 1)))` runs without error. -/
theorem top1_safe : Holds (.letin "_" (.app (.var "add") (.int 5)) (.letin "_" (.app (.var "double") (.int 3)) (.app (.var "add") (.int 1)))) (fun _ _ => True) [("double", double_fn.clos), ("add", add_fn.clos), ("total", (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [double_fn, add_fn]) ⟨⟨trivial, add_body⟩, double_body⟩ top1_wp
