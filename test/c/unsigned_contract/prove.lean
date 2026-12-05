import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let digit x = ...`, with its contract. -/
def digit_fn : RecFun where
  name := "digit"
  f := none
  x := "x"
  body := (.binop .mod (.var "x") (.int 10))
  ρ := []
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (x : Int), arg₀ = .int x ∧ (isUInt32 x)
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (x : Int) (result : Int), arg₀ = .int x ∧ res₀ = .int result ∧ (isUInt32 result) ∧ (result < 10)
      | _, _, _, _ => False }

/-- The proof obligation of `digit`. If the proof fails, write one by hand. -/
theorem digit_body : digit_fn.BodyOk .none [] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [digit_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `digit` meets its contract: every call of `digit` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem digit_correct : digit_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := []) ⟨trivial, digit_body⟩

/-- `let dec x = ...`, with its contract. -/
def dec_fn : RecFun where
  name := "dec"
  f := none
  x := "x"
  body := (.binop .mod (.binop .add (.binop .sub (.var "x") (.int 1)) (.int 4294967296)) (.int 4294967296))
  ρ := [("digit", digit_fn.clos)]
  spec := {
    pre := fun
      | [arg₀], _ => ∃ (x : Int), arg₀ = .int x ∧ (isUInt32 x)
      | _, _ => False
    post := fun
      | [arg₀], _, res₀, _ => ∃ (x : Int) (result : Int), arg₀ = .int x ∧ res₀ = .int result ∧ (isUInt32 result) ∧ ((¬ (x > 0)) ∨ (result = (x - 1)))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec_body : dec_fn.BodyOk .none [digit_fn] := by
  intro va μ ⟨x, hva, hpre⟩
  subst hva
  simp [dec_fn, digit_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec_correct : dec_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [digit_fn]) ⟨⟨trivial, digit_body⟩, dec_body⟩

/-- The proof obligation of the top-level expression `(let %c = (digit (dec 0)) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dec_fn, digit_fn] (.letin "%c" (.app (.var "digit") (.app (.var "dec") (.int 0))) (.ite (.binop .le (.var "%c") (.int 2147483647)) (.var "%c") (.binop .sub (.var "%c") (.int 4294967296)))) (fun _ _ => True) [("dec", dec_fn.clos), ("digit", digit_fn.clos)] μ := by
  simp [dec_fn, digit_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(let %c = (digit (dec 0)) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin "%c" (.app (.var "digit") (.app (.var "dec") (.int 0))) (.ite (.binop .le (.var "%c") (.int 2147483647)) (.var "%c") (.binop .sub (.var "%c") (.int 4294967296)))) (fun _ _ => True) [("dec", dec_fn.clos), ("digit", digit_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dec_fn, digit_fn]) ⟨⟨trivial, digit_body⟩, dec_body⟩ (top1_wp μ)
