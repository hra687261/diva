import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Lib.next x = ...`, with its contract. -/
def Lib.next₁₀_fn : RecFun where
  name := ⟨10, "Lib.next"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "x"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨7, "Lib.total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₈ : Int) («Lib.total₇» : Int), μ[0]? = some [.int «Lib.total₇»] ∧ arg0 = .int x₈ ∧ ((-4611686018427387904) ≤ x₈) ∧ (x₈ ≤ 4611686018427387903) ∧ ((0 ≤ x₈) ∧ (x₈ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₈ : Int) (r₁₁ : Int) («Lib.total₇» : Int), μ'[0]? = some [.int «Lib.total₇»] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₈ ∧ res = .int r₁₁ ∧ ((-4611686018427387904) ≤ r₁₁) ∧ (r₁₁ ≤ 4611686018427387903) ∧ (r₁₁ = (x₈ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `Lib.next`. If the proof fails, write one by hand. -/
theorem Lib.next₁₀_body : Lib.next₁₀_fn.BodyOk .none [Lib.next₁₀_fn] := by
  intro va μ ⟨x₈, «Lib.total₇», hg0, hva, hpre⟩
  subst hva
  simp [Lib.next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `Lib.next` meets its contract: every call of `Lib.next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.next₁₀_correct : Lib.next₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.next₁₀_fn]) (.cons .nil Lib.next₁₀_body) (by simp)

/-- `Lib.add`, which has no contract. -/
def Lib.add₁₇_val : Value := .clos [] ⟨12, "x"⟩ (.letin ⟨16, "_"⟩ (.assign (.var ⟨7, "Lib.total"⟩) (.letin ⟨13, "%t2"⟩ (.app (.var ⟨10, "Lib.next"⟩) (.var ⟨12, "x"⟩)) (.letin ⟨14, "%t1"⟩ (.deref (.var ⟨7, "Lib.total"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨14, "%t1"⟩) (.var ⟨13, "%t2"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))) (.deref (.var ⟨7, "Lib.total"⟩))) [(⟨10, "Lib.next"⟩, Lib.next₁₀_fn.clos), (⟨7, "Lib.total"⟩, (.ref 0))]

/-- `let twice x = ...`, with its contract. -/
def twice₁₉_fn : RecFun where
  name := ⟨19, "twice"⟩
  recursive := false
  x := ⟨18, "x"⟩
  body := (.app (.var ⟨10, "Lib.next"⟩) (.app (.var ⟨10, "Lib.next"⟩) (.var ⟨18, "x"⟩)))
  ρ := [(⟨17, "Lib.add"⟩, Lib.add₁₇_val), (⟨10, "Lib.next"⟩, Lib.next₁₀_fn.clos), (⟨7, "Lib.total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁₈ : Int) («Lib.total₇» : Int), μ[0]? = some [.int «Lib.total₇»] ∧ arg0 = .int x₁₈ ∧ ((-4611686018427387904) ≤ x₁₈) ∧ (x₁₈ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₈) ∧ (x₁₈ < 50))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁₈ : Int) (r₂₀ : Int) («Lib.total₇» : Int), μ'[0]? = some [.int «Lib.total₇»] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁₈ ∧ res = .int r₂₀ ∧ ((-4611686018427387904) ≤ r₂₀) ∧ (r₂₀ ≤ 4611686018427387903) ∧ (r₂₀ = (x₁₈ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₉_body : twice₁₉_fn.BodyOk .none [twice₁₉_fn, Lib.next₁₀_fn] := by
  intro va μ ⟨x₁₈, «Lib.total₇», hg0, hva, hpre⟩
  subst hva
  simp [twice₁₉_fn, Lib.add₁₇_val, Lib.next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₉_correct : twice₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₁₉_fn, Lib.next₁₀_fn]) (.cons (.cons .nil Lib.next₁₀_body) twice₁₉_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (let %t4 = !Lib.total in (let %t3 = (twice 4) in (let %r = (%t3 + %t4) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ())`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [twice₁₉_fn, Lib.next₁₀_fn] (.letin ⟨24, "_"⟩ (.letin ⟨21, "%t4"⟩ (.deref (.var ⟨7, "Lib.total"⟩)) (.letin ⟨22, "%t3"⟩ (.app (.var ⟨19, "twice"⟩) (.int 4)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨22, "%t3"⟩) (.var ⟨21, "%t4"⟩)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit) (fun _ _ => True) [(⟨19, "twice"⟩, twice₁₉_fn.clos), (⟨17, "Lib.add"⟩, Lib.add₁₇_val), (⟨10, "Lib.next"⟩, Lib.next₁₀_fn.clos), (⟨7, "Lib.total"⟩, (.ref 0))] [[(.int 0)]] := by
  simp [twice₁₉_fn, Lib.add₁₇_val, Lib.next₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (let %t4 = !Lib.total in (let %t3 = (twice 4) in (let %r = (%t3 + %t4) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ())` runs without error. -/
theorem top1_safe : Holds (.letin ⟨24, "_"⟩ (.letin ⟨21, "%t4"⟩ (.deref (.var ⟨7, "Lib.total"⟩)) (.letin ⟨22, "%t3"⟩ (.app (.var ⟨19, "twice"⟩) (.int 4)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨22, "%t3"⟩) (.var ⟨21, "%t4"⟩)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit) (fun _ _ => True) [(⟨19, "twice"⟩, twice₁₉_fn.clos), (⟨17, "Lib.add"⟩, Lib.add₁₇_val), (⟨10, "Lib.next"⟩, Lib.next₁₀_fn.clos), (⟨7, "Lib.total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [twice₁₉_fn, Lib.next₁₀_fn]) (.cons (.cons .nil Lib.next₁₀_body) twice₁₉_body) top1_wp
