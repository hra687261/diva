import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Lib.next x = ...`, with its contract. -/
def Lib.next₃_fn : RecFun where
  name := ⟨3, "Lib.next"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "x"⟩) (.int 1)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "Lib.total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁ : Int) («Lib.total₀» : Int), μ[0]? = some [.int «Lib.total₀»] ∧ arg0 = .int x₁ ∧ ((-4611686018427387904) ≤ x₁) ∧ (x₁ ≤ 4611686018427387903) ∧ ((0 ≤ x₁) ∧ (x₁ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁ : Int) (r₄ : Int) («Lib.total₀» : Int), μ'[0]? = some [.int «Lib.total₀»] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁ ∧ res = .int r₄ ∧ ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ (r₄ = (x₁ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `Lib.next`. If the proof fails, write one by hand. -/
theorem Lib.next₃_body : Lib.next₃_fn.BodyOk .none [Lib.next₃_fn] := by
  intro va μ ⟨x₁, «Lib.total₀», hg0, hva, hpre⟩
  subst hva
  simp [Lib.next₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `Lib.next` meets its contract: every call of `Lib.next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.next₃_correct : Lib.next₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.next₃_fn]) (.cons .nil Lib.next₃_body) (by simp)

/-- `Lib.add`, which has no contract. -/
def Lib.add₁₀_val : Value := .clos [] ⟨5, "x"⟩ (.letin ⟨9, "_"⟩ (.assign (.var ⟨0, "Lib.total"⟩) (.letin ⟨6, "%t2"⟩ (.app (.var ⟨3, "Lib.next"⟩) (.var ⟨5, "x"⟩)) (.letin ⟨7, "%t1"⟩ (.deref (.var ⟨0, "Lib.total"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨7, "%t1"⟩) (.var ⟨6, "%t2"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))) (.deref (.var ⟨0, "Lib.total"⟩))) [(⟨3, "Lib.next"⟩, Lib.next₃_fn.clos), (⟨0, "Lib.total"⟩, (.ref 0))]

/-- `let twice x = ...`, with its contract. -/
def twice₁₂_fn : RecFun where
  name := ⟨12, "twice"⟩
  recursive := false
  x := ⟨11, "x"⟩
  body := (.app (.var ⟨3, "Lib.next"⟩) (.app (.var ⟨3, "Lib.next"⟩) (.var ⟨11, "x"⟩)))
  ρ := [(⟨10, "Lib.add"⟩, Lib.add₁₀_val), (⟨3, "Lib.next"⟩, Lib.next₃_fn.clos), (⟨0, "Lib.total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁₁ : Int) («Lib.total₀» : Int), μ[0]? = some [.int «Lib.total₀»] ∧ arg0 = .int x₁₁ ∧ ((-4611686018427387904) ≤ x₁₁) ∧ (x₁₁ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₁) ∧ (x₁₁ < 50))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁₁ : Int) (r₁₃ : Int) («Lib.total₀» : Int), μ'[0]? = some [.int «Lib.total₀»] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁₁ ∧ res = .int r₁₃ ∧ ((-4611686018427387904) ≤ r₁₃) ∧ (r₁₃ ≤ 4611686018427387903) ∧ (r₁₃ = (x₁₁ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₂_body : twice₁₂_fn.BodyOk .none [twice₁₂_fn, Lib.next₃_fn] := by
  intro va μ ⟨x₁₁, «Lib.total₀», hg0, hva, hpre⟩
  subst hva
  simp [twice₁₂_fn, Lib.add₁₀_val, Lib.next₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₂_correct : twice₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₁₂_fn, Lib.next₃_fn]) (.cons (.cons .nil Lib.next₃_body) twice₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (let %t4 = !Lib.total in (let %t3 = (twice 4) in (let %r = (%t3 + %t4) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ())`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [twice₁₂_fn, Lib.next₃_fn] (.letin ⟨17, "_"⟩ (.letin ⟨14, "%t4"⟩ (.deref (.var ⟨0, "Lib.total"⟩)) (.letin ⟨15, "%t3"⟩ (.app (.var ⟨12, "twice"⟩) (.int 4)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "%t3"⟩) (.var ⟨14, "%t4"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit) (fun _ _ => True) [(⟨12, "twice"⟩, twice₁₂_fn.clos), (⟨10, "Lib.add"⟩, Lib.add₁₀_val), (⟨3, "Lib.next"⟩, Lib.next₃_fn.clos), (⟨0, "Lib.total"⟩, (.ref 0))] [[(.int 0)]] := by
  simp [twice₁₂_fn, Lib.add₁₀_val, Lib.next₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (let %t4 = !Lib.total in (let %t3 = (twice 4) in (let %r = (%t3 + %t4) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ())` runs without error. -/
theorem top1_safe : Holds (.letin ⟨17, "_"⟩ (.letin ⟨14, "%t4"⟩ (.deref (.var ⟨0, "Lib.total"⟩)) (.letin ⟨15, "%t3"⟩ (.app (.var ⟨12, "twice"⟩) (.int 4)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "%t3"⟩) (.var ⟨14, "%t4"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit) (fun _ _ => True) [(⟨12, "twice"⟩, twice₁₂_fn.clos), (⟨10, "Lib.add"⟩, Lib.add₁₀_val), (⟨3, "Lib.next"⟩, Lib.next₃_fn.clos), (⟨0, "Lib.total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [twice₁₂_fn, Lib.next₃_fn]) (.cons (.cons .nil Lib.next₃_body) twice₁₂_body) top1_wp
