import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Lib.next x = ...`, with its contract. -/
def Lib.next₁₁_fn : RecFun where
  name := ⟨11, "Lib.next"⟩
  recursive := false
  x := ⟨9, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨9, "x"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨8, "Lib.total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₉ : Int) («Lib.total₈» : Int), μ[0]? = some [.int «Lib.total₈»] ∧ arg0 = .int x₉ ∧ ((-4611686018427387904) ≤ x₉) ∧ (x₉ ≤ 4611686018427387903) ∧ ((0 ≤ x₉) ∧ (x₉ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₉ : Int) (r₁₂ : Int) («Lib.total₈» : Int), μ'[0]? = some [.int «Lib.total₈»] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₉ ∧ res = .int r₁₂ ∧ ((-4611686018427387904) ≤ r₁₂) ∧ (r₁₂ ≤ 4611686018427387903) ∧ (r₁₂ = (x₉ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `Lib.next`. If the proof fails, write one by hand. -/
theorem Lib.next₁₁_body : Lib.next₁₁_fn.BodyOk .none [Lib.next₁₁_fn] := by
  intro va μ ⟨x₉, «Lib.total₈», hg0, hva, hpre⟩
  subst hva
  simp [Lib.next₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `Lib.next` meets its contract: every call of `Lib.next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.next₁₁_correct : Lib.next₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.next₁₁_fn]) (.cons .nil Lib.next₁₁_body) (by simp)

/-- `Lib.add`, which has no contract. -/
def Lib.add₁₈_val : Value := .clos [] ⟨13, "x"⟩ (.letin ⟨17, "_"⟩ (.assign (.var ⟨8, "Lib.total"⟩) (.letin ⟨14, "%t2"⟩ (.app (.var ⟨11, "Lib.next"⟩) (.var ⟨13, "x"⟩)) (.letin ⟨15, "%t1"⟩ (.deref (.var ⟨8, "Lib.total"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨15, "%t1"⟩) (.var ⟨14, "%t2"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))) (.deref (.var ⟨8, "Lib.total"⟩))) [(⟨11, "Lib.next"⟩, Lib.next₁₁_fn.clos), (⟨8, "Lib.total"⟩, (.ref 0))]

/-- `let twice x = ...`, with its contract. -/
def twice₂₀_fn : RecFun where
  name := ⟨20, "twice"⟩
  recursive := false
  x := ⟨19, "x"⟩
  body := (.app (.var ⟨11, "Lib.next"⟩) (.app (.var ⟨11, "Lib.next"⟩) (.var ⟨19, "x"⟩)))
  ρ := [(⟨18, "Lib.add"⟩, Lib.add₁₈_val), (⟨11, "Lib.next"⟩, Lib.next₁₁_fn.clos), (⟨8, "Lib.total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁₉ : Int) («Lib.total₈» : Int), μ[0]? = some [.int «Lib.total₈»] ∧ arg0 = .int x₁₉ ∧ ((-4611686018427387904) ≤ x₁₉) ∧ (x₁₉ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₉) ∧ (x₁₉ < 50))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁₉ : Int) (r₂₁ : Int) («Lib.total₈» : Int), μ'[0]? = some [.int «Lib.total₈»] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁₉ ∧ res = .int r₂₁ ∧ ((-4611686018427387904) ≤ r₂₁) ∧ (r₂₁ ≤ 4611686018427387903) ∧ (r₂₁ = (x₁₉ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₀_body : twice₂₀_fn.BodyOk .none [twice₂₀_fn, Lib.next₁₁_fn] := by
  intro va μ ⟨x₁₉, «Lib.total₈», hg0, hva, hpre⟩
  subst hva
  simp [twice₂₀_fn, Lib.add₁₈_val, Lib.next₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₀_correct : twice₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₂₀_fn, Lib.next₁₁_fn]) (.cons (.cons .nil Lib.next₁₁_body) twice₂₀_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (let %t4 = !Lib.total in (let %t3 = (twice 4) in (let %r = (%t3 + %t4) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ())`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [twice₂₀_fn, Lib.next₁₁_fn] (.letin ⟨25, "_"⟩ (.letin ⟨22, "%t4"⟩ (.deref (.var ⟨8, "Lib.total"⟩)) (.letin ⟨23, "%t3"⟩ (.app (.var ⟨20, "twice"⟩) (.int 4)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨23, "%t3"⟩) (.var ⟨22, "%t4"⟩)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit) (fun _ _ => True) [(⟨20, "twice"⟩, twice₂₀_fn.clos), (⟨18, "Lib.add"⟩, Lib.add₁₈_val), (⟨11, "Lib.next"⟩, Lib.next₁₁_fn.clos), (⟨8, "Lib.total"⟩, (.ref 0))] [[(.int 0)]] := by
  simp [twice₂₀_fn, Lib.add₁₈_val, Lib.next₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (let %t4 = !Lib.total in (let %t3 = (twice 4) in (let %r = (%t3 + %t4) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ())` runs without error. -/
theorem top1_safe : Holds (.letin ⟨25, "_"⟩ (.letin ⟨22, "%t4"⟩ (.deref (.var ⟨8, "Lib.total"⟩)) (.letin ⟨23, "%t3"⟩ (.app (.var ⟨20, "twice"⟩) (.int 4)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨23, "%t3"⟩) (.var ⟨22, "%t4"⟩)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit) (fun _ _ => True) [(⟨20, "twice"⟩, twice₂₀_fn.clos), (⟨18, "Lib.add"⟩, Lib.add₁₈_val), (⟨11, "Lib.next"⟩, Lib.next₁₁_fn.clos), (⟨8, "Lib.total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [twice₂₀_fn, Lib.next₁₁_fn]) (.cons (.cons .nil Lib.next₁₁_body) twice₂₀_body) top1_wp
