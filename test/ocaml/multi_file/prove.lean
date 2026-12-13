import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Lib.next x = ...`, with its contract. -/
def Lib.next₉_fn : RecFun where
  name := ⟨9, "Lib.next"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨7, "x"⟩) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨6, "Lib.total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₇ : Int) («Lib.total₆» : Int), μ[0]? = some [.int «Lib.total₆»] ∧ arg0 = .int x₇ ∧ ((-4611686018427387904) ≤ x₇) ∧ (x₇ ≤ 4611686018427387903) ∧ ((0 ≤ x₇) ∧ (x₇ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₇ : Int) (r₁₀ : Int) («Lib.total₆» : Int), μ'[0]? = some [.int «Lib.total₆»] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₇ ∧ res = .int r₁₀ ∧ ((-4611686018427387904) ≤ r₁₀) ∧ (r₁₀ ≤ 4611686018427387903) ∧ (r₁₀ = (x₇ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `Lib.next`. If the proof fails, write one by hand. -/
theorem Lib.next₉_body : Lib.next₉_fn.BodyOk .none [Lib.next₉_fn] := by
  intro va μ ⟨x₇, «Lib.total₆», hg0, hva, hpre⟩
  subst hva
  simp [Lib.next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `Lib.next` meets its contract: every call of `Lib.next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.next₉_correct : Lib.next₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.next₉_fn]) (.cons .nil Lib.next₉_body) (by simp)

/-- `Lib.add`, which has no contract. -/
def Lib.add₁₆_val : Value := .clos [] ⟨11, "x"⟩ (.letin ⟨15, "_"⟩ (.assign (.var ⟨6, "Lib.total"⟩) (.letin ⟨12, "%t2"⟩ (.app (.var ⟨9, "Lib.next"⟩) (.var ⟨11, "x"⟩)) (.letin ⟨13, "%t1"⟩ (.deref (.var ⟨6, "Lib.total"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨13, "%t1"⟩) (.var ⟨12, "%t2"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))) (.deref (.var ⟨6, "Lib.total"⟩))) [(⟨9, "Lib.next"⟩, Lib.next₉_fn.clos), (⟨6, "Lib.total"⟩, (.ref 0))]

/-- `let twice x = ...`, with its contract. -/
def twice₁₈_fn : RecFun where
  name := ⟨18, "twice"⟩
  recursive := false
  x := ⟨17, "x"⟩
  body := (.app (.var ⟨9, "Lib.next"⟩) (.app (.var ⟨9, "Lib.next"⟩) (.var ⟨17, "x"⟩)))
  ρ := [(⟨16, "Lib.add"⟩, Lib.add₁₆_val), (⟨9, "Lib.next"⟩, Lib.next₉_fn.clos), (⟨6, "Lib.total"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁₇ : Int) («Lib.total₆» : Int), μ[0]? = some [.int «Lib.total₆»] ∧ arg0 = .int x₁₇ ∧ ((-4611686018427387904) ≤ x₁₇) ∧ (x₁₇ ≤ 4611686018427387903) ∧ ((0 ≤ x₁₇) ∧ (x₁₇ < 50))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁₇ : Int) (r₁₉ : Int) («Lib.total₆» : Int), μ'[0]? = some [.int «Lib.total₆»] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁₇ ∧ res = .int r₁₉ ∧ ((-4611686018427387904) ≤ r₁₉) ∧ (r₁₉ ≤ 4611686018427387903) ∧ (r₁₉ = (x₁₇ + 2))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₈_body : twice₁₈_fn.BodyOk .none [twice₁₈_fn, Lib.next₉_fn] := by
  intro va μ ⟨x₁₇, «Lib.total₆», hg0, hva, hpre⟩
  subst hva
  simp [twice₁₈_fn, Lib.add₁₆_val, Lib.next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₈_correct : twice₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₁₈_fn, Lib.next₉_fn]) (.cons (.cons .nil Lib.next₉_body) twice₁₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (let %t4 = !Lib.total in (let %t3 = (twice 4) in (let %r = (%t3 + %t4) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ())`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [twice₁₈_fn, Lib.next₉_fn] (.letin ⟨23, "_"⟩ (.letin ⟨20, "%t4"⟩ (.deref (.var ⟨6, "Lib.total"⟩)) (.letin ⟨21, "%t3"⟩ (.app (.var ⟨18, "twice"⟩) (.int 4)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨21, "%t3"⟩) (.var ⟨20, "%t4"⟩)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit) (fun _ _ => True) [(⟨18, "twice"⟩, twice₁₈_fn.clos), (⟨16, "Lib.add"⟩, Lib.add₁₆_val), (⟨9, "Lib.next"⟩, Lib.next₉_fn.clos), (⟨6, "Lib.total"⟩, (.ref 0))] [[(.int 0)]] := by
  simp [twice₁₈_fn, Lib.add₁₆_val, Lib.next₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (let %t4 = !Lib.total in (let %t3 = (twice 4) in (let %r = (%t3 + %t4) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ())` runs without error. -/
theorem top1_safe : Holds (.letin ⟨23, "_"⟩ (.letin ⟨20, "%t4"⟩ (.deref (.var ⟨6, "Lib.total"⟩)) (.letin ⟨21, "%t3"⟩ (.app (.var ⟨18, "twice"⟩) (.int 4)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨21, "%t3"⟩) (.var ⟨20, "%t4"⟩)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit) (fun _ _ => True) [(⟨18, "twice"⟩, twice₁₈_fn.clos), (⟨16, "Lib.add"⟩, Lib.add₁₆_val), (⟨9, "Lib.next"⟩, Lib.next₉_fn.clos), (⟨6, "Lib.total"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [twice₁₈_fn, Lib.next₉_fn]) (.cons (.cons .nil Lib.next₉_body) twice₁₈_body) top1_wp
