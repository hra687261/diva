import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let twice x = ...`, with its contract. -/
def twice₃_fn : RecFun where
  name := ⟨3, "twice"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .mul (.int 2) (.var ⟨1, "x"⟩)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "Base"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0], μ => ∃ (x₁ : Int) (Base₀ : Int), μ[0]? = some [.int Base₀] ∧ arg0 = .int x₁ ∧ (isSInt64 Base₀) ∧ (isSInt64 x₁) ∧ (x₁ ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁ : Int) («%result₄» : Int) (Base₀ : Int), μ'[0]? = some [.int Base₀] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁ ∧ res = .int «%result₄» ∧ (isSInt64 Base₀) ∧ (isSInt64 «%result₄»)
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₃_body : twice₃_fn.BodyOk .none [twice₃_fn] := by
  intro va μ ⟨x₁, Base₀, hg0, hva, hpre⟩
  subst hva
  simp [twice₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, hg0] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₃_correct : twice₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₃_fn]) (.cons .nil twice₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((twice 5) + !Base) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [twice₃_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨3, "twice"⟩) (.int 5)) (.deref (.var ⟨0, "Base"⟩))) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨3, "twice"⟩, twice₃_fn.clos), (⟨0, "Base"⟩, (.ref 0))] [[(.int 1)]] := by
  simp [twice₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((twice 5) + !Base) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨3, "twice"⟩) (.int 5)) (.deref (.var ⟨0, "Base"⟩))) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨3, "twice"⟩, twice₃_fn.clos), (⟨0, "Base"⟩, (.ref 0))] [[(.int 1)]] :=
  Holds.of_wp (S := .none) (Γ := [twice₃_fn]) (.cons .nil twice₃_body) top1_wp
