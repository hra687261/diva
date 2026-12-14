import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec ping and pong`: the name, the parameter and the
    body of each one. -/
def ping₀_group : Group := [
  (⟨0, "ping"⟩, ⟨2, "n"⟩, (.ite (.binop .eq (.var ⟨2, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨1, "pong"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨2, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))),
  (⟨1, "pong"⟩, ⟨5, "n"⟩, (.ite (.binop .eq (.var ⟨5, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨0, "ping"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "n"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))))))]

/-- `let rec ping n = ...`, with its contract. -/
def ping₀_fn : RecFun where
  name := ⟨0, "ping"⟩
  recursive := true
  x := ⟨2, "n"⟩
  body := (.ite (.binop .eq (.var ⟨2, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨1, "pong"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨2, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂ : Int), arg0 = .int n₂ ∧ (isSInt64 n₂) ∧ (n₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂ : Int) («%result₄» : Int), arg0 = .int n₂ ∧ res = .int «%result₄» ∧ (isSInt64 «%result₄») ∧ ((«%result₄» ≥ 0) ∧ («%result₄» ≤ 1))
      | _, _, _, _ => False }
  group := ping₀_group

/-- `let rec pong n = ...`, with its contract. -/
def pong₁_fn : RecFun where
  name := ⟨1, "pong"⟩
  recursive := true
  x := ⟨5, "n"⟩
  body := (.ite (.binop .eq (.var ⟨5, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨0, "ping"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "n"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₅ : Int), arg0 = .int n₅ ∧ (isSInt64 n₅) ∧ (n₅ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅ : Int) («%result₇» : Int), arg0 = .int n₅ ∧ res = .int «%result₇» ∧ (isSInt64 «%result₇») ∧ ((«%result₇» ≥ 0) ∧ («%result₇» ≤ 1))
      | _, _, _, _ => False }
  group := ping₀_group

/-- The proof obligation of `ping`. If the proof fails, write one by hand. -/
theorem ping₀_body : ping₀_fn.BodyOk .none [ping₀_fn, pong₁_fn] := by
  intro va μ ⟨n₂, hva, hpre⟩
  subst hva
  simp [pong₁_fn, ping₀_fn, ping₀_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `pong`. If the proof fails, write one by hand. -/
theorem pong₁_body : pong₁_fn.BodyOk .none [ping₀_fn, pong₁_fn] := by
  intro va μ ⟨n₅, hva, hpre⟩
  subst hva
  simp [pong₁_fn, ping₀_fn, ping₀_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `ping` meets its contract: every call of `ping` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ping₀_correct : ping₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ping₀_fn, pong₁_fn]) (.group [ping₀_fn, pong₁_fn] [] .nil ⟨ping₀_body, pong₁_body, trivial⟩) (by simp)

/-- `pong` meets its contract: every call of `pong` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pong₁_correct : pong₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ping₀_fn, pong₁_fn]) (.group [ping₀_fn, pong₁_fn] [] .nil ⟨ping₀_body, pong₁_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (assert ((ping 4) <= 1)) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ping₀_fn, pong₁_fn] (.letin ⟨8, "_"⟩ (.assert (.binop .le (.app (.var ⟨0, "ping"⟩) (.int 4)) (.int 1))) .unit) (fun _ _ => True) [(⟨0, "ping"⟩, ping₀_fn.clos), (⟨1, "pong"⟩, pong₁_fn.clos)] μ := by
  simp [pong₁_fn, ping₀_fn, ping₀_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (assert ((ping 4) <= 1)) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨8, "_"⟩ (.assert (.binop .le (.app (.var ⟨0, "ping"⟩) (.int 4)) (.int 1))) .unit) (fun _ _ => True) [(⟨0, "ping"⟩, ping₀_fn.clos), (⟨1, "pong"⟩, pong₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ping₀_fn, pong₁_fn]) (.group [ping₀_fn, pong₁_fn] [] .nil ⟨ping₀_body, pong₁_body, trivial⟩) (top1_wp μ)
