import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec ping and pong`: the name, the parameter and the
    body of each one. -/
def ping₇_group : Group := [
  (⟨7, "ping"⟩, ⟨9, "n"⟩, (.ite (.binop .eq (.var ⟨9, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨8, "pong"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨9, "n"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩)))))),
  (⟨8, "pong"⟩, ⟨12, "n"⟩, (.ite (.binop .eq (.var ⟨12, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨7, "ping"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨12, "n"⟩) (.int 1)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))))))]

/-- `let rec ping n = ...`, with its contract. -/
def ping₇_fn : RecFun where
  name := ⟨7, "ping"⟩
  recursive := true
  x := ⟨9, "n"⟩
  body := (.ite (.binop .eq (.var ⟨9, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨8, "pong"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨9, "n"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₉ : Int), arg0 = .int n₉ ∧ (isSInt64 n₉) ∧ (n₉ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₉ : Int) («%result₁₁» : Int), arg0 = .int n₉ ∧ res = .int «%result₁₁» ∧ (isSInt64 «%result₁₁») ∧ ((«%result₁₁» ≥ 0) ∧ («%result₁₁» ≤ 1))
      | _, _, _, _ => False }
  group := ping₇_group

/-- `let rec pong n = ...`, with its contract. -/
def pong₈_fn : RecFun where
  name := ⟨8, "pong"⟩
  recursive := true
  x := ⟨12, "n"⟩
  body := (.ite (.binop .eq (.var ⟨12, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨7, "ping"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨12, "n"⟩) (.int 1)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₂ : Int), arg0 = .int n₁₂ ∧ (isSInt64 n₁₂) ∧ (n₁₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₂ : Int) («%result₁₄» : Int), arg0 = .int n₁₂ ∧ res = .int «%result₁₄» ∧ (isSInt64 «%result₁₄») ∧ ((«%result₁₄» ≥ 0) ∧ («%result₁₄» ≤ 1))
      | _, _, _, _ => False }
  group := ping₇_group

/-- The proof obligation of `ping`. If the proof fails, write one by hand. -/
theorem ping₇_body : ping₇_fn.BodyOk .none [ping₇_fn, pong₈_fn] := by
  intro va μ ⟨n₉, hva, hpre⟩
  subst hva
  simp [pong₈_fn, ping₇_fn, ping₇_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `pong`. If the proof fails, write one by hand. -/
theorem pong₈_body : pong₈_fn.BodyOk .none [ping₇_fn, pong₈_fn] := by
  intro va μ ⟨n₁₂, hva, hpre⟩
  subst hva
  simp [pong₈_fn, ping₇_fn, ping₇_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `ping` meets its contract: every call of `ping` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ping₇_correct : ping₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ping₇_fn, pong₈_fn]) (.group [ping₇_fn, pong₈_fn] [] .nil ⟨ping₇_body, pong₈_body, trivial⟩) (by simp)

/-- `pong` meets its contract: every call of `pong` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pong₈_correct : pong₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ping₇_fn, pong₈_fn]) (.group [ping₇_fn, pong₈_fn] [] .nil ⟨ping₇_body, pong₈_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (assert ((ping 4) <= 1)) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ping₇_fn, pong₈_fn] (.letin ⟨15, "_"⟩ (.assert (.binop .le (.app (.var ⟨7, "ping"⟩) (.int 4)) (.int 1))) .unit) (fun _ _ => True) [(⟨7, "ping"⟩, ping₇_fn.clos), (⟨8, "pong"⟩, pong₈_fn.clos)] μ := by
  simp [pong₈_fn, ping₇_fn, ping₇_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (assert ((ping 4) <= 1)) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨15, "_"⟩ (.assert (.binop .le (.app (.var ⟨7, "ping"⟩) (.int 4)) (.int 1))) .unit) (fun _ _ => True) [(⟨7, "ping"⟩, ping₇_fn.clos), (⟨8, "pong"⟩, pong₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ping₇_fn, pong₈_fn]) (.group [ping₇_fn, pong₈_fn] [] .nil ⟨ping₇_body, pong₈_body, trivial⟩) (top1_wp μ)
