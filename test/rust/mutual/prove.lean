import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec ping and pong`: the name, the parameter and the
    body of each one. -/
def ping₆_group : Group := [
  (⟨6, "ping"⟩, ⟨8, "n"⟩, (.ite (.binop .eq (.var ⟨8, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨7, "pong"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨8, "n"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩)))))),
  (⟨7, "pong"⟩, ⟨11, "n"⟩, (.ite (.binop .eq (.var ⟨11, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨6, "ping"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨11, "n"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))))))]

/-- `let rec ping n = ...`, with its contract. -/
def ping₆_fn : RecFun where
  name := ⟨6, "ping"⟩
  recursive := true
  x := ⟨8, "n"⟩
  body := (.ite (.binop .eq (.var ⟨8, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨7, "pong"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨8, "n"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ (isSInt64 n₈) ∧ (n₈ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) («%result₁₀» : Int), arg0 = .int n₈ ∧ res = .int «%result₁₀» ∧ (isSInt64 «%result₁₀») ∧ ((«%result₁₀» ≥ 0) ∧ («%result₁₀» ≤ 1))
      | _, _, _, _ => False }
  group := ping₆_group

/-- `let rec pong n = ...`, with its contract. -/
def pong₇_fn : RecFun where
  name := ⟨7, "pong"⟩
  recursive := true
  x := ⟨11, "n"⟩
  body := (.ite (.binop .eq (.var ⟨11, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨6, "ping"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨11, "n"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₁ : Int), arg0 = .int n₁₁ ∧ (isSInt64 n₁₁) ∧ (n₁₁ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₁ : Int) («%result₁₃» : Int), arg0 = .int n₁₁ ∧ res = .int «%result₁₃» ∧ (isSInt64 «%result₁₃») ∧ ((«%result₁₃» ≥ 0) ∧ («%result₁₃» ≤ 1))
      | _, _, _, _ => False }
  group := ping₆_group

/-- The proof obligation of `ping`. If the proof fails, write one by hand. -/
theorem ping₆_body : ping₆_fn.BodyOk .none [ping₆_fn, pong₇_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  simp [pong₇_fn, ping₆_fn, ping₆_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `pong`. If the proof fails, write one by hand. -/
theorem pong₇_body : pong₇_fn.BodyOk .none [ping₆_fn, pong₇_fn] := by
  intro va μ ⟨n₁₁, hva, hpre⟩
  subst hva
  simp [pong₇_fn, ping₆_fn, ping₆_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `ping` meets its contract: every call of `ping` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ping₆_correct : ping₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ping₆_fn, pong₇_fn]) (.group [ping₆_fn, pong₇_fn] [] .nil ⟨ping₆_body, pong₇_body, trivial⟩) (by simp)

/-- `pong` meets its contract: every call of `pong` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pong₇_correct : pong₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ping₆_fn, pong₇_fn]) (.group [ping₆_fn, pong₇_fn] [] .nil ⟨ping₆_body, pong₇_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (assert ((ping 4) <= 1)) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ping₆_fn, pong₇_fn] (.letin ⟨14, "_"⟩ (.assert (.binop .le (.app (.var ⟨6, "ping"⟩) (.int 4)) (.int 1))) .unit) (fun _ _ => True) [(⟨6, "ping"⟩, ping₆_fn.clos), (⟨7, "pong"⟩, pong₇_fn.clos)] μ := by
  simp [pong₇_fn, ping₆_fn, ping₆_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (assert ((ping 4) <= 1)) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨14, "_"⟩ (.assert (.binop .le (.app (.var ⟨6, "ping"⟩) (.int 4)) (.int 1))) .unit) (fun _ _ => True) [(⟨6, "ping"⟩, ping₆_fn.clos), (⟨7, "pong"⟩, pong₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ping₆_fn, pong₇_fn]) (.group [ping₆_fn, pong₇_fn] [] .nil ⟨ping₆_body, pong₇_body, trivial⟩) (top1_wp μ)
