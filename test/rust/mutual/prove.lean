import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec ping and pong`: the name, the parameter and the
    body of each one. -/
def ping₈_group : Group := [
  (⟨8, "ping"⟩, ⟨10, "n"⟩, (.ite (.binop .eq (.var ⟨10, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨9, "pong"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨10, "n"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩)))))),
  (⟨9, "pong"⟩, ⟨13, "n"⟩, (.ite (.binop .eq (.var ⟨13, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨8, "ping"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨13, "n"⟩) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩))))))]

/-- `let rec ping n = ...`, with its contract. -/
def ping₈_fn : RecFun where
  name := ⟨8, "ping"⟩
  recursive := true
  x := ⟨10, "n"⟩
  body := (.ite (.binop .eq (.var ⟨10, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨9, "pong"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨10, "n"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₀ : Int), arg0 = .int n₁₀ ∧ (isSInt64 n₁₀) ∧ (n₁₀ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₀ : Int) («%result₁₂» : Int), arg0 = .int n₁₀ ∧ res = .int «%result₁₂» ∧ (isSInt64 «%result₁₂») ∧ ((«%result₁₂» ≥ 0) ∧ («%result₁₂» ≤ 1))
      | _, _, _, _ => False }
  group := ping₈_group

/-- `let rec pong n = ...`, with its contract. -/
def pong₉_fn : RecFun where
  name := ⟨9, "pong"⟩
  recursive := true
  x := ⟨13, "n"⟩
  body := (.ite (.binop .eq (.var ⟨13, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨8, "ping"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨13, "n"⟩) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₃ : Int), arg0 = .int n₁₃ ∧ (isSInt64 n₁₃) ∧ (n₁₃ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₃ : Int) («%result₁₅» : Int), arg0 = .int n₁₃ ∧ res = .int «%result₁₅» ∧ (isSInt64 «%result₁₅») ∧ ((«%result₁₅» ≥ 0) ∧ («%result₁₅» ≤ 1))
      | _, _, _, _ => False }
  group := ping₈_group

/-- The proof obligation of `ping`. If the proof fails, write one by hand. -/
theorem ping₈_body : ping₈_fn.BodyOk .none [ping₈_fn, pong₉_fn] := by
  intro va μ ⟨n₁₀, hva, hpre⟩
  subst hva
  simp [pong₉_fn, ping₈_fn, ping₈_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `pong`. If the proof fails, write one by hand. -/
theorem pong₉_body : pong₉_fn.BodyOk .none [ping₈_fn, pong₉_fn] := by
  intro va μ ⟨n₁₃, hva, hpre⟩
  subst hva
  simp [pong₉_fn, ping₈_fn, ping₈_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `ping` meets its contract: every call of `ping` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ping₈_correct : ping₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ping₈_fn, pong₉_fn]) (.group [ping₈_fn, pong₉_fn] [] .nil ⟨ping₈_body, pong₉_body, trivial⟩) (by simp)

/-- `pong` meets its contract: every call of `pong` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pong₉_correct : pong₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ping₈_fn, pong₉_fn]) (.group [ping₈_fn, pong₉_fn] [] .nil ⟨ping₈_body, pong₉_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (assert ((ping 4) <= 1)) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ping₈_fn, pong₉_fn] (.letin ⟨16, "_"⟩ (.assert (.binop .le (.app (.var ⟨8, "ping"⟩) (.int 4)) (.int 1))) .unit) (fun _ _ => True) [(⟨8, "ping"⟩, ping₈_fn.clos), (⟨9, "pong"⟩, pong₉_fn.clos)] μ := by
  simp [pong₉_fn, ping₈_fn, ping₈_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (assert ((ping 4) <= 1)) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨16, "_"⟩ (.assert (.binop .le (.app (.var ⟨8, "ping"⟩) (.int 4)) (.int 1))) .unit) (fun _ _ => True) [(⟨8, "ping"⟩, ping₈_fn.clos), (⟨9, "pong"⟩, pong₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ping₈_fn, pong₉_fn]) (.group [ping₈_fn, pong₉_fn] [] .nil ⟨ping₈_body, pong₉_body, trivial⟩) (top1_wp μ)
