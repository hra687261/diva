import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec ping and pong`: the name, the parameter and the
    body of each one. -/
def ping₈_group : Group := [
  (⟨8, "ping"⟩, ⟨10, "n"⟩, (.ite (.binop .le (.var ⟨10, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 1) (.app (.var ⟨9, "pong"⟩) (.binop .sub (.var ⟨10, "n"⟩) (.int 1)))))),
  (⟨9, "pong"⟩, ⟨12, "n"⟩, (.ite (.binop .le (.var ⟨12, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 2) (.app (.var ⟨8, "ping"⟩) (.binop .sub (.var ⟨12, "n"⟩) (.int 1))))))]

/-- `let rec ping n = ...`, with its contract. -/
def ping₈_fn : RecFun where
  name := ⟨8, "ping"⟩
  recursive := true
  x := ⟨10, "n"⟩
  body := (.ite (.binop .le (.var ⟨10, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 1) (.app (.var ⟨9, "pong"⟩) (.binop .sub (.var ⟨10, "n"⟩) (.int 1)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₀ : Int), arg0 = .int n₁₀ ∧ (n₁₀ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₀ : Int) (r₁₁ : Int), arg0 = .int n₁₀ ∧ res = .int r₁₁ ∧ (r₁₁ ≥ 0) ∧ (r₁₁ ≤ (2 * n₁₀))
      | _, _, _, _ => False }
  group := ping₈_group

/-- `let rec pong n = ...`, with its contract. -/
def pong₉_fn : RecFun where
  name := ⟨9, "pong"⟩
  recursive := true
  x := ⟨12, "n"⟩
  body := (.ite (.binop .le (.var ⟨12, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 2) (.app (.var ⟨8, "ping"⟩) (.binop .sub (.var ⟨12, "n"⟩) (.int 1)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₂ : Int), arg0 = .int n₁₂ ∧ (n₁₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₂ : Int) (r₁₃ : Int), arg0 = .int n₁₂ ∧ res = .int r₁₃ ∧ (r₁₃ ≥ 0) ∧ (r₁₃ ≤ (2 * n₁₂))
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
  intro va μ ⟨n₁₂, hva, hpre⟩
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

/-- The proof obligation of the top-level expression `(assert ((ping 4) <= 8))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ping₈_fn, pong₉_fn] (.assert (.binop .le (.app (.var ⟨8, "ping"⟩) (.int 4)) (.int 8))) (fun _ _ => True) [(⟨8, "ping"⟩, ping₈_fn.clos), (⟨9, "pong"⟩, pong₉_fn.clos)] μ := by
  simp [pong₉_fn, ping₈_fn, ping₈_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(assert ((ping 4) <= 8))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.assert (.binop .le (.app (.var ⟨8, "ping"⟩) (.int 4)) (.int 8))) (fun _ _ => True) [(⟨8, "ping"⟩, ping₈_fn.clos), (⟨9, "pong"⟩, pong₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ping₈_fn, pong₉_fn]) (.group [ping₈_fn, pong₉_fn] [] .nil ⟨ping₈_body, pong₉_body, trivial⟩) (top1_wp μ)
