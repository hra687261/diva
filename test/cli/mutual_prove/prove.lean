import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec ping and pong`: the name, the parameter and the
    body of each one. -/
def ping₀_group : Group := [
  (⟨0, "ping"⟩, ⟨2, "n"⟩, (.ite (.binop .le (.var ⟨2, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 1) (.app (.var ⟨1, "pong"⟩) (.binop .sub (.var ⟨2, "n"⟩) (.int 1)))))),
  (⟨1, "pong"⟩, ⟨4, "n"⟩, (.ite (.binop .le (.var ⟨4, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 2) (.app (.var ⟨0, "ping"⟩) (.binop .sub (.var ⟨4, "n"⟩) (.int 1))))))]

/-- `let rec ping n = ...`, with its contract. -/
def ping₀_fn : RecFun where
  name := ⟨0, "ping"⟩
  recursive := true
  x := ⟨2, "n"⟩
  body := (.ite (.binop .le (.var ⟨2, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 1) (.app (.var ⟨1, "pong"⟩) (.binop .sub (.var ⟨2, "n"⟩) (.int 1)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂ : Int), arg0 = .int n₂ ∧ (n₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂ : Int) (r₃ : Int), arg0 = .int n₂ ∧ res = .int r₃ ∧ (r₃ ≥ 0) ∧ (r₃ ≤ (2 * n₂))
      | _, _, _, _ => False }
  group := ping₀_group

/-- `let rec pong n = ...`, with its contract. -/
def pong₁_fn : RecFun where
  name := ⟨1, "pong"⟩
  recursive := true
  x := ⟨4, "n"⟩
  body := (.ite (.binop .le (.var ⟨4, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 2) (.app (.var ⟨0, "ping"⟩) (.binop .sub (.var ⟨4, "n"⟩) (.int 1)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₄ : Int), arg0 = .int n₄ ∧ (n₄ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₄ : Int) (r₅ : Int), arg0 = .int n₄ ∧ res = .int r₅ ∧ (r₅ ≥ 0) ∧ (r₅ ≤ (2 * n₄))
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
  intro va μ ⟨n₄, hva, hpre⟩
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

/-- The proof obligation of the top-level expression `(assert ((ping 4) <= 8))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ping₀_fn, pong₁_fn] (.assert (.binop .le (.app (.var ⟨0, "ping"⟩) (.int 4)) (.int 8))) (fun _ _ => True) [(⟨0, "ping"⟩, ping₀_fn.clos), (⟨1, "pong"⟩, pong₁_fn.clos)] μ := by
  simp [pong₁_fn, ping₀_fn, ping₀_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(assert ((ping 4) <= 8))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.assert (.binop .le (.app (.var ⟨0, "ping"⟩) (.int 4)) (.int 8))) (fun _ _ => True) [(⟨0, "ping"⟩, ping₀_fn.clos), (⟨1, "pong"⟩, pong₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ping₀_fn, pong₁_fn]) (.group [ping₀_fn, pong₁_fn] [] .nil ⟨ping₀_body, pong₁_body, trivial⟩) (top1_wp μ)
