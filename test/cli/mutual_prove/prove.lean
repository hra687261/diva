import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec ping and pong`: the name, the parameter and the
    body of each one. -/
def ping₇_group : Group := [
  (⟨7, "ping"⟩, ⟨9, "n"⟩, (.ite (.binop .le (.var ⟨9, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 1) (.app (.var ⟨8, "pong"⟩) (.binop .sub (.var ⟨9, "n"⟩) (.int 1)))))),
  (⟨8, "pong"⟩, ⟨11, "n"⟩, (.ite (.binop .le (.var ⟨11, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 2) (.app (.var ⟨7, "ping"⟩) (.binop .sub (.var ⟨11, "n"⟩) (.int 1))))))]

/-- `let rec ping n = ...`, with its contract. -/
def ping₇_fn : RecFun where
  name := ⟨7, "ping"⟩
  recursive := true
  x := ⟨9, "n"⟩
  body := (.ite (.binop .le (.var ⟨9, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 1) (.app (.var ⟨8, "pong"⟩) (.binop .sub (.var ⟨9, "n"⟩) (.int 1)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₉ : Int), arg0 = .int n₉ ∧ (n₉ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₉ : Int) (r₁₀ : Int), arg0 = .int n₉ ∧ res = .int r₁₀ ∧ (r₁₀ ≥ 0) ∧ (r₁₀ ≤ (2 * n₉))
      | _, _, _, _ => False }
  group := ping₇_group

/-- `let rec pong n = ...`, with its contract. -/
def pong₈_fn : RecFun where
  name := ⟨8, "pong"⟩
  recursive := true
  x := ⟨11, "n"⟩
  body := (.ite (.binop .le (.var ⟨11, "n"⟩) (.int 0)) (.int 0) (.binop .add (.int 2) (.app (.var ⟨7, "ping"⟩) (.binop .sub (.var ⟨11, "n"⟩) (.int 1)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₁ : Int), arg0 = .int n₁₁ ∧ (n₁₁ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₁ : Int) (r₁₂ : Int), arg0 = .int n₁₁ ∧ res = .int r₁₂ ∧ (r₁₂ ≥ 0) ∧ (r₁₂ ≤ (2 * n₁₁))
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
  intro va μ ⟨n₁₁, hva, hpre⟩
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

/-- The proof obligation of the top-level expression `(assert ((ping 4) <= 8))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ping₇_fn, pong₈_fn] (.assert (.binop .le (.app (.var ⟨7, "ping"⟩) (.int 4)) (.int 8))) (fun _ _ => True) [(⟨7, "ping"⟩, ping₇_fn.clos), (⟨8, "pong"⟩, pong₈_fn.clos)] μ := by
  simp [pong₈_fn, ping₇_fn, ping₇_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(assert ((ping 4) <= 8))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.assert (.binop .le (.app (.var ⟨7, "ping"⟩) (.int 4)) (.int 8))) (fun _ _ => True) [(⟨7, "ping"⟩, ping₇_fn.clos), (⟨8, "pong"⟩, pong₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ping₇_fn, pong₈_fn]) (.group [ping₇_fn, pong₈_fn] [] .nil ⟨ping₇_body, pong₈_body, trivial⟩) (top1_wp μ)
