import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec even and odd`: the name, the parameter and the
    body of each one. -/
def even₀_group : Group := [
  (⟨0, "even"⟩, ⟨2, "n"⟩, (.ite (.binop .eq (.var ⟨2, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨1, "odd"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨2, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))),
  (⟨1, "odd"⟩, ⟨5, "n"⟩, (.ite (.binop .eq (.var ⟨5, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨0, "even"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "n"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))))]

/-- `let rec even n = ...`, with its contract. -/
def even₀_fn : RecFun where
  name := ⟨0, "even"⟩
  recursive := true
  x := ⟨2, "n"⟩
  body := (.ite (.binop .eq (.var ⟨2, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨1, "odd"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨2, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂ : Int), arg0 = .int n₂ ∧ ((-4611686018427387904) ≤ n₂) ∧ (n₂ ≤ 4611686018427387903) ∧ (n₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂ : Int) (result₄ : Bool), arg0 = .int n₂ ∧ res = .bool result₄ ∧ True
      | _, _, _, _ => False }
  group := even₀_group

/-- `let rec odd n = ...`, with its contract. -/
def odd₁_fn : RecFun where
  name := ⟨1, "odd"⟩
  recursive := true
  x := ⟨5, "n"⟩
  body := (.ite (.binop .eq (.var ⟨5, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨0, "even"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨5, "n"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₅ : Int), arg0 = .int n₅ ∧ ((-4611686018427387904) ≤ n₅) ∧ (n₅ ≤ 4611686018427387903) ∧ (n₅ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅ : Int) (result₇ : Bool), arg0 = .int n₅ ∧ res = .bool result₇ ∧ True
      | _, _, _, _ => False }
  group := even₀_group

/-- The proof obligation of `even`. If the proof fails, write one by hand. -/
theorem even₀_body : even₀_fn.BodyOk .none [even₀_fn, odd₁_fn] := by
  intro va μ ⟨n₂, hva, hpre⟩
  subst hva
  simp [odd₁_fn, even₀_fn, even₀_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `odd`. If the proof fails, write one by hand. -/
theorem odd₁_body : odd₁_fn.BodyOk .none [even₀_fn, odd₁_fn] := by
  intro va μ ⟨n₅, hva, hpre⟩
  subst hva
  simp [odd₁_fn, even₀_fn, even₀_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `even` meets its contract: every call of `even` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem even₀_correct : even₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₀_fn, odd₁_fn]) (.group [even₀_fn, odd₁_fn] [] .nil ⟨even₀_body, odd₁_body, trivial⟩) (by simp)

/-- `odd` meets its contract: every call of `odd` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem odd₁_correct : odd₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₀_fn, odd₁_fn]) (.group [even₀_fn, odd₁_fn] [] .nil ⟨even₀_body, odd₁_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(let rec ping n = (if (n <= 0) then 0 else (let %r = (1 + (pong (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) and pong n = (if (n <= 0) then 0 else (let %r = (2 + (ping (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in (assert (if (even 10) then (if (odd 7) then ((ping 4) = 6) else false) else false)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [even₀_fn, odd₁_fn] (.letand ⟨8, "ping"⟩ ⟨10, "n"⟩ (.ite (.binop .le (.var ⟨10, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨9, "pong"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨10, "n"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letrec ⟨9, "pong"⟩ ⟨13, "n"⟩ (.ite (.binop .le (.var ⟨13, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.int 2) (.app (.var ⟨8, "ping"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨13, "n"⟩) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.assert (.ite (.app (.var ⟨0, "even"⟩) (.int 10)) (.ite (.app (.var ⟨1, "odd"⟩) (.int 7)) (.binop .eq (.app (.var ⟨8, "ping"⟩) (.int 4)) (.int 6)) (.bool false)) (.bool false))))) (fun _ _ => True) [(⟨0, "even"⟩, even₀_fn.clos), (⟨1, "odd"⟩, odd₁_fn.clos)] μ := by
  simp [odd₁_fn, even₀_fn, even₀_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let rec ping n = (if (n <= 0) then 0 else (let %r = (1 + (pong (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) and pong n = (if (n <= 0) then 0 else (let %r = (2 + (ping (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in (assert (if (even 10) then (if (odd 7) then ((ping 4) = 6) else false) else false)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letand ⟨8, "ping"⟩ ⟨10, "n"⟩ (.ite (.binop .le (.var ⟨10, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨9, "pong"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨10, "n"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letrec ⟨9, "pong"⟩ ⟨13, "n"⟩ (.ite (.binop .le (.var ⟨13, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.int 2) (.app (.var ⟨8, "ping"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨13, "n"⟩) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.assert (.ite (.app (.var ⟨0, "even"⟩) (.int 10)) (.ite (.app (.var ⟨1, "odd"⟩) (.int 7)) (.binop .eq (.app (.var ⟨8, "ping"⟩) (.int 4)) (.int 6)) (.bool false)) (.bool false))))) (fun _ _ => True) [(⟨0, "even"⟩, even₀_fn.clos), (⟨1, "odd"⟩, odd₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [even₀_fn, odd₁_fn]) (.group [even₀_fn, odd₁_fn] [] .nil ⟨even₀_body, odd₁_body, trivial⟩) (top1_wp μ)
