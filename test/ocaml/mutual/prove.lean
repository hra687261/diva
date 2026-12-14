import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec even and odd`: the name, the parameter and the
    body of each one. -/
def even₇_group : Group := [
  (⟨7, "even"⟩, ⟨9, "n"⟩, (.ite (.binop .eq (.var ⟨9, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨8, "odd"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨9, "n"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))),
  (⟨8, "odd"⟩, ⟨12, "n"⟩, (.ite (.binop .eq (.var ⟨12, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨7, "even"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨12, "n"⟩) (.int 1)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))))]

/-- `let rec even n = ...`, with its contract. -/
def even₇_fn : RecFun where
  name := ⟨7, "even"⟩
  recursive := true
  x := ⟨9, "n"⟩
  body := (.ite (.binop .eq (.var ⟨9, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨8, "odd"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨9, "n"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₉ : Int), arg0 = .int n₉ ∧ ((-4611686018427387904) ≤ n₉) ∧ (n₉ ≤ 4611686018427387903) ∧ (n₉ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₉ : Int) (result₁₁ : Bool), arg0 = .int n₉ ∧ res = .bool result₁₁ ∧ True
      | _, _, _, _ => False }
  group := even₇_group

/-- `let rec odd n = ...`, with its contract. -/
def odd₈_fn : RecFun where
  name := ⟨8, "odd"⟩
  recursive := true
  x := ⟨12, "n"⟩
  body := (.ite (.binop .eq (.var ⟨12, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨7, "even"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨12, "n"⟩) (.int 1)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₂ : Int), arg0 = .int n₁₂ ∧ ((-4611686018427387904) ≤ n₁₂) ∧ (n₁₂ ≤ 4611686018427387903) ∧ (n₁₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₂ : Int) (result₁₄ : Bool), arg0 = .int n₁₂ ∧ res = .bool result₁₄ ∧ True
      | _, _, _, _ => False }
  group := even₇_group

/-- The proof obligation of `even`. If the proof fails, write one by hand. -/
theorem even₇_body : even₇_fn.BodyOk .none [even₇_fn, odd₈_fn] := by
  intro va μ ⟨n₉, hva, hpre⟩
  subst hva
  simp [odd₈_fn, even₇_fn, even₇_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `odd`. If the proof fails, write one by hand. -/
theorem odd₈_body : odd₈_fn.BodyOk .none [even₇_fn, odd₈_fn] := by
  intro va μ ⟨n₁₂, hva, hpre⟩
  subst hva
  simp [odd₈_fn, even₇_fn, even₇_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `even` meets its contract: every call of `even` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem even₇_correct : even₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₇_fn, odd₈_fn]) (.group [even₇_fn, odd₈_fn] [] .nil ⟨even₇_body, odd₈_body, trivial⟩) (by simp)

/-- `odd` meets its contract: every call of `odd` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem odd₈_correct : odd₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₇_fn, odd₈_fn]) (.group [even₇_fn, odd₈_fn] [] .nil ⟨even₇_body, odd₈_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(let rec ping n = (if (n <= 0) then 0 else (let %r = (1 + (pong (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) and pong n = (if (n <= 0) then 0 else (let %r = (2 + (ping (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in (assert (if (even 10) then (if (odd 7) then ((ping 4) = 6) else false) else false)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [even₇_fn, odd₈_fn] (.letand ⟨15, "ping"⟩ ⟨17, "n"⟩ (.ite (.binop .le (.var ⟨17, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨16, "pong"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨17, "n"⟩) (.int 1)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letrec ⟨16, "pong"⟩ ⟨20, "n"⟩ (.ite (.binop .le (.var ⟨20, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.int 2) (.app (.var ⟨15, "ping"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨20, "n"⟩) (.int 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.assert (.ite (.app (.var ⟨7, "even"⟩) (.int 10)) (.ite (.app (.var ⟨8, "odd"⟩) (.int 7)) (.binop .eq (.app (.var ⟨15, "ping"⟩) (.int 4)) (.int 6)) (.bool false)) (.bool false))))) (fun _ _ => True) [(⟨7, "even"⟩, even₇_fn.clos), (⟨8, "odd"⟩, odd₈_fn.clos)] μ := by
  simp [odd₈_fn, even₇_fn, even₇_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let rec ping n = (if (n <= 0) then 0 else (let %r = (1 + (pong (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) and pong n = (if (n <= 0) then 0 else (let %r = (2 + (ping (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in (assert (if (even 10) then (if (odd 7) then ((ping 4) = 6) else false) else false)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letand ⟨15, "ping"⟩ ⟨17, "n"⟩ (.ite (.binop .le (.var ⟨17, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨16, "pong"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨17, "n"⟩) (.int 1)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letrec ⟨16, "pong"⟩ ⟨20, "n"⟩ (.ite (.binop .le (.var ⟨20, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.int 2) (.app (.var ⟨15, "ping"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨20, "n"⟩) (.int 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.assert (.ite (.app (.var ⟨7, "even"⟩) (.int 10)) (.ite (.app (.var ⟨8, "odd"⟩) (.int 7)) (.binop .eq (.app (.var ⟨15, "ping"⟩) (.int 4)) (.int 6)) (.bool false)) (.bool false))))) (fun _ _ => True) [(⟨7, "even"⟩, even₇_fn.clos), (⟨8, "odd"⟩, odd₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [even₇_fn, odd₈_fn]) (.group [even₇_fn, odd₈_fn] [] .nil ⟨even₇_body, odd₈_body, trivial⟩) (top1_wp μ)
