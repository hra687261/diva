import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec even and odd`: the name, the parameter and the
    body of each one. -/
def even₆_group : Group := [
  (⟨6, "even"⟩, ⟨8, "n"⟩, (.ite (.binop .eq (.var ⟨8, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨7, "odd"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨8, "n"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))),
  (⟨7, "odd"⟩, ⟨11, "n"⟩, (.ite (.binop .eq (.var ⟨11, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨6, "even"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨11, "n"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))))]

/-- `let rec even n = ...`, with its contract. -/
def even₆_fn : RecFun where
  name := ⟨6, "even"⟩
  recursive := true
  x := ⟨8, "n"⟩
  body := (.ite (.binop .eq (.var ⟨8, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨7, "odd"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨8, "n"⟩) (.int 1)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ ((-4611686018427387904) ≤ n₈) ∧ (n₈ ≤ 4611686018427387903) ∧ (n₈ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) (result₁₀ : Bool), arg0 = .int n₈ ∧ res = .bool result₁₀ ∧ True
      | _, _, _, _ => False }
  group := even₆_group

/-- `let rec odd n = ...`, with its contract. -/
def odd₇_fn : RecFun where
  name := ⟨7, "odd"⟩
  recursive := true
  x := ⟨11, "n"⟩
  body := (.ite (.binop .eq (.var ⟨11, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨6, "even"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨11, "n"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₁ : Int), arg0 = .int n₁₁ ∧ ((-4611686018427387904) ≤ n₁₁) ∧ (n₁₁ ≤ 4611686018427387903) ∧ (n₁₁ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₁ : Int) (result₁₃ : Bool), arg0 = .int n₁₁ ∧ res = .bool result₁₃ ∧ True
      | _, _, _, _ => False }
  group := even₆_group

/-- The proof obligation of `even`. If the proof fails, write one by hand. -/
theorem even₆_body : even₆_fn.BodyOk .none [even₆_fn, odd₇_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  simp [odd₇_fn, even₆_fn, even₆_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `odd`. If the proof fails, write one by hand. -/
theorem odd₇_body : odd₇_fn.BodyOk .none [even₆_fn, odd₇_fn] := by
  intro va μ ⟨n₁₁, hva, hpre⟩
  subst hva
  simp [odd₇_fn, even₆_fn, even₆_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `even` meets its contract: every call of `even` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem even₆_correct : even₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₆_fn, odd₇_fn]) (.group [even₆_fn, odd₇_fn] [] .nil ⟨even₆_body, odd₇_body, trivial⟩) (by simp)

/-- `odd` meets its contract: every call of `odd` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem odd₇_correct : odd₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₆_fn, odd₇_fn]) (.group [even₆_fn, odd₇_fn] [] .nil ⟨even₆_body, odd₇_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(let rec ping n = (if (n <= 0) then 0 else (let %r = (1 + (pong (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) and pong n = (if (n <= 0) then 0 else (let %r = (2 + (ping (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in (assert (if (even 10) then (if (odd 7) then ((ping 4) = 6) else false) else false)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [even₆_fn, odd₇_fn] (.letand ⟨14, "ping"⟩ ⟨16, "n"⟩ (.ite (.binop .le (.var ⟨16, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨15, "pong"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨16, "n"⟩) (.int 1)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letrec ⟨15, "pong"⟩ ⟨19, "n"⟩ (.ite (.binop .le (.var ⟨19, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.int 2) (.app (.var ⟨14, "ping"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨19, "n"⟩) (.int 1)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.assert (.ite (.app (.var ⟨6, "even"⟩) (.int 10)) (.ite (.app (.var ⟨7, "odd"⟩) (.int 7)) (.binop .eq (.app (.var ⟨14, "ping"⟩) (.int 4)) (.int 6)) (.bool false)) (.bool false))))) (fun _ _ => True) [(⟨6, "even"⟩, even₆_fn.clos), (⟨7, "odd"⟩, odd₇_fn.clos)] μ := by
  simp [odd₇_fn, even₆_fn, even₆_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let rec ping n = (if (n <= 0) then 0 else (let %r = (1 + (pong (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) and pong n = (if (n <= 0) then 0 else (let %r = (2 + (ping (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in (assert (if (even 10) then (if (odd 7) then ((ping 4) = 6) else false) else false)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letand ⟨14, "ping"⟩ ⟨16, "n"⟩ (.ite (.binop .le (.var ⟨16, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨15, "pong"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨16, "n"⟩) (.int 1)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letrec ⟨15, "pong"⟩ ⟨19, "n"⟩ (.ite (.binop .le (.var ⟨19, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.int 2) (.app (.var ⟨14, "ping"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨19, "n"⟩) (.int 1)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.assert (.ite (.app (.var ⟨6, "even"⟩) (.int 10)) (.ite (.app (.var ⟨7, "odd"⟩) (.int 7)) (.binop .eq (.app (.var ⟨14, "ping"⟩) (.int 4)) (.int 6)) (.bool false)) (.bool false))))) (fun _ _ => True) [(⟨6, "even"⟩, even₆_fn.clos), (⟨7, "odd"⟩, odd₇_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [even₆_fn, odd₇_fn]) (.group [even₆_fn, odd₇_fn] [] .nil ⟨even₆_body, odd₇_body, trivial⟩) (top1_wp μ)
