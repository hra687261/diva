import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The functions of `let rec even and odd`: the name, the parameter and the
    body of each one. -/
def even₈_group : Group := [
  (⟨8, "even"⟩, ⟨10, "n"⟩, (.ite (.binop .eq (.var ⟨10, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨9, "odd"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨10, "n"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))),
  (⟨9, "odd"⟩, ⟨13, "n"⟩, (.ite (.binop .eq (.var ⟨13, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨8, "even"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨13, "n"⟩) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))))]

/-- `let rec even n = ...`, with its contract. -/
def even₈_fn : RecFun where
  name := ⟨8, "even"⟩
  recursive := true
  x := ⟨10, "n"⟩
  body := (.ite (.binop .eq (.var ⟨10, "n"⟩) (.int 0)) (.bool true) (.app (.var ⟨9, "odd"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨10, "n"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₀ : Int), arg0 = .int n₁₀ ∧ ((-4611686018427387904) ≤ n₁₀) ∧ (n₁₀ ≤ 4611686018427387903) ∧ (n₁₀ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₀ : Int) (result₁₂ : Bool), arg0 = .int n₁₀ ∧ res = .bool result₁₂ ∧ True
      | _, _, _, _ => False }
  group := even₈_group

/-- `let rec odd n = ...`, with its contract. -/
def odd₉_fn : RecFun where
  name := ⟨9, "odd"⟩
  recursive := true
  x := ⟨13, "n"⟩
  body := (.ite (.binop .eq (.var ⟨13, "n"⟩) (.int 0)) (.bool false) (.app (.var ⟨8, "even"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨13, "n"⟩) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₃ : Int), arg0 = .int n₁₃ ∧ ((-4611686018427387904) ≤ n₁₃) ∧ (n₁₃ ≤ 4611686018427387903) ∧ (n₁₃ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₃ : Int) (result₁₅ : Bool), arg0 = .int n₁₃ ∧ res = .bool result₁₅ ∧ True
      | _, _, _, _ => False }
  group := even₈_group

/-- The proof obligation of `even`. If the proof fails, write one by hand. -/
theorem even₈_body : even₈_fn.BodyOk .none [even₈_fn, odd₉_fn] := by
  intro va μ ⟨n₁₀, hva, hpre⟩
  subst hva
  simp [odd₉_fn, even₈_fn, even₈_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `odd`. If the proof fails, write one by hand. -/
theorem odd₉_body : odd₉_fn.BodyOk .none [even₈_fn, odd₉_fn] := by
  intro va μ ⟨n₁₃, hva, hpre⟩
  subst hva
  simp [odd₉_fn, even₈_fn, even₈_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `even` meets its contract: every call of `even` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem even₈_correct : even₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₈_fn, odd₉_fn]) (.group [even₈_fn, odd₉_fn] [] .nil ⟨even₈_body, odd₉_body, trivial⟩) (by simp)

/-- `odd` meets its contract: every call of `odd` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem odd₉_correct : odd₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₈_fn, odd₉_fn]) (.group [even₈_fn, odd₉_fn] [] .nil ⟨even₈_body, odd₉_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(let rec ping n = (if (n <= 0) then 0 else (let %r = (1 + (pong (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) and pong n = (if (n <= 0) then 0 else (let %r = (2 + (ping (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in (assert (if (even 10) then (if (odd 7) then ((ping 4) = 6) else false) else false)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [even₈_fn, odd₉_fn] (.letand ⟨16, "ping"⟩ ⟨18, "n"⟩ (.ite (.binop .le (.var ⟨18, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨17, "pong"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨18, "n"⟩) (.int 1)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letrec ⟨17, "pong"⟩ ⟨21, "n"⟩ (.ite (.binop .le (.var ⟨21, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.int 2) (.app (.var ⟨16, "ping"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨21, "n"⟩) (.int 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.assert (.ite (.app (.var ⟨8, "even"⟩) (.int 10)) (.ite (.app (.var ⟨9, "odd"⟩) (.int 7)) (.binop .eq (.app (.var ⟨16, "ping"⟩) (.int 4)) (.int 6)) (.bool false)) (.bool false))))) (fun _ _ => True) [(⟨8, "even"⟩, even₈_fn.clos), (⟨9, "odd"⟩, odd₉_fn.clos)] μ := by
  simp [odd₉_fn, even₈_fn, even₈_group, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let rec ping n = (if (n <= 0) then 0 else (let %r = (1 + (pong (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) and pong n = (if (n <= 0) then 0 else (let %r = (2 + (ping (let %r = (n - 1) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in (assert (if (even 10) then (if (odd 7) then ((ping 4) = 6) else false) else false)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letand ⟨16, "ping"⟩ ⟨18, "n"⟩ (.ite (.binop .le (.var ⟨18, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨17, "pong"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨18, "n"⟩) (.int 1)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letrec ⟨17, "pong"⟩ ⟨21, "n"⟩ (.ite (.binop .le (.var ⟨21, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.int 2) (.app (.var ⟨16, "ping"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨21, "n"⟩) (.int 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.assert (.ite (.app (.var ⟨8, "even"⟩) (.int 10)) (.ite (.app (.var ⟨9, "odd"⟩) (.int 7)) (.binop .eq (.app (.var ⟨16, "ping"⟩) (.int 4)) (.int 6)) (.bool false)) (.bool false))))) (fun _ _ => True) [(⟨8, "even"⟩, even₈_fn.clos), (⟨9, "odd"⟩, odd₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [even₈_fn, odd₉_fn]) (.group [even₈_fn, odd₉_fn] [] .nil ⟨even₈_body, odd₉_body, trivial⟩) (top1_wp μ)
