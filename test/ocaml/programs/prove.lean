import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `length`, which has no contract. -/
def length₆_val : Value := .clos [(⟨6, "length"⟩, ⟨7, "%t1"⟩, (.matchList (.var ⟨7, "%t1"⟩) (.int 0) ⟨8, "_"⟩ ⟨9, "t"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨6, "length"⟩) (.var ⟨9, "t"⟩))) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))] ⟨7, "%t1"⟩ (.matchList (.var ⟨7, "%t1"⟩) (.int 0) ⟨8, "_"⟩ ⟨9, "t"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨6, "length"⟩) (.var ⟨9, "t"⟩))) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) []

/-- `head`, which has no contract. -/
def head₁₅_val : Value := .clos [] ⟨11, "l"⟩ (.matchList (.var ⟨11, "l"⟩) (.raise (.ctor ⟨12, "Empty"⟩ .unit)) ⟨13, "x"⟩ ⟨14, "_"⟩ (.var ⟨13, "x"⟩)) [(⟨6, "length"⟩, length₆_val)]

/-- `safe_head`, which has no contract. -/
def safe_head₁₉_val : Value := .clos [] ⟨16, "l"⟩ (.tryw (.app (.var ⟨15, "head"⟩) (.var ⟨16, "l"⟩)) ⟨17, "%exn"⟩ (.ctorCase (.var ⟨17, "%exn"⟩) ⟨12, "Empty"⟩ ⟨18, "_"⟩ (.int 0) (.raise (.var ⟨17, "%exn"⟩)))) [(⟨15, "head"⟩, head₁₅_val), (⟨6, "length"⟩, length₆_val)]

/-- `sum_to`, which has no contract. -/
def sum_to₂₉_val : Value := .clos [] ⟨20, "n"⟩ (.letin ⟨21, "s"⟩ (.ref 0 (.int 0)) (.letin ⟨28, "_"⟩ (.letin ⟨22, "%lo"⟩ (.int 1) (.letin ⟨23, "%hi"⟩ (.var ⟨20, "n"⟩) (.letrec ⟨24, "%for"⟩ ⟨25, "i"⟩ (.ite (.binop .le (.var ⟨25, "i"⟩) (.var ⟨23, "%hi"⟩)) (.letin ⟨27, "_"⟩ (.assign (.var ⟨21, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨21, "s"⟩)) (.var ⟨25, "i"⟩)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.app (.var ⟨24, "%for"⟩) (.binop .add (.var ⟨25, "i"⟩) (.int 1)))) .unit) (.app (.var ⟨24, "%for"⟩) (.var ⟨22, "%lo"⟩))))) (.deref (.var ⟨21, "s"⟩)))) [(⟨19, "safe_head"⟩, safe_head₁₉_val), (⟨15, "head"⟩, head₁₅_val), (⟨6, "length"⟩, length₆_val)]

/-- `let rec fact n = ...`, with its contract. -/
def fact₃₀_fn : RecFun where
  name := ⟨30, "fact"⟩
  recursive := true
  x := ⟨31, "n"⟩
  body := (.ite (.binop .le (.var ⟨31, "n"⟩) (.int 1)) (.int 1) (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨31, "n"⟩) (.app (.var ⟨30, "fact"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨31, "n"⟩) (.int 1)) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨33, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨29, "sum_to"⟩, sum_to₂₉_val), (⟨19, "safe_head"⟩, safe_head₁₉_val), (⟨15, "head"⟩, head₁₅_val), (⟨6, "length"⟩, length₆_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₁ : Int), arg0 = .int n₃₁ ∧ ((-4611686018427387904) ≤ n₃₁) ∧ (n₃₁ ≤ 4611686018427387903) ∧ (n₃₁ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₁ : Int) (result₃₄ : Int), arg0 = .int n₃₁ ∧ res = .int result₃₄ ∧ ((-4611686018427387904) ≤ result₃₄) ∧ (result₃₄ ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The proof obligation of `fact`. If the proof fails, write one by hand. -/
theorem fact₃₀_body : fact₃₀_fn.BodyOk .none [fact₃₀_fn] := by
  intro va μ ⟨n₃₁, hva, hpre⟩
  subst hva
  simp [fact₃₀_fn, sum_to₂₉_val, safe_head₁₉_val, head₁₅_val, length₆_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `fact` meets its contract: every call of `fact` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem fact₃₀_correct : fact₃₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [fact₃₀_fn]) (.cons .nil fact₃₀_body) (by simp)

/-- The proof obligation of the top-level expression `(let l = (1 :: (2 :: (3 :: []))) in (let _ = (let _ = (let %t7 = (fact 5) in (let %t6 = (let %t5 = (sum_to 4) in (let %t4 = (let %t3 = (safe_head []) in (let %t2 = (length l) in (let %r = (%t2 + %t3) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t4 + %t5) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t6 + %t7) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()) in (let _ = (let _ = () in ()) in (if (97 <> 97) then (raise Failure) else ()))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [fact₃₀_fn] (.letin ⟨35, "l"⟩ (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))) (.letin ⟨46, "_"⟩ (.letin ⟨45, "_"⟩ (.letin ⟨36, "%t7"⟩ (.app (.var ⟨30, "fact"⟩) (.int 5)) (.letin ⟨43, "%t6"⟩ (.letin ⟨37, "%t5"⟩ (.app (.var ⟨29, "sum_to"⟩) (.int 4)) (.letin ⟨41, "%t4"⟩ (.letin ⟨38, "%t3"⟩ (.app (.var ⟨19, "safe_head"⟩) .nil) (.letin ⟨39, "%t2"⟩ (.app (.var ⟨6, "length"⟩) (.var ⟨35, "l"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨39, "%t2"⟩) (.var ⟨38, "%t3"⟩)) (.letin ⟨40, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨41, "%t4"⟩) (.var ⟨37, "%t5"⟩)) (.letin ⟨42, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨43, "%t6"⟩) (.var ⟨36, "%t7"⟩)) (.letin ⟨44, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit) (.letin ⟨48, "_"⟩ (.letin ⟨47, "_"⟩ .unit .unit) (.ite (.binop .ne (.int 97) (.int 97)) (.raise (.ctor ⟨49, "Failure"⟩ .unit)) .unit)))) (fun _ _ => True) [(⟨30, "fact"⟩, fact₃₀_fn.clos), (⟨29, "sum_to"⟩, sum_to₂₉_val), (⟨19, "safe_head"⟩, safe_head₁₉_val), (⟨15, "head"⟩, head₁₅_val), (⟨6, "length"⟩, length₆_val)] μ := by
  simp [fact₃₀_fn, sum_to₂₉_val, safe_head₁₉_val, head₁₅_val, length₆_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let l = (1 :: (2 :: (3 :: []))) in (let _ = (let _ = (let %t7 = (fact 5) in (let %t6 = (let %t5 = (sum_to 4) in (let %t4 = (let %t3 = (safe_head []) in (let %t2 = (length l) in (let %r = (%t2 + %t3) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t4 + %t5) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t6 + %t7) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()) in (let _ = (let _ = () in ()) in (if (97 <> 97) then (raise Failure) else ()))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨35, "l"⟩ (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))) (.letin ⟨46, "_"⟩ (.letin ⟨45, "_"⟩ (.letin ⟨36, "%t7"⟩ (.app (.var ⟨30, "fact"⟩) (.int 5)) (.letin ⟨43, "%t6"⟩ (.letin ⟨37, "%t5"⟩ (.app (.var ⟨29, "sum_to"⟩) (.int 4)) (.letin ⟨41, "%t4"⟩ (.letin ⟨38, "%t3"⟩ (.app (.var ⟨19, "safe_head"⟩) .nil) (.letin ⟨39, "%t2"⟩ (.app (.var ⟨6, "length"⟩) (.var ⟨35, "l"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨39, "%t2"⟩) (.var ⟨38, "%t3"⟩)) (.letin ⟨40, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨41, "%t4"⟩) (.var ⟨37, "%t5"⟩)) (.letin ⟨42, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨43, "%t6"⟩) (.var ⟨36, "%t7"⟩)) (.letin ⟨44, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit) (.letin ⟨48, "_"⟩ (.letin ⟨47, "_"⟩ .unit .unit) (.ite (.binop .ne (.int 97) (.int 97)) (.raise (.ctor ⟨49, "Failure"⟩ .unit)) .unit)))) (fun _ _ => True) [(⟨30, "fact"⟩, fact₃₀_fn.clos), (⟨29, "sum_to"⟩, sum_to₂₉_val), (⟨19, "safe_head"⟩, safe_head₁₉_val), (⟨15, "head"⟩, head₁₅_val), (⟨6, "length"⟩, length₆_val)] μ :=
  Holds.of_wp (S := .none) (Γ := [fact₃₀_fn]) (.cons .nil fact₃₀_body) (top1_wp μ)
