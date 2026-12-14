import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `length`, which has no contract. -/
def length₇_val : Value := .clos [(⟨7, "length"⟩, ⟨8, "%t1"⟩, (.matchList (.var ⟨8, "%t1"⟩) (.int 0) ⟨9, "_"⟩ ⟨10, "t"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨7, "length"⟩) (.var ⟨10, "t"⟩))) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))] ⟨8, "%t1"⟩ (.matchList (.var ⟨8, "%t1"⟩) (.int 0) ⟨9, "_"⟩ ⟨10, "t"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨7, "length"⟩) (.var ⟨10, "t"⟩))) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) []

/-- `head`, which has no contract. -/
def head₁₆_val : Value := .clos [] ⟨12, "l"⟩ (.matchList (.var ⟨12, "l"⟩) (.raise (.ctor ⟨13, "Empty"⟩ .unit)) ⟨14, "x"⟩ ⟨15, "_"⟩ (.var ⟨14, "x"⟩)) [(⟨7, "length"⟩, length₇_val)]

/-- `safe_head`, which has no contract. -/
def safe_head₂₀_val : Value := .clos [] ⟨17, "l"⟩ (.tryw (.app (.var ⟨16, "head"⟩) (.var ⟨17, "l"⟩)) ⟨18, "%exn"⟩ (.ctorCase (.var ⟨18, "%exn"⟩) ⟨13, "Empty"⟩ ⟨19, "_"⟩ (.int 0) (.raise (.var ⟨18, "%exn"⟩)))) [(⟨16, "head"⟩, head₁₆_val), (⟨7, "length"⟩, length₇_val)]

/-- `sum_to`, which has no contract. -/
def sum_to₃₀_val : Value := .clos [] ⟨21, "n"⟩ (.letin ⟨22, "s"⟩ (.ref 0 (.int 0)) (.letin ⟨29, "_"⟩ (.letin ⟨23, "%lo"⟩ (.int 1) (.letin ⟨24, "%hi"⟩ (.var ⟨21, "n"⟩) (.letrec ⟨25, "%for"⟩ ⟨26, "i"⟩ (.ite (.binop .le (.var ⟨26, "i"⟩) (.var ⟨24, "%hi"⟩)) (.letin ⟨28, "_"⟩ (.assign (.var ⟨22, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨22, "s"⟩)) (.var ⟨26, "i"⟩)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.app (.var ⟨25, "%for"⟩) (.binop .add (.var ⟨26, "i"⟩) (.int 1)))) .unit) (.app (.var ⟨25, "%for"⟩) (.var ⟨23, "%lo"⟩))))) (.deref (.var ⟨22, "s"⟩)))) [(⟨20, "safe_head"⟩, safe_head₂₀_val), (⟨16, "head"⟩, head₁₆_val), (⟨7, "length"⟩, length₇_val)]

/-- `let rec fact n = ...`, with its contract. -/
def fact₃₁_fn : RecFun where
  name := ⟨31, "fact"⟩
  recursive := true
  x := ⟨32, "n"⟩
  body := (.ite (.binop .le (.var ⟨32, "n"⟩) (.int 1)) (.int 1) (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨32, "n"⟩) (.app (.var ⟨31, "fact"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨32, "n"⟩) (.int 1)) (.letin ⟨33, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨34, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨30, "sum_to"⟩, sum_to₃₀_val), (⟨20, "safe_head"⟩, safe_head₂₀_val), (⟨16, "head"⟩, head₁₆_val), (⟨7, "length"⟩, length₇_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₂ : Int), arg0 = .int n₃₂ ∧ ((-4611686018427387904) ≤ n₃₂) ∧ (n₃₂ ≤ 4611686018427387903) ∧ (n₃₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₂ : Int) (result₃₅ : Int), arg0 = .int n₃₂ ∧ res = .int result₃₅ ∧ ((-4611686018427387904) ≤ result₃₅) ∧ (result₃₅ ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The proof obligation of `fact`. If the proof fails, write one by hand. -/
theorem fact₃₁_body : fact₃₁_fn.BodyOk .none [fact₃₁_fn] := by
  intro va μ ⟨n₃₂, hva, hpre⟩
  subst hva
  simp [fact₃₁_fn, sum_to₃₀_val, safe_head₂₀_val, head₁₆_val, length₇_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `fact` meets its contract: every call of `fact` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem fact₃₁_correct : fact₃₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [fact₃₁_fn]) (.cons .nil fact₃₁_body) (by simp)

/-- The proof obligation of the top-level expression `(let l = (1 :: (2 :: (3 :: []))) in (let _ = (let _ = (let %t7 = (fact 5) in (let %t6 = (let %t5 = (sum_to 4) in (let %t4 = (let %t3 = (safe_head []) in (let %t2 = (length l) in (let %r = (%t2 + %t3) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t4 + %t5) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t6 + %t7) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()) in (let _ = (let _ = () in ()) in (if (97 <> 97) then (raise Failure) else ()))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [fact₃₁_fn] (.letin ⟨36, "l"⟩ (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))) (.letin ⟨47, "_"⟩ (.letin ⟨46, "_"⟩ (.letin ⟨37, "%t7"⟩ (.app (.var ⟨31, "fact"⟩) (.int 5)) (.letin ⟨44, "%t6"⟩ (.letin ⟨38, "%t5"⟩ (.app (.var ⟨30, "sum_to"⟩) (.int 4)) (.letin ⟨42, "%t4"⟩ (.letin ⟨39, "%t3"⟩ (.app (.var ⟨20, "safe_head"⟩) .nil) (.letin ⟨40, "%t2"⟩ (.app (.var ⟨7, "length"⟩) (.var ⟨36, "l"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨40, "%t2"⟩) (.var ⟨39, "%t3"⟩)) (.letin ⟨41, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨42, "%t4"⟩) (.var ⟨38, "%t5"⟩)) (.letin ⟨43, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨44, "%t6"⟩) (.var ⟨37, "%t7"⟩)) (.letin ⟨45, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit) (.letin ⟨49, "_"⟩ (.letin ⟨48, "_"⟩ .unit .unit) (.ite (.binop .ne (.int 97) (.int 97)) (.raise (.ctor ⟨50, "Failure"⟩ .unit)) .unit)))) (fun _ _ => True) [(⟨31, "fact"⟩, fact₃₁_fn.clos), (⟨30, "sum_to"⟩, sum_to₃₀_val), (⟨20, "safe_head"⟩, safe_head₂₀_val), (⟨16, "head"⟩, head₁₆_val), (⟨7, "length"⟩, length₇_val)] μ := by
  simp [fact₃₁_fn, sum_to₃₀_val, safe_head₂₀_val, head₁₆_val, length₇_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let l = (1 :: (2 :: (3 :: []))) in (let _ = (let _ = (let %t7 = (fact 5) in (let %t6 = (let %t5 = (sum_to 4) in (let %t4 = (let %t3 = (safe_head []) in (let %t2 = (length l) in (let %r = (%t2 + %t3) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t4 + %t5) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t6 + %t7) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()) in (let _ = (let _ = () in ()) in (if (97 <> 97) then (raise Failure) else ()))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨36, "l"⟩ (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))) (.letin ⟨47, "_"⟩ (.letin ⟨46, "_"⟩ (.letin ⟨37, "%t7"⟩ (.app (.var ⟨31, "fact"⟩) (.int 5)) (.letin ⟨44, "%t6"⟩ (.letin ⟨38, "%t5"⟩ (.app (.var ⟨30, "sum_to"⟩) (.int 4)) (.letin ⟨42, "%t4"⟩ (.letin ⟨39, "%t3"⟩ (.app (.var ⟨20, "safe_head"⟩) .nil) (.letin ⟨40, "%t2"⟩ (.app (.var ⟨7, "length"⟩) (.var ⟨36, "l"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨40, "%t2"⟩) (.var ⟨39, "%t3"⟩)) (.letin ⟨41, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨42, "%t4"⟩) (.var ⟨38, "%t5"⟩)) (.letin ⟨43, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨44, "%t6"⟩) (.var ⟨37, "%t7"⟩)) (.letin ⟨45, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit) (.letin ⟨49, "_"⟩ (.letin ⟨48, "_"⟩ .unit .unit) (.ite (.binop .ne (.int 97) (.int 97)) (.raise (.ctor ⟨50, "Failure"⟩ .unit)) .unit)))) (fun _ _ => True) [(⟨31, "fact"⟩, fact₃₁_fn.clos), (⟨30, "sum_to"⟩, sum_to₃₀_val), (⟨20, "safe_head"⟩, safe_head₂₀_val), (⟨16, "head"⟩, head₁₆_val), (⟨7, "length"⟩, length₇_val)] μ :=
  Holds.of_wp (S := .none) (Γ := [fact₃₁_fn]) (.cons .nil fact₃₁_body) (top1_wp μ)
