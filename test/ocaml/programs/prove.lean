import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `length`, which has no contract. -/
def length₀_val : Value := .clos [(⟨0, "length"⟩, ⟨1, "%t1"⟩, (.matchList (.var ⟨1, "%t1"⟩) (.int 0) ⟨2, "_"⟩ ⟨3, "t"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨0, "length"⟩) (.var ⟨3, "t"⟩))) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))))] ⟨1, "%t1"⟩ (.matchList (.var ⟨1, "%t1"⟩) (.int 0) ⟨2, "_"⟩ ⟨3, "t"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨0, "length"⟩) (.var ⟨3, "t"⟩))) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) []

/-- `head`, which has no contract. -/
def head₉_val : Value := .clos [] ⟨5, "l"⟩ (.matchList (.var ⟨5, "l"⟩) (.raise (.ctor ⟨6, "Empty"⟩ .unit)) ⟨7, "x"⟩ ⟨8, "_"⟩ (.var ⟨7, "x"⟩)) [(⟨0, "length"⟩, length₀_val)]

/-- `safe_head`, which has no contract. -/
def safe_head₁₃_val : Value := .clos [] ⟨10, "l"⟩ (.tryw (.app (.var ⟨9, "head"⟩) (.var ⟨10, "l"⟩)) ⟨11, "%exn"⟩ (.ctorCase (.var ⟨11, "%exn"⟩) ⟨6, "Empty"⟩ ⟨12, "_"⟩ (.int 0) (.raise (.var ⟨11, "%exn"⟩)))) [(⟨9, "head"⟩, head₉_val), (⟨0, "length"⟩, length₀_val)]

/-- `sum_to`, which has no contract. -/
def sum_to₂₃_val : Value := .clos [] ⟨14, "n"⟩ (.letin ⟨15, "s"⟩ (.ref 0 (.int 0)) (.letin ⟨22, "_"⟩ (.letin ⟨16, "%lo"⟩ (.int 1) (.letin ⟨17, "%hi"⟩ (.var ⟨14, "n"⟩) (.letrec ⟨18, "%for"⟩ ⟨19, "i"⟩ (.ite (.binop .le (.var ⟨19, "i"⟩) (.var ⟨17, "%hi"⟩)) (.letin ⟨21, "_"⟩ (.assign (.var ⟨15, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨15, "s"⟩)) (.var ⟨19, "i"⟩)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.app (.var ⟨18, "%for"⟩) (.binop .add (.var ⟨19, "i"⟩) (.int 1)))) .unit) (.app (.var ⟨18, "%for"⟩) (.var ⟨16, "%lo"⟩))))) (.deref (.var ⟨15, "s"⟩)))) [(⟨13, "safe_head"⟩, safe_head₁₃_val), (⟨9, "head"⟩, head₉_val), (⟨0, "length"⟩, length₀_val)]

/-- `let rec fact n = ...`, with its contract. -/
def fact₂₄_fn : RecFun where
  name := ⟨24, "fact"⟩
  recursive := true
  x := ⟨25, "n"⟩
  body := (.ite (.binop .le (.var ⟨25, "n"⟩) (.int 1)) (.int 1) (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨25, "n"⟩) (.app (.var ⟨24, "fact"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨25, "n"⟩) (.int 1)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨23, "sum_to"⟩, sum_to₂₃_val), (⟨13, "safe_head"⟩, safe_head₁₃_val), (⟨9, "head"⟩, head₉_val), (⟨0, "length"⟩, length₀_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂₅ : Int), arg0 = .int n₂₅ ∧ ((-4611686018427387904) ≤ n₂₅) ∧ (n₂₅ ≤ 4611686018427387903) ∧ (n₂₅ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂₅ : Int) (result₂₈ : Int), arg0 = .int n₂₅ ∧ res = .int result₂₈ ∧ ((-4611686018427387904) ≤ result₂₈) ∧ (result₂₈ ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The proof obligation of `fact`. If the proof fails, write one by hand. -/
theorem fact₂₄_body : fact₂₄_fn.BodyOk .none [fact₂₄_fn] := by
  intro va μ ⟨n₂₅, hva, hpre⟩
  subst hva
  simp [fact₂₄_fn, sum_to₂₃_val, safe_head₁₃_val, head₉_val, length₀_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `fact` meets its contract: every call of `fact` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem fact₂₄_correct : fact₂₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [fact₂₄_fn]) (.cons .nil fact₂₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let l = (1 :: (2 :: (3 :: []))) in (let _ = (let _ = (let %t7 = (fact 5) in (let %t6 = (let %t5 = (sum_to 4) in (let %t4 = (let %t3 = (safe_head []) in (let %t2 = (length l) in (let %r = (%t2 + %t3) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t4 + %t5) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t6 + %t7) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()) in (let _ = (let _ = () in ()) in (if (97 <> 97) then (raise Failure) else ()))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [fact₂₄_fn] (.letin ⟨29, "l"⟩ (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))) (.letin ⟨40, "_"⟩ (.letin ⟨39, "_"⟩ (.letin ⟨30, "%t7"⟩ (.app (.var ⟨24, "fact"⟩) (.int 5)) (.letin ⟨37, "%t6"⟩ (.letin ⟨31, "%t5"⟩ (.app (.var ⟨23, "sum_to"⟩) (.int 4)) (.letin ⟨35, "%t4"⟩ (.letin ⟨32, "%t3"⟩ (.app (.var ⟨13, "safe_head"⟩) .nil) (.letin ⟨33, "%t2"⟩ (.app (.var ⟨0, "length"⟩) (.var ⟨29, "l"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨33, "%t2"⟩) (.var ⟨32, "%t3"⟩)) (.letin ⟨34, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨35, "%t4"⟩) (.var ⟨31, "%t5"⟩)) (.letin ⟨36, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨37, "%t6"⟩) (.var ⟨30, "%t7"⟩)) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit) (.letin ⟨42, "_"⟩ (.letin ⟨41, "_"⟩ .unit .unit) (.ite (.binop .ne (.int 97) (.int 97)) (.raise (.ctor ⟨43, "Failure"⟩ .unit)) .unit)))) (fun _ _ => True) [(⟨24, "fact"⟩, fact₂₄_fn.clos), (⟨23, "sum_to"⟩, sum_to₂₃_val), (⟨13, "safe_head"⟩, safe_head₁₃_val), (⟨9, "head"⟩, head₉_val), (⟨0, "length"⟩, length₀_val)] μ := by
  simp [fact₂₄_fn, sum_to₂₃_val, safe_head₁₃_val, head₉_val, length₀_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let l = (1 :: (2 :: (3 :: []))) in (let _ = (let _ = (let %t7 = (fact 5) in (let %t6 = (let %t5 = (sum_to 4) in (let %t4 = (let %t3 = (safe_head []) in (let %t2 = (length l) in (let %r = (%t2 + %t3) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t4 + %t5) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t6 + %t7) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()) in (let _ = (let _ = () in ()) in (if (97 <> 97) then (raise Failure) else ()))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨29, "l"⟩ (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))) (.letin ⟨40, "_"⟩ (.letin ⟨39, "_"⟩ (.letin ⟨30, "%t7"⟩ (.app (.var ⟨24, "fact"⟩) (.int 5)) (.letin ⟨37, "%t6"⟩ (.letin ⟨31, "%t5"⟩ (.app (.var ⟨23, "sum_to"⟩) (.int 4)) (.letin ⟨35, "%t4"⟩ (.letin ⟨32, "%t3"⟩ (.app (.var ⟨13, "safe_head"⟩) .nil) (.letin ⟨33, "%t2"⟩ (.app (.var ⟨0, "length"⟩) (.var ⟨29, "l"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨33, "%t2"⟩) (.var ⟨32, "%t3"⟩)) (.letin ⟨34, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨35, "%t4"⟩) (.var ⟨31, "%t5"⟩)) (.letin ⟨36, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨37, "%t6"⟩) (.var ⟨30, "%t7"⟩)) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))) .unit) (.letin ⟨42, "_"⟩ (.letin ⟨41, "_"⟩ .unit .unit) (.ite (.binop .ne (.int 97) (.int 97)) (.raise (.ctor ⟨43, "Failure"⟩ .unit)) .unit)))) (fun _ _ => True) [(⟨24, "fact"⟩, fact₂₄_fn.clos), (⟨23, "sum_to"⟩, sum_to₂₃_val), (⟨13, "safe_head"⟩, safe_head₁₃_val), (⟨9, "head"⟩, head₉_val), (⟨0, "length"⟩, length₀_val)] μ :=
  Holds.of_wp (S := .none) (Γ := [fact₂₄_fn]) (.cons .nil fact₂₄_body) (top1_wp μ)
