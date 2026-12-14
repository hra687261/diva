import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `length`, which has no contract. -/
def length₈_val : Value := .clos [(⟨8, "length"⟩, ⟨9, "%t1"⟩, (.matchList (.var ⟨9, "%t1"⟩) (.int 0) ⟨10, "_"⟩ ⟨11, "t"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨8, "length"⟩) (.var ⟨11, "t"⟩))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))] ⟨9, "%t1"⟩ (.matchList (.var ⟨9, "%t1"⟩) (.int 0) ⟨10, "_"⟩ ⟨11, "t"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨8, "length"⟩) (.var ⟨11, "t"⟩))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) []

/-- `head`, which has no contract. -/
def head₁₇_val : Value := .clos [] ⟨13, "l"⟩ (.matchList (.var ⟨13, "l"⟩) (.raise (.ctor ⟨14, "Empty"⟩ .unit)) ⟨15, "x"⟩ ⟨16, "_"⟩ (.var ⟨15, "x"⟩)) [(⟨8, "length"⟩, length₈_val)]

/-- `safe_head`, which has no contract. -/
def safe_head₂₁_val : Value := .clos [] ⟨18, "l"⟩ (.tryw (.app (.var ⟨17, "head"⟩) (.var ⟨18, "l"⟩)) ⟨19, "%exn"⟩ (.ctorCase (.var ⟨19, "%exn"⟩) ⟨14, "Empty"⟩ ⟨20, "_"⟩ (.int 0) (.raise (.var ⟨19, "%exn"⟩)))) [(⟨17, "head"⟩, head₁₇_val), (⟨8, "length"⟩, length₈_val)]

/-- `sum_to`, which has no contract. -/
def sum_to₃₁_val : Value := .clos [] ⟨22, "n"⟩ (.letin ⟨23, "s"⟩ (.ref 0 (.int 0)) (.letin ⟨30, "_"⟩ (.letin ⟨24, "%lo"⟩ (.int 1) (.letin ⟨25, "%hi"⟩ (.var ⟨22, "n"⟩) (.letrec ⟨26, "%for"⟩ ⟨27, "i"⟩ (.ite (.binop .le (.var ⟨27, "i"⟩) (.var ⟨25, "%hi"⟩)) (.letin ⟨29, "_"⟩ (.assign (.var ⟨23, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨23, "s"⟩)) (.var ⟨27, "i"⟩)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.app (.var ⟨26, "%for"⟩) (.binop .add (.var ⟨27, "i"⟩) (.int 1)))) .unit) (.app (.var ⟨26, "%for"⟩) (.var ⟨24, "%lo"⟩))))) (.deref (.var ⟨23, "s"⟩)))) [(⟨21, "safe_head"⟩, safe_head₂₁_val), (⟨17, "head"⟩, head₁₇_val), (⟨8, "length"⟩, length₈_val)]

/-- `let rec fact n = ...`, with its contract. -/
def fact₃₂_fn : RecFun where
  name := ⟨32, "fact"⟩
  recursive := true
  x := ⟨33, "n"⟩
  body := (.ite (.binop .le (.var ⟨33, "n"⟩) (.int 1)) (.int 1) (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨33, "n"⟩) (.app (.var ⟨32, "fact"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨33, "n"⟩) (.int 1)) (.letin ⟨34, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨35, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨31, "sum_to"⟩, sum_to₃₁_val), (⟨21, "safe_head"⟩, safe_head₂₁_val), (⟨17, "head"⟩, head₁₇_val), (⟨8, "length"⟩, length₈_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₃ : Int), arg0 = .int n₃₃ ∧ ((-4611686018427387904) ≤ n₃₃) ∧ (n₃₃ ≤ 4611686018427387903) ∧ (n₃₃ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₃ : Int) (result₃₆ : Int), arg0 = .int n₃₃ ∧ res = .int result₃₆ ∧ ((-4611686018427387904) ≤ result₃₆) ∧ (result₃₆ ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The proof obligation of `fact`. If the proof fails, write one by hand. -/
theorem fact₃₂_body : fact₃₂_fn.BodyOk .none [fact₃₂_fn] := by
  intro va μ ⟨n₃₃, hva, hpre⟩
  subst hva
  simp [fact₃₂_fn, sum_to₃₁_val, safe_head₂₁_val, head₁₇_val, length₈_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `fact` meets its contract: every call of `fact` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem fact₃₂_correct : fact₃₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [fact₃₂_fn]) (.cons .nil fact₃₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let l = (1 :: (2 :: (3 :: []))) in (let _ = (let _ = (let %t7 = (fact 5) in (let %t6 = (let %t5 = (sum_to 4) in (let %t4 = (let %t3 = (safe_head []) in (let %t2 = (length l) in (let %r = (%t2 + %t3) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t4 + %t5) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t6 + %t7) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()) in (let _ = (let _ = () in ()) in (if (97 <> 97) then (raise Failure) else ()))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [fact₃₂_fn] (.letin ⟨37, "l"⟩ (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))) (.letin ⟨48, "_"⟩ (.letin ⟨47, "_"⟩ (.letin ⟨38, "%t7"⟩ (.app (.var ⟨32, "fact"⟩) (.int 5)) (.letin ⟨45, "%t6"⟩ (.letin ⟨39, "%t5"⟩ (.app (.var ⟨31, "sum_to"⟩) (.int 4)) (.letin ⟨43, "%t4"⟩ (.letin ⟨40, "%t3"⟩ (.app (.var ⟨21, "safe_head"⟩) .nil) (.letin ⟨41, "%t2"⟩ (.app (.var ⟨8, "length"⟩) (.var ⟨37, "l"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨41, "%t2"⟩) (.var ⟨40, "%t3"⟩)) (.letin ⟨42, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨43, "%t4"⟩) (.var ⟨39, "%t5"⟩)) (.letin ⟨44, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨45, "%t6"⟩) (.var ⟨38, "%t7"⟩)) (.letin ⟨46, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit) (.letin ⟨50, "_"⟩ (.letin ⟨49, "_"⟩ .unit .unit) (.ite (.binop .ne (.int 97) (.int 97)) (.raise (.ctor ⟨51, "Failure"⟩ .unit)) .unit)))) (fun _ _ => True) [(⟨32, "fact"⟩, fact₃₂_fn.clos), (⟨31, "sum_to"⟩, sum_to₃₁_val), (⟨21, "safe_head"⟩, safe_head₂₁_val), (⟨17, "head"⟩, head₁₇_val), (⟨8, "length"⟩, length₈_val)] μ := by
  simp [fact₃₂_fn, sum_to₃₁_val, safe_head₂₁_val, head₁₇_val, length₈_val, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let l = (1 :: (2 :: (3 :: []))) in (let _ = (let _ = (let %t7 = (fact 5) in (let %t6 = (let %t5 = (sum_to 4) in (let %t4 = (let %t3 = (safe_head []) in (let %t2 = (length l) in (let %r = (%t2 + %t3) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t4 + %t5) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t6 + %t7) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()) in (let _ = (let _ = () in ()) in (if (97 <> 97) then (raise Failure) else ()))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨37, "l"⟩ (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))) (.letin ⟨48, "_"⟩ (.letin ⟨47, "_"⟩ (.letin ⟨38, "%t7"⟩ (.app (.var ⟨32, "fact"⟩) (.int 5)) (.letin ⟨45, "%t6"⟩ (.letin ⟨39, "%t5"⟩ (.app (.var ⟨31, "sum_to"⟩) (.int 4)) (.letin ⟨43, "%t4"⟩ (.letin ⟨40, "%t3"⟩ (.app (.var ⟨21, "safe_head"⟩) .nil) (.letin ⟨41, "%t2"⟩ (.app (.var ⟨8, "length"⟩) (.var ⟨37, "l"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨41, "%t2"⟩) (.var ⟨40, "%t3"⟩)) (.letin ⟨42, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨43, "%t4"⟩) (.var ⟨39, "%t5"⟩)) (.letin ⟨44, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨45, "%t6"⟩) (.var ⟨38, "%t7"⟩)) (.letin ⟨46, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit) (.letin ⟨50, "_"⟩ (.letin ⟨49, "_"⟩ .unit .unit) (.ite (.binop .ne (.int 97) (.int 97)) (.raise (.ctor ⟨51, "Failure"⟩ .unit)) .unit)))) (fun _ _ => True) [(⟨32, "fact"⟩, fact₃₂_fn.clos), (⟨31, "sum_to"⟩, sum_to₃₁_val), (⟨21, "safe_head"⟩, safe_head₂₁_val), (⟨17, "head"⟩, head₁₇_val), (⟨8, "length"⟩, length₈_val)] μ :=
  Holds.of_wp (S := .none) (Γ := [fact₃₂_fn]) (.cons .nil fact₃₂_body) (top1_wp μ)
