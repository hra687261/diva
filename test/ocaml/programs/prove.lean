import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `length`, which has no contract. -/
def length₆_val : Value := .clos [(⟨6, "length"⟩, ⟨7, "%t1"⟩, (.matchList (.var ⟨7, "%t1"⟩) (.int 0) ⟨8, "_"⟩ ⟨9, "t"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨6, "length"⟩) (.var ⟨9, "t"⟩))) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))))] ⟨7, "%t1"⟩ (.matchList (.var ⟨7, "%t1"⟩) (.int 0) ⟨8, "_"⟩ ⟨9, "t"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨6, "length"⟩) (.var ⟨9, "t"⟩))) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) []

/-- `head`, which has no contract. -/
def head₁₄_val : Value := .clos [] ⟨11, "l"⟩ (.matchList (.var ⟨11, "l"⟩) (.raise (.ctor "Empty" .unit)) ⟨12, "x"⟩ ⟨13, "_"⟩ (.var ⟨12, "x"⟩)) [(⟨6, "length"⟩, length₆_val)]

/-- `safe_head`, which has no contract. -/
def safe_head₁₈_val : Value := .clos [] ⟨15, "l"⟩ (.tryw (.app (.var ⟨14, "head"⟩) (.var ⟨15, "l"⟩)) ⟨16, "%exn"⟩ (.ctorCase (.var ⟨16, "%exn"⟩) "Empty" ⟨17, "_"⟩ (.int 0) (.raise (.var ⟨16, "%exn"⟩)))) [(⟨14, "head"⟩, head₁₄_val), (⟨6, "length"⟩, length₆_val)]

/-- `sum_to`, which has no contract. -/
def sum_to₂₈_val : Value := .clos [] ⟨19, "n"⟩ (.letin ⟨20, "s"⟩ (.ref 0 (.int 0)) (.letin ⟨27, "_"⟩ (.letin ⟨21, "%lo"⟩ (.int 1) (.letin ⟨22, "%hi"⟩ (.var ⟨19, "n"⟩) (.letrec ⟨23, "%for"⟩ ⟨24, "i"⟩ (.ite (.binop .le (.var ⟨24, "i"⟩) (.var ⟨22, "%hi"⟩)) (.letin ⟨26, "_"⟩ (.assign (.var ⟨20, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.deref (.var ⟨20, "s"⟩)) (.var ⟨24, "i"⟩)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.app (.var ⟨23, "%for"⟩) (.binop .add (.var ⟨24, "i"⟩) (.int 1)))) .unit) (.app (.var ⟨23, "%for"⟩) (.var ⟨21, "%lo"⟩))))) (.deref (.var ⟨20, "s"⟩)))) [(⟨18, "safe_head"⟩, safe_head₁₈_val), (⟨14, "head"⟩, head₁₄_val), (⟨6, "length"⟩, length₆_val)]

/-- `let rec fact n = ...`, with its contract. -/
def fact₂₉_fn : RecFun where
  name := ⟨29, "fact"⟩
  f := some ⟨29, "fact"⟩
  x := ⟨30, "n"⟩
  body := (.ite (.binop .le (.var ⟨30, "n"⟩) (.int 1)) (.int 1) (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨30, "n"⟩) (.app (.var ⟨29, "fact"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨30, "n"⟩) (.int 1)) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨28, "sum_to"⟩, sum_to₂₈_val), (⟨18, "safe_head"⟩, safe_head₁₈_val), (⟨14, "head"⟩, head₁₄_val), (⟨6, "length"⟩, length₆_val)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₀ : Int), arg0 = .int n₃₀ ∧ ((-4611686018427387904) ≤ n₃₀) ∧ (n₃₀ ≤ 4611686018427387903) ∧ (n₃₀ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₀ : Int) (result₃₃ : Int), arg0 = .int n₃₀ ∧ res = .int result₃₃ ∧ ((-4611686018427387904) ≤ result₃₃) ∧ (result₃₃ ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The proof obligation of `fact`. If the proof fails, write one by hand. -/
theorem fact₂₉_body : fact₂₉_fn.BodyOk .none [fact₂₉_fn] := by
  intro va μ ⟨n₃₀, hva, hpre⟩
  subst hva
  simp [fact₂₉_fn, sum_to₂₈_val, safe_head₁₈_val, head₁₄_val, length₆_val, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `fact` meets its contract: every call of `fact` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem fact₂₉_correct : fact₂₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [fact₂₉_fn]) (.cons .nil fact₂₉_body) (by simp)

/-- The proof obligation of the top-level expression `(let l = (1 :: (2 :: (3 :: []))) in (let _ = (let _ = (let %t7 = (fact 5) in (let %t6 = (let %t5 = (sum_to 4) in (let %t4 = (let %t3 = (safe_head []) in (let %t2 = (length l) in (let %r = (%t2 + %t3) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t4 + %t5) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t6 + %t7) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()) in (let _ = (let _ = () in ()) in (if (97 <> 97) then (raise Failure) else ()))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [fact₂₉_fn] (.letin ⟨34, "l"⟩ (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))) (.letin ⟨45, "_"⟩ (.letin ⟨44, "_"⟩ (.letin ⟨35, "%t7"⟩ (.app (.var ⟨29, "fact"⟩) (.int 5)) (.letin ⟨42, "%t6"⟩ (.letin ⟨36, "%t5"⟩ (.app (.var ⟨28, "sum_to"⟩) (.int 4)) (.letin ⟨40, "%t4"⟩ (.letin ⟨37, "%t3"⟩ (.app (.var ⟨18, "safe_head"⟩) .nil) (.letin ⟨38, "%t2"⟩ (.app (.var ⟨6, "length"⟩) (.var ⟨34, "l"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨38, "%t2"⟩) (.var ⟨37, "%t3"⟩)) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨40, "%t4"⟩) (.var ⟨36, "%t5"⟩)) (.letin ⟨41, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨42, "%t6"⟩) (.var ⟨35, "%t7"⟩)) (.letin ⟨43, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit) (.letin ⟨47, "_"⟩ (.letin ⟨46, "_"⟩ .unit .unit) (.ite (.binop .ne (.int 97) (.int 97)) (.raise (.ctor "Failure" .unit)) .unit)))) (fun _ _ => True) [(⟨29, "fact"⟩, fact₂₉_fn.clos), (⟨28, "sum_to"⟩, sum_to₂₈_val), (⟨18, "safe_head"⟩, safe_head₁₈_val), (⟨14, "head"⟩, head₁₄_val), (⟨6, "length"⟩, length₆_val)] μ := by
  simp [fact₂₉_fn, sum_to₂₈_val, safe_head₁₈_val, head₁₄_val, length₆_val, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(let l = (1 :: (2 :: (3 :: []))) in (let _ = (let _ = (let %t7 = (fact 5) in (let %t6 = (let %t5 = (sum_to 4) in (let %t4 = (let %t3 = (safe_head []) in (let %t2 = (length l) in (let %r = (%t2 + %t3) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t4 + %t5) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in (let %r = (%t6 + %t7) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r)))) in ()) in (let _ = (let _ = () in ()) in (if (97 <> 97) then (raise Failure) else ()))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨34, "l"⟩ (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))) (.letin ⟨45, "_"⟩ (.letin ⟨44, "_"⟩ (.letin ⟨35, "%t7"⟩ (.app (.var ⟨29, "fact"⟩) (.int 5)) (.letin ⟨42, "%t6"⟩ (.letin ⟨36, "%t5"⟩ (.app (.var ⟨28, "sum_to"⟩) (.int 4)) (.letin ⟨40, "%t4"⟩ (.letin ⟨37, "%t3"⟩ (.app (.var ⟨18, "safe_head"⟩) .nil) (.letin ⟨38, "%t2"⟩ (.app (.var ⟨6, "length"⟩) (.var ⟨34, "l"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨38, "%t2"⟩) (.var ⟨37, "%t3"⟩)) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨40, "%t4"⟩) (.var ⟨36, "%t5"⟩)) (.letin ⟨41, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨42, "%t6"⟩) (.var ⟨35, "%t7"⟩)) (.letin ⟨43, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨4, "%r"⟩))))) .unit) (.letin ⟨47, "_"⟩ (.letin ⟨46, "_"⟩ .unit .unit) (.ite (.binop .ne (.int 97) (.int 97)) (.raise (.ctor "Failure" .unit)) .unit)))) (fun _ _ => True) [(⟨29, "fact"⟩, fact₂₉_fn.clos), (⟨28, "sum_to"⟩, sum_to₂₈_val), (⟨18, "safe_head"⟩, safe_head₁₈_val), (⟨14, "head"⟩, head₁₄_val), (⟨6, "length"⟩, length₆_val)] μ :=
  Holds.of_wp (S := .none) (Γ := [fact₂₉_fn]) (.cons .nil fact₂₉_body) (top1_wp μ)
