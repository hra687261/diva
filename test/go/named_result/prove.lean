import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 20 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (r₂₁ : Int) (i₂₂ : Int) (n₁₄ : Int), arg0 = .int r₂₁ ∧ arg1 = .int i₂₂ ∧ ρ.lookup ⟨14, "n"⟩ = some (.int n₁₄) ∧ (isSInt32 n₁₄) ∧ ((0 ≤ n₁₄) ∧ (n₁₄ ≤ 100)) ∧ (isSInt32 r₂₁) ∧ (isSInt32 i₂₂) ∧ (((0 ≤ i₂₂) ∧ (i₂₂ ≤ n₁₄)) ∧ (r₂₁ = (3 * i₂₂)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₄ : Int) («%result₂₈» : Int), ρ.lookup ⟨14, "n"⟩ = some (.int n₁₄) ∧ res = .int «%result₂₈» ∧ (isSInt32 «%result₂₈») ∧ («%result₂₈» = (3 * n₁₄)) }
  | _ => none

/-- `let double n = ...`, with its contract. -/
def double₁₂_fn : RecFun where
  name := ⟨12, "double"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨8, "r"⟩ (.int 0) (.letin ⟨9, "r"⟩ (.var ⟨7, "n"⟩) (.letin ⟨11, "r"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨9, "r"⟩) (.var ⟨7, "n"⟩)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨11, "r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) («%result₁₃» : Int), arg0 = .int n₇ ∧ res = .int «%result₁₃» ∧ (isSInt32 «%result₁₃») ∧ («%result₁₃» = (2 * n₇))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₁₂_body : double₁₂_fn.BodyOk loopContracts [double₁₂_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  simp [double₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₁₂_correct : double₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [double₁₂_fn]) (.cons .nil double₁₂_body) (by simp)

/-- `let triple n = ...`, with its contract. -/
def triple₂₇_fn : RecFun where
  name := ⟨27, "triple"⟩
  recursive := false
  x := ⟨14, "n"⟩
  body := (.letin ⟨15, "r"⟩ (.int 0) (.letin ⟨16, "i"⟩ (.int 0) (.letrec ⟨20, "%loop"⟩ ⟨21, "r"⟩ (.lam ⟨22, "i"⟩ (.ite (.binop .lt (.var ⟨22, "i"⟩) (.var ⟨14, "n"⟩)) (.letin ⟨24, "r"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨21, "r"⟩) (.int 3)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨26, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨22, "i"⟩) (.int 1)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨20, "%loop"⟩) (.var ⟨24, "r"⟩)) (.var ⟨26, "i"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨17, "r"⟩ (.var ⟨21, "r"⟩) (.letin ⟨18, "i"⟩ (.var ⟨22, "i"⟩) (.var ⟨17, "r"⟩)))))) (.app (.app (.var ⟨20, "%loop"⟩) (.var ⟨15, "r"⟩)) (.var ⟨16, "i"⟩)))))
  ρ := [(⟨12, "double"⟩, double₁₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₄ : Int), arg0 = .int n₁₄ ∧ (isSInt32 n₁₄) ∧ ((0 ≤ n₁₄) ∧ (n₁₄ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₄ : Int) («%result₂₈» : Int), arg0 = .int n₁₄ ∧ res = .int «%result₂₈» ∧ (isSInt32 «%result₂₈») ∧ («%result₂₈» = (3 * n₁₄))
      | _, _, _, _ => False }

/-- The proof obligation of `triple`. If the proof fails, write one by hand. -/
theorem triple₂₇_body : triple₂₇_fn.BodyOk loopContracts [triple₂₇_fn, double₁₂_fn] := by
  intro va μ ⟨n₁₄, hva, hpre⟩
  subst hva
  simp [triple₂₇_fn, double₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `triple` meets its contract: every call of `triple` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem triple₂₇_correct : triple₂₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [triple₂₇_fn, double₁₂_fn]) (.cons (.cons .nil double₁₂_body) triple₂₇_body) (by simp)

/-- `let pick b = ...`, with its contract. -/
def pick₃₂_fn : RecFun where
  name := ⟨32, "pick"⟩
  recursive := false
  x := ⟨29, "b"⟩
  body := (.letin ⟨30, "r"⟩ (.int 0) (.letin ⟨31, "r"⟩ (.int 1) (.ite (.var ⟨29, "b"⟩) (.int 2) (.var ⟨31, "r"⟩))))
  ρ := [(⟨27, "triple"⟩, triple₂₇_fn.clos), (⟨12, "double"⟩, double₁₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (b₂₉ : Bool), arg0 = .bool b₂₉ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (b₂₉ : Bool) («%result₃₃» : Int), arg0 = .bool b₂₉ ∧ res = .int «%result₃₃» ∧ (isSInt32 «%result₃₃») ∧ ((«%result₃₃» = 1) ∨ («%result₃₃» = 2))
      | _, _, _, _ => False }

/-- The proof obligation of `pick`. If the proof fails, write one by hand. -/
theorem pick₃₂_body : pick₃₂_fn.BodyOk loopContracts [pick₃₂_fn, triple₂₇_fn, double₁₂_fn] := by
  intro va μ ⟨b₂₉, hva, hpre⟩
  subst hva
  cases b₂₉
  all_goals simp [pick₃₂_fn, triple₂₇_fn, double₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at *
  all_goals split_omega

/-- `pick` meets its contract: every call of `pick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pick₃₂_correct : pick₃₂_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [pick₃₂_fn, triple₂₇_fn, double₁₂_fn]) (.cons (.cons (.cons .nil double₁₂_body) triple₂₇_body) pick₃₂_body) (by simp)

/-- `let never _ = ...`, with its contract. -/
def never₃₆_fn : RecFun where
  name := ⟨36, "never"⟩
  recursive := false
  x := ⟨34, "_"⟩
  body := (.letin ⟨35, "ok"⟩ (.bool false) (.var ⟨35, "ok"⟩))
  ρ := [(⟨32, "pick"⟩, pick₃₂_fn.clos), (⟨27, "triple"⟩, triple₂₇_fn.clos), (⟨12, "double"⟩, double₁₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => arg0 = .unit ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ («%result₃₇» : Bool), arg0 = .unit ∧ res = .bool «%result₃₇» ∧ (¬ («%result₃₇» = true))
      | _, _, _, _ => False }

/-- The proof obligation of `never`. If the proof fails, write one by hand. -/
theorem never₃₆_body : never₃₆_fn.BodyOk loopContracts [never₃₆_fn, pick₃₂_fn, triple₂₇_fn, double₁₂_fn] := by
  intro va μ ⟨hva, hpre⟩
  subst hva
  simp [never₃₆_fn, pick₃₂_fn, triple₂₇_fn, double₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_omega

/-- `never` meets its contract: every call of `never` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem never₃₆_correct : never₃₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [never₃₆_fn, pick₃₂_fn, triple₂₇_fn, double₁₂_fn]) (.cons (.cons (.cons (.cons .nil double₁₂_body) triple₂₇_body) pick₃₂_body) never₃₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let s = (let %r = ((let %r = ((let %r = ((double 3) + (triple 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick true)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick false)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (if (never ()) then (let s = 0 in (let %call = () in (let s = s in s))) else (let %call = () in (let s = s in s))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [never₃₆_fn, pick₃₂_fn, triple₂₇_fn, double₁₂_fn] (.letin ⟨41, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨12, "double"⟩) (.int 3)) (.app (.var ⟨27, "triple"⟩) (.int 4))) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨32, "pick"⟩) (.bool true))) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨32, "pick"⟩) (.bool false))) (.letin ⟨40, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.ite (.app (.var ⟨36, "never"⟩) .unit) (.letin ⟨44, "s"⟩ (.int 0) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨42, "s"⟩ (.var ⟨44, "s"⟩) (.var ⟨42, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨42, "s"⟩ (.var ⟨41, "s"⟩) (.var ⟨42, "s"⟩))))) (fun _ _ => True) [(⟨36, "never"⟩, never₃₆_fn.clos), (⟨32, "pick"⟩, pick₃₂_fn.clos), (⟨27, "triple"⟩, triple₂₇_fn.clos), (⟨12, "double"⟩, double₁₂_fn.clos)] μ := by
  simp [never₃₆_fn, pick₃₂_fn, triple₂₇_fn, double₁₂_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let s = (let %r = ((let %r = ((let %r = ((double 3) + (triple 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick true)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick false)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (if (never ()) then (let s = 0 in (let %call = () in (let s = s in s))) else (let %call = () in (let s = s in s))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨41, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨12, "double"⟩) (.int 3)) (.app (.var ⟨27, "triple"⟩) (.int 4))) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨32, "pick"⟩) (.bool true))) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨32, "pick"⟩) (.bool false))) (.letin ⟨40, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.ite (.app (.var ⟨36, "never"⟩) .unit) (.letin ⟨44, "s"⟩ (.int 0) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨42, "s"⟩ (.var ⟨44, "s"⟩) (.var ⟨42, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨42, "s"⟩ (.var ⟨41, "s"⟩) (.var ⟨42, "s"⟩))))) (fun _ _ => True) [(⟨36, "never"⟩, never₃₆_fn.clos), (⟨32, "pick"⟩, pick₃₂_fn.clos), (⟨27, "triple"⟩, triple₂₇_fn.clos), (⟨12, "double"⟩, double₁₂_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [never₃₆_fn, pick₃₂_fn, triple₂₇_fn, double₁₂_fn]) (.cons (.cons (.cons (.cons .nil double₁₂_body) triple₂₇_body) pick₃₂_body) never₃₆_body) (top1_wp μ)
