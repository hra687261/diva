import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 21 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (r₂₂ : Int) (i₂₃ : Int) (n₁₅ : Int), arg0 = .int r₂₂ ∧ arg1 = .int i₂₃ ∧ ρ.lookup ⟨15, "n"⟩ = some (.int n₁₅) ∧ (isSInt32 n₁₅) ∧ ((0 ≤ n₁₅) ∧ (n₁₅ ≤ 100)) ∧ (isSInt32 r₂₂) ∧ (isSInt32 i₂₃) ∧ (((0 ≤ i₂₃) ∧ (i₂₃ ≤ n₁₅)) ∧ (r₂₂ = (3 * i₂₃)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₅ : Int) («%result₂₉» : Int), ρ.lookup ⟨15, "n"⟩ = some (.int n₁₅) ∧ res = .int «%result₂₉» ∧ (isSInt32 «%result₂₉») ∧ («%result₂₉» = (3 * n₁₅)) }
  | _ => none

/-- `let double n = ...`, with its contract. -/
def double₁₃_fn : RecFun where
  name := ⟨13, "double"⟩
  recursive := false
  x := ⟨8, "n"⟩
  body := (.letin ⟨9, "r"⟩ (.int 0) (.letin ⟨10, "r"⟩ (.var ⟨8, "n"⟩) (.letin ⟨12, "r"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨10, "r"⟩) (.var ⟨8, "n"⟩)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨12, "r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) («%result₁₄» : Int), arg0 = .int n₈ ∧ res = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») ∧ («%result₁₄» = (2 * n₈))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₁₃_body : double₁₃_fn.BodyOk loopContracts [double₁₃_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  simp [double₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₁₃_correct : double₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [double₁₃_fn]) (.cons .nil double₁₃_body) (by simp)

/-- `let triple n = ...`, with its contract. -/
def triple₂₈_fn : RecFun where
  name := ⟨28, "triple"⟩
  recursive := false
  x := ⟨15, "n"⟩
  body := (.letin ⟨16, "r"⟩ (.int 0) (.letin ⟨17, "i"⟩ (.int 0) (.letrec ⟨21, "%loop"⟩ ⟨22, "r"⟩ (.lam ⟨23, "i"⟩ (.ite (.binop .lt (.var ⟨23, "i"⟩) (.var ⟨15, "n"⟩)) (.letin ⟨25, "r"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨22, "r"⟩) (.int 3)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨27, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨23, "i"⟩) (.int 1)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨21, "%loop"⟩) (.var ⟨25, "r"⟩)) (.var ⟨27, "i"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨18, "r"⟩ (.var ⟨22, "r"⟩) (.letin ⟨19, "i"⟩ (.var ⟨23, "i"⟩) (.var ⟨18, "r"⟩)))))) (.app (.app (.var ⟨21, "%loop"⟩) (.var ⟨16, "r"⟩)) (.var ⟨17, "i"⟩)))))
  ρ := [(⟨13, "double"⟩, double₁₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₅ : Int), arg0 = .int n₁₅ ∧ (isSInt32 n₁₅) ∧ ((0 ≤ n₁₅) ∧ (n₁₅ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₅ : Int) («%result₂₉» : Int), arg0 = .int n₁₅ ∧ res = .int «%result₂₉» ∧ (isSInt32 «%result₂₉») ∧ («%result₂₉» = (3 * n₁₅))
      | _, _, _, _ => False }

/-- The proof obligation of `triple`. If the proof fails, write one by hand. -/
theorem triple₂₈_body : triple₂₈_fn.BodyOk loopContracts [triple₂₈_fn, double₁₃_fn] := by
  intro va μ ⟨n₁₅, hva, hpre⟩
  subst hva
  simp [triple₂₈_fn, double₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `triple` meets its contract: every call of `triple` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem triple₂₈_correct : triple₂₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [triple₂₈_fn, double₁₃_fn]) (.cons (.cons .nil double₁₃_body) triple₂₈_body) (by simp)

/-- `let pick b = ...`, with its contract. -/
def pick₃₃_fn : RecFun where
  name := ⟨33, "pick"⟩
  recursive := false
  x := ⟨30, "b"⟩
  body := (.letin ⟨31, "r"⟩ (.int 0) (.letin ⟨32, "r"⟩ (.int 1) (.ite (.var ⟨30, "b"⟩) (.int 2) (.var ⟨32, "r"⟩))))
  ρ := [(⟨28, "triple"⟩, triple₂₈_fn.clos), (⟨13, "double"⟩, double₁₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (b₃₀ : Bool), arg0 = .bool b₃₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (b₃₀ : Bool) («%result₃₄» : Int), arg0 = .bool b₃₀ ∧ res = .int «%result₃₄» ∧ (isSInt32 «%result₃₄») ∧ ((«%result₃₄» = 1) ∨ («%result₃₄» = 2))
      | _, _, _, _ => False }

/-- The proof obligation of `pick`. If the proof fails, write one by hand. -/
theorem pick₃₃_body : pick₃₃_fn.BodyOk loopContracts [pick₃₃_fn, triple₂₈_fn, double₁₃_fn] := by
  intro va μ ⟨b₃₀, hva, hpre⟩
  subst hva
  cases b₃₀
  all_goals simp [pick₃₃_fn, triple₂₈_fn, double₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at *
  all_goals split_omega

/-- `pick` meets its contract: every call of `pick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pick₃₃_correct : pick₃₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [pick₃₃_fn, triple₂₈_fn, double₁₃_fn]) (.cons (.cons (.cons .nil double₁₃_body) triple₂₈_body) pick₃₃_body) (by simp)

/-- `let never _ = ...`, with its contract. -/
def never₃₇_fn : RecFun where
  name := ⟨37, "never"⟩
  recursive := false
  x := ⟨35, "_"⟩
  body := (.letin ⟨36, "ok"⟩ (.bool false) (.var ⟨36, "ok"⟩))
  ρ := [(⟨33, "pick"⟩, pick₃₃_fn.clos), (⟨28, "triple"⟩, triple₂₈_fn.clos), (⟨13, "double"⟩, double₁₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => arg0 = .unit ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ («%result₃₈» : Bool), arg0 = .unit ∧ res = .bool «%result₃₈» ∧ (¬ («%result₃₈» = true))
      | _, _, _, _ => False }

/-- The proof obligation of `never`. If the proof fails, write one by hand. -/
theorem never₃₇_body : never₃₇_fn.BodyOk loopContracts [never₃₇_fn, pick₃₃_fn, triple₂₈_fn, double₁₃_fn] := by
  intro va μ ⟨hva, hpre⟩
  subst hva
  simp [never₃₇_fn, pick₃₃_fn, triple₂₈_fn, double₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_omega

/-- `never` meets its contract: every call of `never` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem never₃₇_correct : never₃₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [never₃₇_fn, pick₃₃_fn, triple₂₈_fn, double₁₃_fn]) (.cons (.cons (.cons (.cons .nil double₁₃_body) triple₂₈_body) pick₃₃_body) never₃₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let s = (let %r = ((let %r = ((let %r = ((double 3) + (triple 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick true)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick false)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (if (never ()) then (let s = 0 in (let %call = () in (let s = s in s))) else (let %call = () in (let s = s in s))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [never₃₇_fn, pick₃₃_fn, triple₂₈_fn, double₁₃_fn] (.letin ⟨42, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨13, "double"⟩) (.int 3)) (.app (.var ⟨28, "triple"⟩) (.int 4))) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨33, "pick"⟩) (.bool true))) (.letin ⟨40, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨33, "pick"⟩) (.bool false))) (.letin ⟨41, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.ite (.app (.var ⟨37, "never"⟩) .unit) (.letin ⟨45, "s"⟩ (.int 0) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨43, "s"⟩ (.var ⟨45, "s"⟩) (.var ⟨43, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨43, "s"⟩ (.var ⟨42, "s"⟩) (.var ⟨43, "s"⟩))))) (fun _ _ => True) [(⟨37, "never"⟩, never₃₇_fn.clos), (⟨33, "pick"⟩, pick₃₃_fn.clos), (⟨28, "triple"⟩, triple₂₈_fn.clos), (⟨13, "double"⟩, double₁₃_fn.clos)] μ := by
  simp [never₃₇_fn, pick₃₃_fn, triple₂₈_fn, double₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let s = (let %r = ((let %r = ((let %r = ((double 3) + (triple 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick true)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick false)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (if (never ()) then (let s = 0 in (let %call = () in (let s = s in s))) else (let %call = () in (let s = s in s))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨42, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨13, "double"⟩) (.int 3)) (.app (.var ⟨28, "triple"⟩) (.int 4))) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨33, "pick"⟩) (.bool true))) (.letin ⟨40, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨33, "pick"⟩) (.bool false))) (.letin ⟨41, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.ite (.app (.var ⟨37, "never"⟩) .unit) (.letin ⟨45, "s"⟩ (.int 0) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨43, "s"⟩ (.var ⟨45, "s"⟩) (.var ⟨43, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨43, "s"⟩ (.var ⟨42, "s"⟩) (.var ⟨43, "s"⟩))))) (fun _ _ => True) [(⟨37, "never"⟩, never₃₇_fn.clos), (⟨33, "pick"⟩, pick₃₃_fn.clos), (⟨28, "triple"⟩, triple₂₈_fn.clos), (⟨13, "double"⟩, double₁₃_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [never₃₇_fn, pick₃₃_fn, triple₂₈_fn, double₁₃_fn]) (.cons (.cons (.cons (.cons .nil double₁₃_body) triple₂₈_body) pick₃₃_body) never₃₇_body) (top1_wp μ)
