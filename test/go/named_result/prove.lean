import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 19 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (r₂₀ : Int) (i₂₁ : Int) (n₁₃ : Int), arg0 = .int r₂₀ ∧ arg1 = .int i₂₁ ∧ ρ.lookup ⟨13, "n"⟩ = some (.int n₁₃) ∧ (isSInt32 n₁₃) ∧ ((0 ≤ n₁₃) ∧ (n₁₃ ≤ 100)) ∧ (isSInt32 r₂₀) ∧ (isSInt32 i₂₁) ∧ (((0 ≤ i₂₁) ∧ (i₂₁ ≤ n₁₃)) ∧ (r₂₀ = (3 * i₂₁)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₃ : Int) («%result₂₇» : Int), ρ.lookup ⟨13, "n"⟩ = some (.int n₁₃) ∧ res = .int «%result₂₇» ∧ (isSInt32 «%result₂₇») ∧ («%result₂₇» = (3 * n₁₃)) }
  | _ => none

/-- `let double n = ...`, with its contract. -/
def double₁₁_fn : RecFun where
  name := ⟨11, "double"⟩
  recursive := false
  x := ⟨6, "n"⟩
  body := (.letin ⟨7, "r"⟩ (.int 0) (.letin ⟨8, "r"⟩ (.var ⟨6, "n"⟩) (.letin ⟨10, "r"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨8, "r"⟩) (.var ⟨6, "n"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨10, "r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₆ : Int), arg0 = .int n₆ ∧ (isSInt32 n₆) ∧ ((0 ≤ n₆) ∧ (n₆ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₆ : Int) («%result₁₂» : Int), arg0 = .int n₆ ∧ res = .int «%result₁₂» ∧ (isSInt32 «%result₁₂») ∧ («%result₁₂» = (2 * n₆))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₁₁_body : double₁₁_fn.BodyOk loopContracts [double₁₁_fn] := by
  intro va μ ⟨n₆, hva, hpre⟩
  subst hva
  simp [double₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₁₁_correct : double₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [double₁₁_fn]) (.cons .nil double₁₁_body) (by simp)

/-- `let triple n = ...`, with its contract. -/
def triple₂₆_fn : RecFun where
  name := ⟨26, "triple"⟩
  recursive := false
  x := ⟨13, "n"⟩
  body := (.letin ⟨14, "r"⟩ (.int 0) (.letin ⟨15, "i"⟩ (.int 0) (.letrec ⟨19, "%loop"⟩ ⟨20, "r"⟩ (.lam ⟨21, "i"⟩ (.ite (.binop .lt (.var ⟨21, "i"⟩) (.var ⟨13, "n"⟩)) (.letin ⟨23, "r"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨20, "r"⟩) (.int 3)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨25, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨21, "i"⟩) (.int 1)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨19, "%loop"⟩) (.var ⟨23, "r"⟩)) (.var ⟨25, "i"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨16, "r"⟩ (.var ⟨20, "r"⟩) (.letin ⟨17, "i"⟩ (.var ⟨21, "i"⟩) (.var ⟨16, "r"⟩)))))) (.app (.app (.var ⟨19, "%loop"⟩) (.var ⟨14, "r"⟩)) (.var ⟨15, "i"⟩)))))
  ρ := [(⟨11, "double"⟩, double₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₃ : Int), arg0 = .int n₁₃ ∧ (isSInt32 n₁₃) ∧ ((0 ≤ n₁₃) ∧ (n₁₃ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₃ : Int) («%result₂₇» : Int), arg0 = .int n₁₃ ∧ res = .int «%result₂₇» ∧ (isSInt32 «%result₂₇») ∧ («%result₂₇» = (3 * n₁₃))
      | _, _, _, _ => False }

/-- The proof obligation of `triple`. If the proof fails, write one by hand. -/
theorem triple₂₆_body : triple₂₆_fn.BodyOk loopContracts [triple₂₆_fn, double₁₁_fn] := by
  intro va μ ⟨n₁₃, hva, hpre⟩
  subst hva
  simp [triple₂₆_fn, double₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `triple` meets its contract: every call of `triple` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem triple₂₆_correct : triple₂₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [triple₂₆_fn, double₁₁_fn]) (.cons (.cons .nil double₁₁_body) triple₂₆_body) (by simp)

/-- `let pick b = ...`, with its contract. -/
def pick₃₁_fn : RecFun where
  name := ⟨31, "pick"⟩
  recursive := false
  x := ⟨28, "b"⟩
  body := (.letin ⟨29, "r"⟩ (.int 0) (.letin ⟨30, "r"⟩ (.int 1) (.ite (.var ⟨28, "b"⟩) (.int 2) (.var ⟨30, "r"⟩))))
  ρ := [(⟨26, "triple"⟩, triple₂₆_fn.clos), (⟨11, "double"⟩, double₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (b₂₈ : Bool), arg0 = .bool b₂₈ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (b₂₈ : Bool) («%result₃₂» : Int), arg0 = .bool b₂₈ ∧ res = .int «%result₃₂» ∧ (isSInt32 «%result₃₂») ∧ ((«%result₃₂» = 1) ∨ («%result₃₂» = 2))
      | _, _, _, _ => False }

/-- The proof obligation of `pick`. If the proof fails, write one by hand. -/
theorem pick₃₁_body : pick₃₁_fn.BodyOk loopContracts [pick₃₁_fn, triple₂₆_fn, double₁₁_fn] := by
  intro va μ ⟨b₂₈, hva, hpre⟩
  subst hva
  cases b₂₈
  all_goals simp [pick₃₁_fn, triple₂₆_fn, double₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at *
  all_goals split_omega

/-- `pick` meets its contract: every call of `pick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pick₃₁_correct : pick₃₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [pick₃₁_fn, triple₂₆_fn, double₁₁_fn]) (.cons (.cons (.cons .nil double₁₁_body) triple₂₆_body) pick₃₁_body) (by simp)

/-- `let never _ = ...`, with its contract. -/
def never₃₅_fn : RecFun where
  name := ⟨35, "never"⟩
  recursive := false
  x := ⟨33, "_"⟩
  body := (.letin ⟨34, "ok"⟩ (.bool false) (.var ⟨34, "ok"⟩))
  ρ := [(⟨31, "pick"⟩, pick₃₁_fn.clos), (⟨26, "triple"⟩, triple₂₆_fn.clos), (⟨11, "double"⟩, double₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => arg0 = .unit ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ («%result₃₆» : Bool), arg0 = .unit ∧ res = .bool «%result₃₆» ∧ (¬ («%result₃₆» = true))
      | _, _, _, _ => False }

/-- The proof obligation of `never`. If the proof fails, write one by hand. -/
theorem never₃₅_body : never₃₅_fn.BodyOk loopContracts [never₃₅_fn, pick₃₁_fn, triple₂₆_fn, double₁₁_fn] := by
  intro va μ ⟨hva, hpre⟩
  subst hva
  simp [never₃₅_fn, pick₃₁_fn, triple₂₆_fn, double₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_omega

/-- `never` meets its contract: every call of `never` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem never₃₅_correct : never₃₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [never₃₅_fn, pick₃₁_fn, triple₂₆_fn, double₁₁_fn]) (.cons (.cons (.cons (.cons .nil double₁₁_body) triple₂₆_body) pick₃₁_body) never₃₅_body) (by simp)

/-- The proof obligation of the top-level expression `(let s = (let %r = ((let %r = ((let %r = ((double 3) + (triple 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick true)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick false)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (if (never ()) then (let s = 0 in (let %call = () in (let s = s in s))) else (let %call = () in (let s = s in s))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [never₃₅_fn, pick₃₁_fn, triple₂₆_fn, double₁₁_fn] (.letin ⟨40, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨11, "double"⟩) (.int 3)) (.app (.var ⟨26, "triple"⟩) (.int 4))) (.letin ⟨37, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨31, "pick"⟩) (.bool true))) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨31, "pick"⟩) (.bool false))) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.ite (.app (.var ⟨35, "never"⟩) .unit) (.letin ⟨43, "s"⟩ (.int 0) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨41, "s"⟩ (.var ⟨43, "s"⟩) (.var ⟨41, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨41, "s"⟩ (.var ⟨40, "s"⟩) (.var ⟨41, "s"⟩))))) (fun _ _ => True) [(⟨35, "never"⟩, never₃₅_fn.clos), (⟨31, "pick"⟩, pick₃₁_fn.clos), (⟨26, "triple"⟩, triple₂₆_fn.clos), (⟨11, "double"⟩, double₁₁_fn.clos)] μ := by
  simp [never₃₅_fn, pick₃₁_fn, triple₂₆_fn, double₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let s = (let %r = ((let %r = ((let %r = ((double 3) + (triple 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick true)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick false)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (if (never ()) then (let s = 0 in (let %call = () in (let s = s in s))) else (let %call = () in (let s = s in s))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨40, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨11, "double"⟩) (.int 3)) (.app (.var ⟨26, "triple"⟩) (.int 4))) (.letin ⟨37, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨31, "pick"⟩) (.bool true))) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨31, "pick"⟩) (.bool false))) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.ite (.app (.var ⟨35, "never"⟩) .unit) (.letin ⟨43, "s"⟩ (.int 0) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨41, "s"⟩ (.var ⟨43, "s"⟩) (.var ⟨41, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨41, "s"⟩ (.var ⟨40, "s"⟩) (.var ⟨41, "s"⟩))))) (fun _ _ => True) [(⟨35, "never"⟩, never₃₅_fn.clos), (⟨31, "pick"⟩, pick₃₁_fn.clos), (⟨26, "triple"⟩, triple₂₆_fn.clos), (⟨11, "double"⟩, double₁₁_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [never₃₅_fn, pick₃₁_fn, triple₂₆_fn, double₁₁_fn]) (.cons (.cons (.cons (.cons .nil double₁₁_body) triple₂₆_body) pick₃₁_body) never₃₅_body) (top1_wp μ)
