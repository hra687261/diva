import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 17 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (c₁₈_0 : Int) (c₁₈_1 : Int) (n₁₃ : Int), arg0 = .record [.int c₁₈_0, .int c₁₈_1] ∧ ρ.lookup ⟨13, "n"⟩ = some (.int n₁₃) ∧ isSInt32 c₁₈_0 ∧ isSInt32 c₁₈_1 ∧ (isSInt32 n₁₃) ∧ ((0 ≤ n₁₃) ∧ (n₁₃ ≤ 1000)) ∧ (((0 ≤ c₁₈_0) ∧ (c₁₈_0 ≤ n₁₃)) ∧ (c₁₈_1 = (2 * c₁₈_0)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₃ : Int) («%result₂₄» : Int), ρ.lookup ⟨13, "n"⟩ = some (.int n₁₃) ∧ res = .int «%result₂₄» ∧ (isSInt32 «%result₂₄») ∧ («%result₂₄» = (2 * n₁₃)) }
  | _ => none

/-- `let swap p = ...`, with its contract. -/
def swap₇_fn : RecFun where
  name := ⟨7, "swap"⟩
  recursive := false
  x := ⟨6, "p"⟩
  body := (.record (.cons (.field (.var ⟨6, "p"⟩) 1) (.cons (.field (.var ⟨6, "p"⟩) 0) .nil)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₆_0 : Int) (p₆_1 : Int), arg0 = .record [.int p₆_0, .int p₆_1] ∧ isSInt32 p₆_0 ∧ isSInt32 p₆_1 ∧ ((((0 ≤ p₆_0) ∧ (p₆_0 ≤ 100)) ∧ (0 ≤ p₆_1)) ∧ (p₆_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₆_0 : Int) (p₆_1 : Int) («%result₈_0» : Int) («%result₈_1» : Int), arg0 = .record [.int p₆_0, .int p₆_1] ∧ res = .record [.int «%result₈_0», .int «%result₈_1»] ∧ isSInt32 p₆_0 ∧ isSInt32 p₆_1 ∧ isSInt32 «%result₈_0» ∧ isSInt32 «%result₈_1» ∧ ((«%result₈_0» = p₆_1) ∧ («%result₈_1» = p₆_0))
      | _, _, _, _ => False }

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₇_body : swap₇_fn.BodyOk loopContracts [swap₇_fn] := by
  intro va μ ⟨p₆_0, p₆_1, hva, hpre⟩
  subst hva
  simp [swap₇_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₇_correct : swap₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [swap₇_fn]) (.cons .nil swap₇_body) (by simp)

/-- `let height s = ...`, with its contract. -/
def height₁₁_fn : RecFun where
  name := ⟨11, "height"⟩
  recursive := false
  x := ⟨9, "s"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .sub (.field (.field (.var ⟨9, "s"⟩) 1) 1) (.field (.field (.var ⟨9, "s"⟩) 0) 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨7, "swap"⟩, swap₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (s₉_0_0 : Int) (s₉_0_1 : Int) (s₉_1_0 : Int) (s₉_1_1 : Int), arg0 = .record [.record [.int s₉_0_0, .int s₉_0_1], .record [.int s₉_1_0, .int s₉_1_1]] ∧ isSInt32 s₉_0_0 ∧ isSInt32 s₉_0_1 ∧ isSInt32 s₉_1_0 ∧ isSInt32 s₉_1_1 ∧ (((0 ≤ s₉_0_1) ∧ (s₉_0_1 ≤ s₉_1_1)) ∧ (s₉_1_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₉_0_0 : Int) (s₉_0_1 : Int) (s₉_1_0 : Int) (s₉_1_1 : Int) («%result₁₂» : Int), arg0 = .record [.record [.int s₉_0_0, .int s₉_0_1], .record [.int s₉_1_0, .int s₉_1_1]] ∧ res = .int «%result₁₂» ∧ isSInt32 s₉_0_0 ∧ isSInt32 s₉_0_1 ∧ isSInt32 s₉_1_0 ∧ isSInt32 s₉_1_1 ∧ (isSInt32 «%result₁₂») ∧ («%result₁₂» = (s₉_1_1 - s₉_0_1))
      | _, _, _, _ => False }

/-- The proof obligation of `height`. If the proof fails, write one by hand. -/
theorem height₁₁_body : height₁₁_fn.BodyOk loopContracts [height₁₁_fn, swap₇_fn] := by
  intro va μ ⟨s₉_0_0, s₉_0_1, s₉_1_0, s₉_1_1, hva, hpre⟩
  subst hva
  simp [height₁₁_fn, swap₇_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_omega

/-- `height` meets its contract: every call of `height` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem height₁₁_correct : height₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [height₁₁_fn, swap₇_fn]) (.cons (.cons .nil swap₇_body) height₁₁_body) (by simp)

/-- `let twice n = ...`, with its contract. -/
def twice₂₃_fn : RecFun where
  name := ⟨23, "twice"⟩
  recursive := false
  x := ⟨13, "n"⟩
  body := (.letin ⟨14, "c"⟩ (.record (.cons (.int 0) (.cons (.int 0) .nil))) (.letrec ⟨17, "%loop"⟩ ⟨18, "c"⟩ (.ite (.binop .lt (.field (.var ⟨18, "c"⟩) 0) (.var ⟨13, "n"⟩)) (.letin ⟨20, "c"⟩ (.setField (.var ⟨18, "c"⟩) 1 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨18, "c"⟩) 1) (.int 2)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨22, "c"⟩ (.setField (.var ⟨20, "c"⟩) 0 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨20, "c"⟩) 0) (.int 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.app (.var ⟨17, "%loop"⟩) (.var ⟨22, "c"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨15, "c"⟩ (.var ⟨18, "c"⟩) (.field (.var ⟨15, "c"⟩) 1)))) (.app (.var ⟨17, "%loop"⟩) (.var ⟨14, "c"⟩))))
  ρ := [(⟨11, "height"⟩, height₁₁_fn.clos), (⟨7, "swap"⟩, swap₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₃ : Int), arg0 = .int n₁₃ ∧ (isSInt32 n₁₃) ∧ ((0 ≤ n₁₃) ∧ (n₁₃ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₃ : Int) («%result₂₄» : Int), arg0 = .int n₁₃ ∧ res = .int «%result₂₄» ∧ (isSInt32 «%result₂₄») ∧ («%result₂₄» = (2 * n₁₃))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₃_body : twice₂₃_fn.BodyOk loopContracts [twice₂₃_fn, height₁₁_fn, swap₇_fn] := by
  intro va μ ⟨n₁₃, hva, hpre⟩
  subst hva
  simp [twice₂₃_fn, height₁₁_fn, swap₇_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₃_correct : twice₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₃_fn, height₁₁_fn, swap₇_fn]) (.cons (.cons (.cons .nil swap₇_body) height₁₁_body) twice₂₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let q = (swap {1; 2}) in (let s = {{0; 1}; {0; 4}} in (let %r = ((let %r = ((let %r = (q.0 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (height s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₂₃_fn, height₁₁_fn, swap₇_fn] (.letin ⟨25, "q"⟩ (.app (.var ⟨7, "swap"⟩) (.record (.cons (.int 1) (.cons (.int 2) .nil)))) (.letin ⟨26, "s"⟩ (.record (.cons (.record (.cons (.int 0) (.cons (.int 1) .nil))) (.cons (.record (.cons (.int 0) (.cons (.int 4) .nil))) .nil))) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨25, "q"⟩) 0) (.int 10)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨25, "q"⟩) 1)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨11, "height"⟩) (.var ⟨26, "s"⟩))) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨11, "height"⟩, height₁₁_fn.clos), (⟨7, "swap"⟩, swap₇_fn.clos)] μ := by
  simp [twice₂₃_fn, height₁₁_fn, swap₇_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let q = (swap {1; 2}) in (let s = {{0; 1}; {0; 4}} in (let %r = ((let %r = ((let %r = (q.0 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (height s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨25, "q"⟩ (.app (.var ⟨7, "swap"⟩) (.record (.cons (.int 1) (.cons (.int 2) .nil)))) (.letin ⟨26, "s"⟩ (.record (.cons (.record (.cons (.int 0) (.cons (.int 1) .nil))) (.cons (.record (.cons (.int 0) (.cons (.int 4) .nil))) .nil))) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨25, "q"⟩) 0) (.int 10)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨25, "q"⟩) 1)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨11, "height"⟩) (.var ⟨26, "s"⟩))) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨11, "height"⟩, height₁₁_fn.clos), (⟨7, "swap"⟩, swap₇_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₂₃_fn, height₁₁_fn, swap₇_fn]) (.cons (.cons (.cons .nil swap₇_body) height₁₁_body) twice₂₃_body) (top1_wp μ)
