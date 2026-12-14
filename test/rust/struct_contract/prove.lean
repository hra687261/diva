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
        | [arg0], _ => ∃ (c₂₀_0 : Int) (c₂₀_1 : Int) (n₁₅ : Int), arg0 = .record [.int c₂₀_0, .int c₂₀_1] ∧ ρ.lookup ⟨15, "n"⟩ = some (.int n₁₅) ∧ isSInt32 c₂₀_0 ∧ isSInt32 c₂₀_1 ∧ (isSInt32 n₁₅) ∧ ((0 ≤ n₁₅) ∧ (n₁₅ ≤ 1000)) ∧ (((0 ≤ c₂₀_0) ∧ (c₂₀_0 ≤ n₁₅)) ∧ (c₂₀_1 = (2 * c₂₀_0)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₅ : Int) («%result₂₆» : Int), ρ.lookup ⟨15, "n"⟩ = some (.int n₁₅) ∧ res = .int «%result₂₆» ∧ (isSInt32 «%result₂₆») ∧ («%result₂₆» = (2 * n₁₅)) }
  | _ => none

/-- `let swap p = ...`, with its contract. -/
def swap₉_fn : RecFun where
  name := ⟨9, "swap"⟩
  recursive := false
  x := ⟨8, "p"⟩
  body := (.record [(.field (.var ⟨8, "p"⟩) 1), (.field (.var ⟨8, "p"⟩) 0)])
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₈_0 : Int) (p₈_1 : Int), arg0 = .record [.int p₈_0, .int p₈_1] ∧ isSInt32 p₈_0 ∧ isSInt32 p₈_1 ∧ ((((0 ≤ p₈_0) ∧ (p₈_0 ≤ 100)) ∧ (0 ≤ p₈_1)) ∧ (p₈_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₈_0 : Int) (p₈_1 : Int) («%result₁₀_0» : Int) («%result₁₀_1» : Int), arg0 = .record [.int p₈_0, .int p₈_1] ∧ res = .record [.int «%result₁₀_0», .int «%result₁₀_1»] ∧ isSInt32 p₈_0 ∧ isSInt32 p₈_1 ∧ isSInt32 «%result₁₀_0» ∧ isSInt32 «%result₁₀_1» ∧ ((«%result₁₀_0» = p₈_1) ∧ («%result₁₀_1» = p₈_0))
      | _, _, _, _ => False }

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₉_body : swap₉_fn.BodyOk loopContracts [swap₉_fn] := by
  intro va μ ⟨p₈_0, p₈_1, hva, hpre⟩
  subst hva
  simp [swap₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₉_correct : swap₉_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [swap₉_fn]) (.cons .nil swap₉_body) (by simp)

/-- `let height s = ...`, with its contract. -/
def height₁₃_fn : RecFun where
  name := ⟨13, "height"⟩
  recursive := false
  x := ⟨11, "s"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .sub (.field (.field (.var ⟨11, "s"⟩) 1) 1) (.field (.field (.var ⟨11, "s"⟩) 0) 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨9, "swap"⟩, swap₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (s₁₁_0_0 : Int) (s₁₁_0_1 : Int) (s₁₁_1_0 : Int) (s₁₁_1_1 : Int), arg0 = .record [.record [.int s₁₁_0_0, .int s₁₁_0_1], .record [.int s₁₁_1_0, .int s₁₁_1_1]] ∧ isSInt32 s₁₁_0_0 ∧ isSInt32 s₁₁_0_1 ∧ isSInt32 s₁₁_1_0 ∧ isSInt32 s₁₁_1_1 ∧ (((0 ≤ s₁₁_0_1) ∧ (s₁₁_0_1 ≤ s₁₁_1_1)) ∧ (s₁₁_1_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₁₁_0_0 : Int) (s₁₁_0_1 : Int) (s₁₁_1_0 : Int) (s₁₁_1_1 : Int) («%result₁₄» : Int), arg0 = .record [.record [.int s₁₁_0_0, .int s₁₁_0_1], .record [.int s₁₁_1_0, .int s₁₁_1_1]] ∧ res = .int «%result₁₄» ∧ isSInt32 s₁₁_0_0 ∧ isSInt32 s₁₁_0_1 ∧ isSInt32 s₁₁_1_0 ∧ isSInt32 s₁₁_1_1 ∧ (isSInt32 «%result₁₄») ∧ («%result₁₄» = (s₁₁_1_1 - s₁₁_0_1))
      | _, _, _, _ => False }

/-- The proof obligation of `height`. If the proof fails, write one by hand. -/
theorem height₁₃_body : height₁₃_fn.BodyOk loopContracts [height₁₃_fn, swap₉_fn] := by
  intro va μ ⟨s₁₁_0_0, s₁₁_0_1, s₁₁_1_0, s₁₁_1_1, hva, hpre⟩
  subst hva
  simp [height₁₃_fn, swap₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_omega

/-- `height` meets its contract: every call of `height` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem height₁₃_correct : height₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [height₁₃_fn, swap₉_fn]) (.cons (.cons .nil swap₉_body) height₁₃_body) (by simp)

/-- `let twice n = ...`, with its contract. -/
def twice₂₅_fn : RecFun where
  name := ⟨25, "twice"⟩
  recursive := false
  x := ⟨15, "n"⟩
  body := (.letin ⟨16, "c"⟩ (.record [(.int 0), (.int 0)]) (.letrec ⟨19, "%loop"⟩ ⟨20, "c"⟩ (.ite (.binop .lt (.field (.var ⟨20, "c"⟩) 0) (.var ⟨15, "n"⟩)) (.letin ⟨22, "c"⟩ (.setField (.var ⟨20, "c"⟩) 1 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨20, "c"⟩) 1) (.int 2)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨24, "c"⟩ (.setField (.var ⟨22, "c"⟩) 0 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨22, "c"⟩) 0) (.int 1)) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.app (.var ⟨19, "%loop"⟩) (.var ⟨24, "c"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨17, "c"⟩ (.var ⟨20, "c"⟩) (.field (.var ⟨17, "c"⟩) 1)))) (.app (.var ⟨19, "%loop"⟩) (.var ⟨16, "c"⟩))))
  ρ := [(⟨13, "height"⟩, height₁₃_fn.clos), (⟨9, "swap"⟩, swap₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₅ : Int), arg0 = .int n₁₅ ∧ (isSInt32 n₁₅) ∧ ((0 ≤ n₁₅) ∧ (n₁₅ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₅ : Int) («%result₂₆» : Int), arg0 = .int n₁₅ ∧ res = .int «%result₂₆» ∧ (isSInt32 «%result₂₆») ∧ («%result₂₆» = (2 * n₁₅))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₅_body : twice₂₅_fn.BodyOk loopContracts [twice₂₅_fn, height₁₃_fn, swap₉_fn] := by
  intro va μ ⟨n₁₅, hva, hpre⟩
  subst hva
  simp [twice₂₅_fn, height₁₃_fn, swap₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₅_correct : twice₂₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₅_fn, height₁₃_fn, swap₉_fn]) (.cons (.cons (.cons .nil swap₉_body) height₁₃_body) twice₂₅_body) (by simp)

/-- The proof obligation of the top-level expression `(let q = (swap {1; 2}) in (let s = {{0; 1}; {0; 4}} in (let %r = ((let %r = ((let %r = (q.0 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (height s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₂₅_fn, height₁₃_fn, swap₉_fn] (.letin ⟨27, "q"⟩ (.app (.var ⟨9, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨28, "s"⟩ (.record [(.record [(.int 0), (.int 1)]), (.record [(.int 0), (.int 4)])]) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨27, "q"⟩) 0) (.int 10)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨27, "q"⟩) 1)) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨13, "height"⟩) (.var ⟨28, "s"⟩))) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨25, "twice"⟩, twice₂₅_fn.clos), (⟨13, "height"⟩, height₁₃_fn.clos), (⟨9, "swap"⟩, swap₉_fn.clos)] μ := by
  simp [twice₂₅_fn, height₁₃_fn, swap₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let q = (swap {1; 2}) in (let s = {{0; 1}; {0; 4}} in (let %r = ((let %r = ((let %r = (q.0 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (height s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨27, "q"⟩ (.app (.var ⟨9, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨28, "s"⟩ (.record [(.record [(.int 0), (.int 1)]), (.record [(.int 0), (.int 4)])]) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨27, "q"⟩) 0) (.int 10)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨27, "q"⟩) 1)) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨13, "height"⟩) (.var ⟨28, "s"⟩))) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨25, "twice"⟩, twice₂₅_fn.clos), (⟨13, "height"⟩, height₁₃_fn.clos), (⟨9, "swap"⟩, swap₉_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₂₅_fn, height₁₃_fn, swap₉_fn]) (.cons (.cons (.cons .nil swap₉_body) height₁₃_body) twice₂₅_body) (top1_wp μ)
