import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 11 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (c₁₂_0 : Int) (c₁₂_1 : Int) (n₇ : Int), arg0 = .record [.int c₁₂_0, .int c₁₂_1] ∧ ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ isSInt32 c₁₂_0 ∧ isSInt32 c₁₂_1 ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000)) ∧ (((0 ≤ c₁₂_0) ∧ (c₁₂_0 ≤ n₇)) ∧ (c₁₂_1 = (2 * c₁₂_0)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₇ : Int) («%result₁₈» : Int), ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ res = .int «%result₁₈» ∧ (isSInt32 «%result₁₈») ∧ («%result₁₈» = (2 * n₇)) }
  | _ => none

/-- `let swap p = ...`, with its contract. -/
def swap₁_fn : RecFun where
  name := ⟨1, "swap"⟩
  recursive := false
  x := ⟨0, "p"⟩
  body := (.record [(.field (.var ⟨0, "p"⟩) 1), (.field (.var ⟨0, "p"⟩) 0)])
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₀_0 : Int) (p₀_1 : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ ((((0 ≤ p₀_0) ∧ (p₀_0 ≤ 100)) ∧ (0 ≤ p₀_1)) ∧ (p₀_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₀_0 : Int) (p₀_1 : Int) («%result₂_0» : Int) («%result₂_1» : Int), arg0 = .record [.int p₀_0, .int p₀_1] ∧ res = .record [.int «%result₂_0», .int «%result₂_1»] ∧ isSInt32 p₀_0 ∧ isSInt32 p₀_1 ∧ isSInt32 «%result₂_0» ∧ isSInt32 «%result₂_1» ∧ ((«%result₂_0» = p₀_1) ∧ («%result₂_1» = p₀_0))
      | _, _, _, _ => False }

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₁_body : swap₁_fn.BodyOk loopContracts [swap₁_fn] := by
  intro va μ ⟨p₀_0, p₀_1, hva, hpre⟩
  subst hva
  simp [swap₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₁_correct : swap₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [swap₁_fn]) (.cons .nil swap₁_body) (by simp)

/-- `let height s = ...`, with its contract. -/
def height₅_fn : RecFun where
  name := ⟨5, "height"⟩
  recursive := false
  x := ⟨3, "s"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .sub (.field (.field (.var ⟨3, "s"⟩) 1) 1) (.field (.field (.var ⟨3, "s"⟩) 0) 1)) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨1, "swap"⟩, swap₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (s₃_0_0 : Int) (s₃_0_1 : Int) (s₃_1_0 : Int) (s₃_1_1 : Int), arg0 = .record [.record [.int s₃_0_0, .int s₃_0_1], .record [.int s₃_1_0, .int s₃_1_1]] ∧ isSInt32 s₃_0_0 ∧ isSInt32 s₃_0_1 ∧ isSInt32 s₃_1_0 ∧ isSInt32 s₃_1_1 ∧ (((0 ≤ s₃_0_1) ∧ (s₃_0_1 ≤ s₃_1_1)) ∧ (s₃_1_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₃_0_0 : Int) (s₃_0_1 : Int) (s₃_1_0 : Int) (s₃_1_1 : Int) («%result₆» : Int), arg0 = .record [.record [.int s₃_0_0, .int s₃_0_1], .record [.int s₃_1_0, .int s₃_1_1]] ∧ res = .int «%result₆» ∧ isSInt32 s₃_0_0 ∧ isSInt32 s₃_0_1 ∧ isSInt32 s₃_1_0 ∧ isSInt32 s₃_1_1 ∧ (isSInt32 «%result₆») ∧ («%result₆» = (s₃_1_1 - s₃_0_1))
      | _, _, _, _ => False }

/-- The proof obligation of `height`. If the proof fails, write one by hand. -/
theorem height₅_body : height₅_fn.BodyOk loopContracts [height₅_fn, swap₁_fn] := by
  intro va μ ⟨s₃_0_0, s₃_0_1, s₃_1_0, s₃_1_1, hva, hpre⟩
  subst hva
  simp [height₅_fn, swap₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_omega

/-- `height` meets its contract: every call of `height` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem height₅_correct : height₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [height₅_fn, swap₁_fn]) (.cons (.cons .nil swap₁_body) height₅_body) (by simp)

/-- `let twice n = ...`, with its contract. -/
def twice₁₇_fn : RecFun where
  name := ⟨17, "twice"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨8, "c"⟩ (.record [(.int 0), (.int 0)]) (.letrec ⟨11, "%loop"⟩ ⟨12, "c"⟩ (.ite (.binop .lt (.field (.var ⟨12, "c"⟩) 0) (.var ⟨7, "n"⟩)) (.letin ⟨14, "c"⟩ (.setField (.var ⟨12, "c"⟩) 1 (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨12, "c"⟩) 1) (.int 2)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨16, "c"⟩ (.setField (.var ⟨14, "c"⟩) 0 (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨14, "c"⟩) 0) (.int 1)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨16, "c"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨9, "c"⟩ (.var ⟨12, "c"⟩) (.field (.var ⟨9, "c"⟩) 1)))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨8, "c"⟩))))
  ρ := [(⟨5, "height"⟩, height₅_fn.clos), (⟨1, "swap"⟩, swap₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) («%result₁₈» : Int), arg0 = .int n₇ ∧ res = .int «%result₁₈» ∧ (isSInt32 «%result₁₈») ∧ («%result₁₈» = (2 * n₇))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₇_body : twice₁₇_fn.BodyOk loopContracts [twice₁₇_fn, height₅_fn, swap₁_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  simp [twice₁₇_fn, height₅_fn, swap₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₇_correct : twice₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₇_fn, height₅_fn, swap₁_fn]) (.cons (.cons (.cons .nil swap₁_body) height₅_body) twice₁₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let q = (swap {1; 2}) in (let s = {{0; 1}; {0; 4}} in (let %r = ((let %r = ((let %r = (q.0 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (height s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₇_fn, height₅_fn, swap₁_fn] (.letin ⟨19, "q"⟩ (.app (.var ⟨1, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨20, "s"⟩ (.record [(.record [(.int 0), (.int 1)]), (.record [(.int 0), (.int 4)])]) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨19, "q"⟩) 0) (.int 10)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨19, "q"⟩) 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨5, "height"⟩) (.var ⟨20, "s"⟩))) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨17, "twice"⟩, twice₁₇_fn.clos), (⟨5, "height"⟩, height₅_fn.clos), (⟨1, "swap"⟩, swap₁_fn.clos)] μ := by
  simp [twice₁₇_fn, height₅_fn, swap₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let q = (swap {1; 2}) in (let s = {{0; 1}; {0; 4}} in (let %r = ((let %r = ((let %r = (q.0 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (height s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨19, "q"⟩ (.app (.var ⟨1, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨20, "s"⟩ (.record [(.record [(.int 0), (.int 1)]), (.record [(.int 0), (.int 4)])]) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .mul (.field (.var ⟨19, "q"⟩) 0) (.int 10)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨19, "q"⟩) 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨5, "height"⟩) (.var ⟨20, "s"⟩))) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (fun _ _ => True) [(⟨17, "twice"⟩, twice₁₇_fn.clos), (⟨5, "height"⟩, height₅_fn.clos), (⟨1, "swap"⟩, swap₁_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₇_fn, height₅_fn, swap₁_fn]) (.cons (.cons (.cons .nil swap₁_body) height₅_body) twice₁₇_body) (top1_wp μ)
