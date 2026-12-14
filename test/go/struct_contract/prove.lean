import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 18 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (c₁₉_0 : Int) (c₁₉_1 : Int) (n₁₄ : Int), arg0 = .record [.int c₁₉_0, .int c₁₉_1] ∧ ρ.lookup ⟨14, "n"⟩ = some (.int n₁₄) ∧ isSInt32 c₁₉_0 ∧ isSInt32 c₁₉_1 ∧ (isSInt32 n₁₄) ∧ ((0 ≤ n₁₄) ∧ (n₁₄ ≤ 1000)) ∧ (((0 ≤ c₁₉_0) ∧ (c₁₉_0 ≤ n₁₄)) ∧ (c₁₉_1 = (2 * c₁₉_0)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₄ : Int) («%result₂₅» : Int), ρ.lookup ⟨14, "n"⟩ = some (.int n₁₄) ∧ res = .int «%result₂₅» ∧ (isSInt32 «%result₂₅») ∧ («%result₂₅» = (2 * n₁₄)) }
  | _ => none

/-- `let swap p = ...`, with its contract. -/
def swap₈_fn : RecFun where
  name := ⟨8, "swap"⟩
  recursive := false
  x := ⟨7, "p"⟩
  body := (.record [(.field (.var ⟨7, "p"⟩) 1), (.field (.var ⟨7, "p"⟩) 0)])
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₇_0 : Int) (p₇_1 : Int), arg0 = .record [.int p₇_0, .int p₇_1] ∧ isSInt32 p₇_0 ∧ isSInt32 p₇_1 ∧ ((((0 ≤ p₇_0) ∧ (p₇_0 ≤ 100)) ∧ (0 ≤ p₇_1)) ∧ (p₇_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₇_0 : Int) (p₇_1 : Int) («%result₉_0» : Int) («%result₉_1» : Int), arg0 = .record [.int p₇_0, .int p₇_1] ∧ res = .record [.int «%result₉_0», .int «%result₉_1»] ∧ isSInt32 p₇_0 ∧ isSInt32 p₇_1 ∧ isSInt32 «%result₉_0» ∧ isSInt32 «%result₉_1» ∧ ((«%result₉_0» = p₇_1) ∧ («%result₉_1» = p₇_0))
      | _, _, _, _ => False }

/-- The proof obligation of `swap`. If the proof fails, write one by hand. -/
theorem swap₈_body : swap₈_fn.BodyOk loopContracts [swap₈_fn] := by
  intro va μ ⟨p₇_0, p₇_1, hva, hpre⟩
  subst hva
  simp [swap₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_omega

/-- `swap` meets its contract: every call of `swap` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swap₈_correct : swap₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [swap₈_fn]) (.cons .nil swap₈_body) (by simp)

/-- `let height s = ...`, with its contract. -/
def height₁₂_fn : RecFun where
  name := ⟨12, "height"⟩
  recursive := false
  x := ⟨10, "s"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .sub (.field (.field (.var ⟨10, "s"⟩) 1) 1) (.field (.field (.var ⟨10, "s"⟩) 0) 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨8, "swap"⟩, swap₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (s₁₀_0_0 : Int) (s₁₀_0_1 : Int) (s₁₀_1_0 : Int) (s₁₀_1_1 : Int), arg0 = .record [.record [.int s₁₀_0_0, .int s₁₀_0_1], .record [.int s₁₀_1_0, .int s₁₀_1_1]] ∧ isSInt32 s₁₀_0_0 ∧ isSInt32 s₁₀_0_1 ∧ isSInt32 s₁₀_1_0 ∧ isSInt32 s₁₀_1_1 ∧ (((0 ≤ s₁₀_0_1) ∧ (s₁₀_0_1 ≤ s₁₀_1_1)) ∧ (s₁₀_1_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (s₁₀_0_0 : Int) (s₁₀_0_1 : Int) (s₁₀_1_0 : Int) (s₁₀_1_1 : Int) («%result₁₃» : Int), arg0 = .record [.record [.int s₁₀_0_0, .int s₁₀_0_1], .record [.int s₁₀_1_0, .int s₁₀_1_1]] ∧ res = .int «%result₁₃» ∧ isSInt32 s₁₀_0_0 ∧ isSInt32 s₁₀_0_1 ∧ isSInt32 s₁₀_1_0 ∧ isSInt32 s₁₀_1_1 ∧ (isSInt32 «%result₁₃») ∧ («%result₁₃» = (s₁₀_1_1 - s₁₀_0_1))
      | _, _, _, _ => False }

/-- The proof obligation of `height`. If the proof fails, write one by hand. -/
theorem height₁₂_body : height₁₂_fn.BodyOk loopContracts [height₁₂_fn, swap₈_fn] := by
  intro va μ ⟨s₁₀_0_0, s₁₀_0_1, s₁₀_1_0, s₁₀_1_1, hva, hpre⟩
  subst hva
  simp [height₁₂_fn, swap₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_omega

/-- `height` meets its contract: every call of `height` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem height₁₂_correct : height₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [height₁₂_fn, swap₈_fn]) (.cons (.cons .nil swap₈_body) height₁₂_body) (by simp)

/-- `let twice n = ...`, with its contract. -/
def twice₂₄_fn : RecFun where
  name := ⟨24, "twice"⟩
  recursive := false
  x := ⟨14, "n"⟩
  body := (.letin ⟨15, "c"⟩ (.record [(.int 0), (.int 0)]) (.letrec ⟨18, "%loop"⟩ ⟨19, "c"⟩ (.ite (.binop .lt (.field (.var ⟨19, "c"⟩) 0) (.var ⟨14, "n"⟩)) (.letin ⟨21, "c"⟩ (.setField (.var ⟨19, "c"⟩) 1 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨19, "c"⟩) 1) (.int 2)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨23, "c"⟩ (.setField (.var ⟨21, "c"⟩) 0 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨21, "c"⟩) 0) (.int 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.app (.var ⟨18, "%loop"⟩) (.var ⟨23, "c"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨16, "c"⟩ (.var ⟨19, "c"⟩) (.field (.var ⟨16, "c"⟩) 1)))) (.app (.var ⟨18, "%loop"⟩) (.var ⟨15, "c"⟩))))
  ρ := [(⟨12, "height"⟩, height₁₂_fn.clos), (⟨8, "swap"⟩, swap₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₄ : Int), arg0 = .int n₁₄ ∧ (isSInt32 n₁₄) ∧ ((0 ≤ n₁₄) ∧ (n₁₄ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₄ : Int) («%result₂₅» : Int), arg0 = .int n₁₄ ∧ res = .int «%result₂₅» ∧ (isSInt32 «%result₂₅») ∧ («%result₂₅» = (2 * n₁₄))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₄_body : twice₂₄_fn.BodyOk loopContracts [twice₂₄_fn, height₁₂_fn, swap₈_fn] := by
  intro va μ ⟨n₁₄, hva, hpre⟩
  subst hva
  simp [twice₂₄_fn, height₁₂_fn, swap₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₄_correct : twice₂₄_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₄_fn, height₁₂_fn, swap₈_fn]) (.cons (.cons (.cons .nil swap₈_body) height₁₂_body) twice₂₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let q = (swap {1; 2}) in (let s = {{0; 1}; {0; 4}} in (let %r = ((let %r = ((let %r = (q.0 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (height s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₂₄_fn, height₁₂_fn, swap₈_fn] (.letin ⟨26, "q"⟩ (.app (.var ⟨8, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨27, "s"⟩ (.record [(.record [(.int 0), (.int 1)]), (.record [(.int 0), (.int 4)])]) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨26, "q"⟩) 0) (.int 10)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨26, "q"⟩) 1)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨12, "height"⟩) (.var ⟨27, "s"⟩))) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨24, "twice"⟩, twice₂₄_fn.clos), (⟨12, "height"⟩, height₁₂_fn.clos), (⟨8, "swap"⟩, swap₈_fn.clos)] μ := by
  simp [twice₂₄_fn, height₁₂_fn, swap₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let q = (swap {1; 2}) in (let s = {{0; 1}; {0; 4}} in (let %r = ((let %r = ((let %r = (q.0 * 10) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + q.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (height s)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨26, "q"⟩ (.app (.var ⟨8, "swap"⟩) (.record [(.int 1), (.int 2)])) (.letin ⟨27, "s"⟩ (.record [(.record [(.int 0), (.int 1)]), (.record [(.int 0), (.int 4)])]) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .mul (.field (.var ⟨26, "q"⟩) 0) (.int 10)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.field (.var ⟨26, "q"⟩) 1)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨12, "height"⟩) (.var ⟨27, "s"⟩))) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (fun _ _ => True) [(⟨24, "twice"⟩, twice₂₄_fn.clos), (⟨12, "height"⟩, height₁₂_fn.clos), (⟨8, "swap"⟩, swap₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₂₄_fn, height₁₂_fn, swap₈_fn]) (.cons (.cons (.cons .nil swap₈_body) height₁₂_body) twice₂₄_body) (top1_wp μ)
