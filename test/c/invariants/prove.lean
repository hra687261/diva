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
        | [arg0], _ => ∃ (i₁₂ : Int) (n₇ : Int), arg0 = .int i₁₂ ∧ ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000)) ∧ (isSInt32 i₁₂) ∧ ((0 ≤ i₁₂) ∧ (i₁₂ ≤ n₇))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₇ : Int) (result₁₆ : Int), ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ res = .int result₁₆ ∧ (isSInt32 result₁₆) ∧ (result₁₆ = n₇) }
  | 23 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₂₄ : Int) (s₂₅ : Int) (n₁₇ : Int), arg0 = .int i₂₄ ∧ arg1 = .int s₂₅ ∧ ρ.lookup ⟨17, "n"⟩ = some (.int n₁₇) ∧ (isSInt32 n₁₇) ∧ ((0 ≤ n₁₇) ∧ (n₁₇ ≤ 1000)) ∧ (isSInt32 i₂₄) ∧ (isSInt32 s₂₅) ∧ ((0 ≤ i₂₄) ∧ (i₂₄ ≤ n₁₇)) ∧ (s₂₅ = (2 * i₂₄))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₇ : Int) (result₃₁ : Int), ρ.lookup ⟨17, "n"⟩ = some (.int n₁₇) ∧ res = .int result₃₁ ∧ (isSInt32 result₃₁) ∧ (result₃₁ = (2 * n₁₇)) }
  | 35 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (n₃₆ : Int) (n₃₂ : Int), arg0 = .int n₃₆ ∧ ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 1000)) ∧ (isSInt32 n₃₆) ∧ ((0 ≤ n₃₆) ∧ (n₃₆ ≤ 1000))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₄₀ : Int), res = .int result₄₀ ∧ (isSInt32 result₄₀) ∧ (result₄₀ = 0) }
  | 47 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₄₈ : Int) (s₄₉ : Int) (n₄₁ : Int), arg0 = .int i₄₈ ∧ arg1 = .int s₄₉ ∧ ρ.lookup ⟨41, "n"⟩ = some (.int n₄₁) ∧ (isSInt32 n₄₁) ∧ ((0 ≤ n₄₁) ∧ (n₄₁ ≤ 100)) ∧ (isSInt32 i₄₈) ∧ (isSInt32 s₄₉) ∧ ((0 ≤ i₄₈) ∧ ((i₄₈ ≤ n₄₁) ∧ (s₄₉ = (10 * i₄₈))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₄₁ : Int) (result₆₄ : Int), ρ.lookup ⟨41, "n"⟩ = some (.int n₄₁) ∧ res = .int result₆₄ ∧ (isSInt32 result₆₄) ∧ (result₆₄ = (10 * n₄₁)) }
  | 56 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (j₅₇ : Int) (s₅₈ : Int) (n₄₁ : Int) (i₄₈ : Int), arg0 = .int j₅₇ ∧ arg1 = .int s₅₈ ∧ ρ.lookup ⟨41, "n"⟩ = some (.int n₄₁) ∧ ρ.lookup ⟨48, "i"⟩ = some (.int i₄₈) ∧ (isSInt32 n₄₁) ∧ ((0 ≤ n₄₁) ∧ (n₄₁ ≤ 100)) ∧ (isSInt32 j₅₇) ∧ (isSInt32 s₅₈) ∧ ((0 ≤ j₅₇) ∧ ((j₅₇ ≤ 10) ∧ ((0 ≤ i₄₈) ∧ ((i₄₈ < n₄₁) ∧ (s₅₈ = ((10 * i₄₈) + j₅₇))))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₄₁ : Int) (result₆₄ : Int), ρ.lookup ⟨41, "n"⟩ = some (.int n₄₁) ∧ res = .int result₆₄ ∧ (isSInt32 result₆₄) ∧ (result₆₄ = (10 * n₄₁)) }
  | 69 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₇₀ : Int) (n₆₅ : Int), arg0 = .int i₇₀ ∧ ρ.lookup ⟨65, "n"⟩ = some (.int n₆₅) ∧ (isSInt32 n₆₅) ∧ (isSInt32 i₇₀) ∧ ((0 ≤ i₇₀) ∧ (i₇₀ ≤ 100))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₅ : Int), res = .int result₅ ∧ (isSInt32 result₅) }
  | 84 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (k₈₅ : Int) (s₈₆ : Int), arg0 = .int k₈₅ ∧ arg1 = .int s₈₆ ∧ (isSInt32 k₈₅) ∧ (isSInt32 s₈₆) ∧ ((0 ≤ k₈₅) ∧ ((k₈₅ ≤ 5) ∧ (s₈₆ = (3 * k₈₅))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₅ : Int), res = .int result₅ ∧ (isSInt32 result₅) }
  | _ => none

/-- `let count n = ...`, with its contract. -/
def count₁₅_fn : RecFun where
  name := ⟨15, "count"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨8, "i"⟩ (.int 0) (.letrec ⟨11, "%loop"⟩ ⟨12, "i"⟩ (.ite (.binop .lt (.var ⟨12, "i"⟩) (.var ⟨7, "n"⟩)) (.letin ⟨14, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨12, "i"⟩) (.int 1)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨14, "i"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨9, "i"⟩ (.var ⟨12, "i"⟩) (.var ⟨9, "i"⟩)))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨8, "i"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) (result₁₆ : Int), arg0 = .int n₇ ∧ res = .int result₁₆ ∧ (isSInt32 result₁₆) ∧ (result₁₆ = n₇)
      | _, _, _, _ => False }

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₁₅_body : count₁₅_fn.BodyOk loopContracts [count₁₅_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  simp [count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₁₅_correct : count₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [count₁₅_fn]) (.cons .nil count₁₅_body) (by simp)

/-- `let twice n = ...`, with its contract. -/
def twice₃₀_fn : RecFun where
  name := ⟨30, "twice"⟩
  recursive := false
  x := ⟨17, "n"⟩
  body := (.letin ⟨18, "s"⟩ (.int 0) (.letin ⟨19, "i"⟩ (.int 0) (.letrec ⟨23, "%loop"⟩ ⟨24, "i"⟩ (.lam ⟨25, "s"⟩ (.ite (.binop .lt (.var ⟨24, "i"⟩) (.var ⟨17, "n"⟩)) (.letin ⟨27, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨25, "s"⟩) (.int 2)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨29, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨24, "i"⟩) (.int 1)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨23, "%loop"⟩) (.var ⟨29, "i"⟩)) (.var ⟨27, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨20, "i"⟩ (.var ⟨24, "i"⟩) (.letin ⟨21, "s"⟩ (.var ⟨25, "s"⟩) (.var ⟨21, "s"⟩)))))) (.app (.app (.var ⟨23, "%loop"⟩) (.var ⟨19, "i"⟩)) (.var ⟨18, "s"⟩)))))
  ρ := [(⟨15, "count"⟩, count₁₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₇ : Int), arg0 = .int n₁₇ ∧ (isSInt32 n₁₇) ∧ ((0 ≤ n₁₇) ∧ (n₁₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₇ : Int) (result₃₁ : Int), arg0 = .int n₁₇ ∧ res = .int result₃₁ ∧ (isSInt32 result₃₁) ∧ (result₃₁ = (2 * n₁₇))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₃₀_body : twice₃₀_fn.BodyOk loopContracts [twice₃₀_fn, count₁₅_fn] := by
  intro va μ ⟨n₁₇, hva, hpre⟩
  subst hva
  simp [twice₃₀_fn, count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₃₀_correct : twice₃₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₃₀_fn, count₁₅_fn]) (.cons (.cons .nil count₁₅_body) twice₃₀_body) (by simp)

/-- `let down n = ...`, with its contract. -/
def down₃₉_fn : RecFun where
  name := ⟨39, "down"⟩
  recursive := false
  x := ⟨32, "n"⟩
  body := (.letrec ⟨35, "%loop"⟩ ⟨36, "n"⟩ (.ite (.binop .gt (.var ⟨36, "n"⟩) (.int 0)) (.letin ⟨38, "n"⟩ (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨36, "n"⟩) (.int 1)) (.letin ⟨37, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨35, "%loop"⟩) (.var ⟨38, "n"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨33, "n"⟩ (.var ⟨36, "n"⟩) (.var ⟨33, "n"⟩)))) (.app (.var ⟨35, "%loop"⟩) (.var ⟨32, "n"⟩)))
  ρ := [(⟨30, "twice"⟩, twice₃₀_fn.clos), (⟨15, "count"⟩, count₁₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₂ : Int), arg0 = .int n₃₂ ∧ (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₂ : Int) (result₄₀ : Int), arg0 = .int n₃₂ ∧ res = .int result₄₀ ∧ (isSInt32 result₄₀) ∧ (result₄₀ = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `down`. If the proof fails, write one by hand. -/
theorem down₃₉_body : down₃₉_fn.BodyOk loopContracts [down₃₉_fn, twice₃₀_fn, count₁₅_fn] := by
  intro va μ ⟨n₃₂, hva, hpre⟩
  subst hva
  simp [down₃₉_fn, twice₃₀_fn, count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `down` meets its contract: every call of `down` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem down₃₉_correct : down₃₉_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [down₃₉_fn, twice₃₀_fn, count₁₅_fn]) (.cons (.cons (.cons .nil count₁₅_body) twice₃₀_body) down₃₉_body) (by simp)

/-- `let tens n = ...`, with its contract. -/
def tens₆₃_fn : RecFun where
  name := ⟨63, "tens"⟩
  recursive := false
  x := ⟨41, "n"⟩
  body := (.letin ⟨42, "s"⟩ (.int 0) (.letin ⟨43, "i"⟩ (.int 0) (.letrec ⟨47, "%loop"⟩ ⟨48, "i"⟩ (.lam ⟨49, "s"⟩ (.ite (.binop .lt (.var ⟨48, "i"⟩) (.var ⟨41, "n"⟩)) (.letin ⟨50, "j"⟩ (.int 0) (.letrec ⟨56, "%loop"⟩ ⟨57, "j"⟩ (.lam ⟨58, "s"⟩ (.ite (.binop .lt (.var ⟨57, "j"⟩) (.int 10)) (.letin ⟨60, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨58, "s"⟩) (.int 1)) (.letin ⟨59, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨62, "j"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨57, "j"⟩) (.int 1)) (.letin ⟨61, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨56, "%loop"⟩) (.var ⟨62, "j"⟩)) (.var ⟨60, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨51, "j"⟩ (.var ⟨57, "j"⟩) (.letin ⟨52, "s"⟩ (.var ⟨58, "s"⟩) (.letin ⟨54, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨48, "i"⟩) (.int 1)) (.letin ⟨53, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨47, "%loop"⟩) (.var ⟨54, "i"⟩)) (.var ⟨52, "s"⟩)))))))) (.app (.app (.var ⟨56, "%loop"⟩) (.var ⟨50, "j"⟩)) (.var ⟨49, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨44, "i"⟩ (.var ⟨48, "i"⟩) (.letin ⟨45, "s"⟩ (.var ⟨49, "s"⟩) (.var ⟨45, "s"⟩)))))) (.app (.app (.var ⟨47, "%loop"⟩) (.var ⟨43, "i"⟩)) (.var ⟨42, "s"⟩)))))
  ρ := [(⟨39, "down"⟩, down₃₉_fn.clos), (⟨30, "twice"⟩, twice₃₀_fn.clos), (⟨15, "count"⟩, count₁₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₄₁ : Int), arg0 = .int n₄₁ ∧ (isSInt32 n₄₁) ∧ ((0 ≤ n₄₁) ∧ (n₄₁ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₄₁ : Int) (result₆₄ : Int), arg0 = .int n₄₁ ∧ res = .int result₆₄ ∧ (isSInt32 result₆₄) ∧ (result₆₄ = (10 * n₄₁))
      | _, _, _, _ => False }

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₆₃_body : tens₆₃_fn.BodyOk loopContracts [tens₆₃_fn, down₃₉_fn, twice₃₀_fn, count₁₅_fn] := by
  intro va μ ⟨n₄₁, hva, hpre⟩
  subst hva
  simp [tens₆₃_fn, down₃₉_fn, twice₃₀_fn, count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₆₃_correct : tens₆₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₆₃_fn, down₃₉_fn, twice₃₀_fn, count₁₅_fn]) (.cons (.cons (.cons (.cons .nil count₁₅_body) twice₃₀_body) down₃₉_body) tens₆₃_body) (by simp)

/-- `let steps n = ...`, without a contract: it gets the empty contract. Its proof
    says that `steps` doesn't fail on integers. -/
def steps₇₃_fn : RecFun where
  name := ⟨73, "steps"⟩
  recursive := false
  x := ⟨65, "n"⟩
  body := (.letin ⟨66, "i"⟩ (.int 0) (.letrec ⟨69, "%loop"⟩ ⟨70, "i"⟩ (.ite (.ite (.binop .lt (.var ⟨70, "i"⟩) (.var ⟨65, "n"⟩)) (.binop .lt (.var ⟨70, "i"⟩) (.int 100)) (.bool false)) (.letin ⟨72, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨70, "i"⟩) (.int 1)) (.letin ⟨71, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨69, "%loop"⟩) (.var ⟨72, "i"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨67, "i"⟩ (.var ⟨70, "i"⟩) (.var ⟨67, "i"⟩)))) (.app (.var ⟨69, "%loop"⟩) (.var ⟨66, "i"⟩))))
  ρ := [(⟨63, "tens"⟩, tens₆₃_fn.clos), (⟨39, "down"⟩, down₃₉_fn.clos), (⟨30, "twice"⟩, twice₃₀_fn.clos), (⟨15, "count"⟩, count₁₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₆₅ : Int), arg0 = .int n₆₅ ∧ (isSInt32 n₆₅)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₆₅ : Int) (result₅ : Int), arg0 = .int n₆₅ ∧ res = .int result₅ ∧ (isSInt32 result₅)
      | _, _, _, _ => False }

/-- The proof obligation of `steps`. If the proof fails, write one by hand. -/
theorem steps₇₃_body : steps₇₃_fn.BodyOk loopContracts [steps₇₃_fn, tens₆₃_fn, down₃₉_fn, twice₃₀_fn, count₁₅_fn] := by
  intro va μ ⟨n₆₅, hva, hpre⟩
  subst hva
  simp [steps₇₃_fn, tens₆₃_fn, down₃₉_fn, twice₃₀_fn, count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `steps` meets its contract: every call of `steps` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem steps₇₃_correct : steps₇₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [steps₇₃_fn, tens₆₃_fn, down₃₉_fn, twice₃₀_fn, count₁₅_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₁₅_body) twice₃₀_body) down₃₉_body) tens₆₃_body) steps₇₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (steps 7) in (let s = 0 in (let k = 0 in (let rec %loop k = (fun s -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop k) s))) else (let %call = () in (let k = k in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop k) s)))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [steps₇₃_fn, tens₆₃_fn, down₃₉_fn, twice₃₀_fn, count₁₅_fn] (.letin ⟨74, "_"⟩ (.app (.var ⟨73, "steps"⟩) (.int 7)) (.letin ⟨75, "s"⟩ (.int 0) (.letin ⟨76, "k"⟩ (.int 0) (.letrec ⟨84, "%loop"⟩ ⟨85, "k"⟩ (.lam ⟨86, "s"⟩ (.ite (.binop .lt (.var ⟨85, "k"⟩) (.int 5)) (.letin ⟨88, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨86, "s"⟩) (.int 3)) (.letin ⟨87, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨90, "k"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨85, "k"⟩) (.int 1)) (.letin ⟨89, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨84, "%loop"⟩) (.var ⟨90, "k"⟩)) (.var ⟨88, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨77, "k"⟩ (.var ⟨85, "k"⟩) (.letin ⟨78, "s"⟩ (.var ⟨86, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨15, "count"⟩) (.int 3)) (.app (.var ⟨30, "twice"⟩) (.int 4))) (.letin ⟨79, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨39, "down"⟩) (.int 5))) (.letin ⟨80, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨63, "tens"⟩) (.int 2))) (.letin ⟨81, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨78, "s"⟩)) (.letin ⟨82, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (.app (.app (.var ⟨84, "%loop"⟩) (.var ⟨76, "k"⟩)) (.var ⟨75, "s"⟩)))))) (fun _ _ => True) [(⟨73, "steps"⟩, steps₇₃_fn.clos), (⟨63, "tens"⟩, tens₆₃_fn.clos), (⟨39, "down"⟩, down₃₉_fn.clos), (⟨30, "twice"⟩, twice₃₀_fn.clos), (⟨15, "count"⟩, count₁₅_fn.clos)] μ := by
  simp [steps₇₃_fn, tens₆₃_fn, down₃₉_fn, twice₃₀_fn, count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let _ = (steps 7) in (let s = 0 in (let k = 0 in (let rec %loop k = (fun s -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop k) s))) else (let %call = () in (let k = k in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop k) s)))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨74, "_"⟩ (.app (.var ⟨73, "steps"⟩) (.int 7)) (.letin ⟨75, "s"⟩ (.int 0) (.letin ⟨76, "k"⟩ (.int 0) (.letrec ⟨84, "%loop"⟩ ⟨85, "k"⟩ (.lam ⟨86, "s"⟩ (.ite (.binop .lt (.var ⟨85, "k"⟩) (.int 5)) (.letin ⟨88, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨86, "s"⟩) (.int 3)) (.letin ⟨87, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨90, "k"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨85, "k"⟩) (.int 1)) (.letin ⟨89, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨84, "%loop"⟩) (.var ⟨90, "k"⟩)) (.var ⟨88, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨77, "k"⟩ (.var ⟨85, "k"⟩) (.letin ⟨78, "s"⟩ (.var ⟨86, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨15, "count"⟩) (.int 3)) (.app (.var ⟨30, "twice"⟩) (.int 4))) (.letin ⟨79, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨39, "down"⟩) (.int 5))) (.letin ⟨80, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨63, "tens"⟩) (.int 2))) (.letin ⟨81, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨78, "s"⟩)) (.letin ⟨82, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (.app (.app (.var ⟨84, "%loop"⟩) (.var ⟨76, "k"⟩)) (.var ⟨75, "s"⟩)))))) (fun _ _ => True) [(⟨73, "steps"⟩, steps₇₃_fn.clos), (⟨63, "tens"⟩, tens₆₃_fn.clos), (⟨39, "down"⟩, down₃₉_fn.clos), (⟨30, "twice"⟩, twice₃₀_fn.clos), (⟨15, "count"⟩, count₁₅_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [steps₇₃_fn, tens₆₃_fn, down₃₉_fn, twice₃₀_fn, count₁₅_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₁₅_body) twice₃₀_body) down₃₉_body) tens₆₃_body) steps₇₃_body) (top1_wp μ)
