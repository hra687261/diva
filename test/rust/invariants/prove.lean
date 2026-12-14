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
      post := fun _ _ res _ => ∃ (n₇ : Int) («%result₁₆» : Int), ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ res = .int «%result₁₆» ∧ (isSInt32 «%result₁₆») ∧ («%result₁₆» = n₇) }
  | 23 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₂₄ : Int) (s₂₅ : Int) (n₁₇ : Int), arg0 = .int i₂₄ ∧ arg1 = .int s₂₅ ∧ ρ.lookup ⟨17, "n"⟩ = some (.int n₁₇) ∧ (isSInt32 n₁₇) ∧ ((0 ≤ n₁₇) ∧ (n₁₇ ≤ 1000)) ∧ (isSInt32 i₂₄) ∧ (isSInt32 s₂₅) ∧ ((0 ≤ i₂₄) ∧ (i₂₄ ≤ n₁₇)) ∧ (s₂₅ = (2 * i₂₄))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₇ : Int) («%result₂₉» : Int), ρ.lookup ⟨17, "n"⟩ = some (.int n₁₇) ∧ res = .int «%result₂₉» ∧ (isSInt32 «%result₂₉») ∧ («%result₂₉» = (2 * n₁₇)) }
  | 33 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (n₃₄ : Int) (n₃₀ : Int), arg0 = .int n₃₄ ∧ ρ.lookup ⟨30, "n"⟩ = some (.int n₃₀) ∧ (isSInt32 n₃₀) ∧ ((0 ≤ n₃₀) ∧ (n₃₀ ≤ 1000)) ∧ (isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 1000))
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₃₈» : Int), res = .int «%result₃₈» ∧ (isSInt32 «%result₃₈») ∧ («%result₃₈» = 0) }
  | 45 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₄₆ : Int) (s₄₇ : Int) (n₃₉ : Int), arg0 = .int i₄₆ ∧ arg1 = .int s₄₇ ∧ ρ.lookup ⟨39, "n"⟩ = some (.int n₃₉) ∧ (isSInt32 n₃₉) ∧ ((0 ≤ n₃₉) ∧ (n₃₉ ≤ 100)) ∧ (isSInt32 i₄₆) ∧ (isSInt32 s₄₇) ∧ (((0 ≤ i₄₆) ∧ (i₄₆ ≤ n₃₉)) ∧ (s₄₇ = (10 * i₄₆)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₉ : Int) («%result₅₆» : Int), ρ.lookup ⟨39, "n"⟩ = some (.int n₃₉) ∧ res = .int «%result₅₆» ∧ (isSInt32 «%result₅₆») ∧ («%result₅₆» = (10 * n₃₉)) }
  | 50 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (j₅₁ : Int) (s₅₂ : Int) (n₃₉ : Int) (i₄₆ : Int), arg0 = .int j₅₁ ∧ arg1 = .int s₅₂ ∧ ρ.lookup ⟨39, "n"⟩ = some (.int n₃₉) ∧ ρ.lookup ⟨46, "i"⟩ = some (.int i₄₆) ∧ (isSInt32 n₃₉) ∧ ((0 ≤ n₃₉) ∧ (n₃₉ ≤ 100)) ∧ (isSInt32 j₅₁) ∧ (isSInt32 s₅₂) ∧ (((((0 ≤ j₅₁) ∧ (j₅₁ ≤ 10)) ∧ (0 ≤ i₄₆)) ∧ (i₄₆ < n₃₉)) ∧ (s₅₂ = ((10 * i₄₆) + j₅₁)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₉ : Int) («%result₅₆» : Int), ρ.lookup ⟨39, "n"⟩ = some (.int n₃₉) ∧ res = .int «%result₅₆» ∧ (isSInt32 «%result₅₆») ∧ («%result₅₆» = (10 * n₃₉)) }
  | 61 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₆₂ : Int) (n₅₇ : Int), arg0 = .int i₆₂ ∧ ρ.lookup ⟨57, "n"⟩ = some (.int n₅₇) ∧ (isSInt32 n₅₇) ∧ (isSInt32 i₆₂) ∧ ((0 ≤ i₆₂) ∧ (i₆₂ ≤ 100))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₅ : Int), res = .int result₅ ∧ (isSInt32 result₅) }
  | 76 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (k₇₇ : Int) (s₇₈ : Int), arg0 = .int k₇₇ ∧ arg1 = .int s₇₈ ∧ (isSInt32 k₇₇) ∧ (isSInt32 s₇₈) ∧ (((0 ≤ k₇₇) ∧ (k₇₇ ≤ 5)) ∧ (s₇₈ = (3 * k₇₇)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₅ : Int), res = .int result₅ ∧ True }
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
      | [arg0], _, res, _ => ∃ (n₇ : Int) («%result₁₆» : Int), arg0 = .int n₇ ∧ res = .int «%result₁₆» ∧ (isSInt32 «%result₁₆») ∧ («%result₁₆» = n₇)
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
def twice₂₈_fn : RecFun where
  name := ⟨28, "twice"⟩
  recursive := false
  x := ⟨17, "n"⟩
  body := (.letin ⟨18, "s"⟩ (.int 0) (.letin ⟨21, "%start"⟩ (.int 0) (.letin ⟨22, "%end"⟩ (.var ⟨17, "n"⟩) (.letrec ⟨23, "%loop"⟩ ⟨24, "i"⟩ (.lam ⟨25, "s"⟩ (.ite (.binop .lt (.var ⟨24, "i"⟩) (.var ⟨22, "%end"⟩)) (.letin ⟨27, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨25, "s"⟩) (.int 2)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨23, "%loop"⟩) (.binop .add (.var ⟨24, "i"⟩) (.int 1))) (.var ⟨27, "s"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨19, "s"⟩ (.var ⟨25, "s"⟩) (.var ⟨19, "s"⟩))))) (.app (.app (.var ⟨23, "%loop"⟩) (.var ⟨21, "%start"⟩)) (.var ⟨18, "s"⟩))))))
  ρ := [(⟨15, "count"⟩, count₁₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₇ : Int), arg0 = .int n₁₇ ∧ (isSInt32 n₁₇) ∧ ((0 ≤ n₁₇) ∧ (n₁₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₇ : Int) («%result₂₉» : Int), arg0 = .int n₁₇ ∧ res = .int «%result₂₉» ∧ (isSInt32 «%result₂₉») ∧ («%result₂₉» = (2 * n₁₇))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₈_body : twice₂₈_fn.BodyOk loopContracts [twice₂₈_fn, count₁₅_fn] := by
  intro va μ ⟨n₁₇, hva, hpre⟩
  subst hva
  simp [twice₂₈_fn, count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₈_correct : twice₂₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₈_fn, count₁₅_fn]) (.cons (.cons .nil count₁₅_body) twice₂₈_body) (by simp)

/-- `let down n = ...`, with its contract. -/
def down₃₇_fn : RecFun where
  name := ⟨37, "down"⟩
  recursive := false
  x := ⟨30, "n"⟩
  body := (.letrec ⟨33, "%loop"⟩ ⟨34, "n"⟩ (.ite (.binop .gt (.var ⟨34, "n"⟩) (.int 0)) (.letin ⟨36, "n"⟩ (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨34, "n"⟩) (.int 1)) (.letin ⟨35, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨33, "%loop"⟩) (.var ⟨36, "n"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨31, "n"⟩ (.var ⟨34, "n"⟩) (.var ⟨31, "n"⟩)))) (.app (.var ⟨33, "%loop"⟩) (.var ⟨30, "n"⟩)))
  ρ := [(⟨28, "twice"⟩, twice₂₈_fn.clos), (⟨15, "count"⟩, count₁₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₀ : Int), arg0 = .int n₃₀ ∧ (isSInt32 n₃₀) ∧ ((0 ≤ n₃₀) ∧ (n₃₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₀ : Int) («%result₃₈» : Int), arg0 = .int n₃₀ ∧ res = .int «%result₃₈» ∧ (isSInt32 «%result₃₈») ∧ («%result₃₈» = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `down`. If the proof fails, write one by hand. -/
theorem down₃₇_body : down₃₇_fn.BodyOk loopContracts [down₃₇_fn, twice₂₈_fn, count₁₅_fn] := by
  intro va μ ⟨n₃₀, hva, hpre⟩
  subst hva
  simp [down₃₇_fn, twice₂₈_fn, count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `down` meets its contract: every call of `down` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem down₃₇_correct : down₃₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [down₃₇_fn, twice₂₈_fn, count₁₅_fn]) (.cons (.cons (.cons .nil count₁₅_body) twice₂₈_body) down₃₇_body) (by simp)

/-- `let tens n = ...`, with its contract. -/
def tens₅₅_fn : RecFun where
  name := ⟨55, "tens"⟩
  recursive := false
  x := ⟨39, "n"⟩
  body := (.letin ⟨40, "s"⟩ (.int 0) (.letin ⟨43, "%start"⟩ (.int 0) (.letin ⟨44, "%end"⟩ (.var ⟨39, "n"⟩) (.letrec ⟨45, "%loop"⟩ ⟨46, "i"⟩ (.lam ⟨47, "s"⟩ (.ite (.binop .lt (.var ⟨46, "i"⟩) (.var ⟨44, "%end"⟩)) (.letin ⟨48, "%start"⟩ (.int 0) (.letin ⟨49, "%end"⟩ (.int 10) (.letrec ⟨50, "%loop"⟩ ⟨51, "j"⟩ (.lam ⟨52, "s"⟩ (.ite (.binop .lt (.var ⟨51, "j"⟩) (.var ⟨49, "%end"⟩)) (.letin ⟨54, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨52, "s"⟩) (.int 1)) (.letin ⟨53, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨50, "%loop"⟩) (.binop .add (.var ⟨51, "j"⟩) (.int 1))) (.var ⟨54, "s"⟩))) (.app (.app (.var ⟨45, "%loop"⟩) (.binop .add (.var ⟨46, "i"⟩) (.int 1))) (.var ⟨52, "s"⟩)))) (.app (.app (.var ⟨50, "%loop"⟩) (.var ⟨48, "%start"⟩)) (.var ⟨47, "s"⟩))))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨41, "s"⟩ (.var ⟨47, "s"⟩) (.var ⟨41, "s"⟩))))) (.app (.app (.var ⟨45, "%loop"⟩) (.var ⟨43, "%start"⟩)) (.var ⟨40, "s"⟩))))))
  ρ := [(⟨37, "down"⟩, down₃₇_fn.clos), (⟨28, "twice"⟩, twice₂₈_fn.clos), (⟨15, "count"⟩, count₁₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₉ : Int), arg0 = .int n₃₉ ∧ (isSInt32 n₃₉) ∧ ((0 ≤ n₃₉) ∧ (n₃₉ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₉ : Int) («%result₅₆» : Int), arg0 = .int n₃₉ ∧ res = .int «%result₅₆» ∧ (isSInt32 «%result₅₆») ∧ («%result₅₆» = (10 * n₃₉))
      | _, _, _, _ => False }

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₅₅_body : tens₅₅_fn.BodyOk loopContracts [tens₅₅_fn, down₃₇_fn, twice₂₈_fn, count₁₅_fn] := by
  intro va μ ⟨n₃₉, hva, hpre⟩
  subst hva
  simp [tens₅₅_fn, down₃₇_fn, twice₂₈_fn, count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₅₅_correct : tens₅₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₅₅_fn, down₃₇_fn, twice₂₈_fn, count₁₅_fn]) (.cons (.cons (.cons (.cons .nil count₁₅_body) twice₂₈_body) down₃₇_body) tens₅₅_body) (by simp)

/-- `let steps n = ...`, without a contract: it gets the empty contract. Its proof
    says that `steps` doesn't fail on integers. -/
def steps₆₅_fn : RecFun where
  name := ⟨65, "steps"⟩
  recursive := false
  x := ⟨57, "n"⟩
  body := (.letin ⟨58, "i"⟩ (.int 0) (.letrec ⟨61, "%loop"⟩ ⟨62, "i"⟩ (.ite (.ite (.binop .lt (.var ⟨62, "i"⟩) (.var ⟨57, "n"⟩)) (.binop .lt (.var ⟨62, "i"⟩) (.int 100)) (.bool false)) (.letin ⟨64, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨62, "i"⟩) (.int 1)) (.letin ⟨63, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨61, "%loop"⟩) (.var ⟨64, "i"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨59, "i"⟩ (.var ⟨62, "i"⟩) (.var ⟨59, "i"⟩)))) (.app (.var ⟨61, "%loop"⟩) (.var ⟨58, "i"⟩))))
  ρ := [(⟨55, "tens"⟩, tens₅₅_fn.clos), (⟨37, "down"⟩, down₃₇_fn.clos), (⟨28, "twice"⟩, twice₂₈_fn.clos), (⟨15, "count"⟩, count₁₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₅₇ : Int), arg0 = .int n₅₇ ∧ (isSInt32 n₅₇)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅₇ : Int) (result₅ : Int), arg0 = .int n₅₇ ∧ res = .int result₅ ∧ (isSInt32 result₅)
      | _, _, _, _ => False }

/-- The proof obligation of `steps`. If the proof fails, write one by hand. -/
theorem steps₆₅_body : steps₆₅_fn.BodyOk loopContracts [steps₆₅_fn, tens₅₅_fn, down₃₇_fn, twice₂₈_fn, count₁₅_fn] := by
  intro va μ ⟨n₅₇, hva, hpre⟩
  subst hva
  simp [steps₆₅_fn, tens₅₅_fn, down₃₇_fn, twice₂₈_fn, count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `steps` meets its contract: every call of `steps` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem steps₆₅_correct : steps₆₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [steps₆₅_fn, tens₅₅_fn, down₃₇_fn, twice₂₈_fn, count₁₅_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₁₅_body) twice₂₈_body) down₃₇_body) tens₅₅_body) steps₆₅_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (steps 7) in (let s = 0 in (let %start = 0 in (let %end = 5 in (let rec %loop k = (fun s -> (if (k < %end) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop (k + 1)) s)) else (let %call = () in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))) in ((%loop %start) s))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [steps₆₅_fn, tens₅₅_fn, down₃₇_fn, twice₂₈_fn, count₁₅_fn] (.letin ⟨66, "_"⟩ (.app (.var ⟨65, "steps"⟩) (.int 7)) (.letin ⟨67, "s"⟩ (.int 0) (.letin ⟨74, "%start"⟩ (.int 0) (.letin ⟨75, "%end"⟩ (.int 5) (.letrec ⟨76, "%loop"⟩ ⟨77, "k"⟩ (.lam ⟨78, "s"⟩ (.ite (.binop .lt (.var ⟨77, "k"⟩) (.var ⟨75, "%end"⟩)) (.letin ⟨80, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨78, "s"⟩) (.int 3)) (.letin ⟨79, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨76, "%loop"⟩) (.binop .add (.var ⟨77, "k"⟩) (.int 1))) (.var ⟨80, "s"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨68, "s"⟩ (.var ⟨78, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨15, "count"⟩) (.int 3)) (.app (.var ⟨28, "twice"⟩) (.int 4))) (.letin ⟨69, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨37, "down"⟩) (.int 5))) (.letin ⟨70, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨55, "tens"⟩) (.int 2))) (.letin ⟨71, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨68, "s"⟩)) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))) (.app (.app (.var ⟨76, "%loop"⟩) (.var ⟨74, "%start"⟩)) (.var ⟨67, "s"⟩))))))) (fun _ _ => True) [(⟨65, "steps"⟩, steps₆₅_fn.clos), (⟨55, "tens"⟩, tens₅₅_fn.clos), (⟨37, "down"⟩, down₃₇_fn.clos), (⟨28, "twice"⟩, twice₂₈_fn.clos), (⟨15, "count"⟩, count₁₅_fn.clos)] μ := by
  simp [steps₆₅_fn, tens₅₅_fn, down₃₇_fn, twice₂₈_fn, count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let _ = (steps 7) in (let s = 0 in (let %start = 0 in (let %end = 5 in (let rec %loop k = (fun s -> (if (k < %end) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop (k + 1)) s)) else (let %call = () in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))) in ((%loop %start) s))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨66, "_"⟩ (.app (.var ⟨65, "steps"⟩) (.int 7)) (.letin ⟨67, "s"⟩ (.int 0) (.letin ⟨74, "%start"⟩ (.int 0) (.letin ⟨75, "%end"⟩ (.int 5) (.letrec ⟨76, "%loop"⟩ ⟨77, "k"⟩ (.lam ⟨78, "s"⟩ (.ite (.binop .lt (.var ⟨77, "k"⟩) (.var ⟨75, "%end"⟩)) (.letin ⟨80, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨78, "s"⟩) (.int 3)) (.letin ⟨79, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨76, "%loop"⟩) (.binop .add (.var ⟨77, "k"⟩) (.int 1))) (.var ⟨80, "s"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨68, "s"⟩ (.var ⟨78, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨15, "count"⟩) (.int 3)) (.app (.var ⟨28, "twice"⟩) (.int 4))) (.letin ⟨69, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨37, "down"⟩) (.int 5))) (.letin ⟨70, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨55, "tens"⟩) (.int 2))) (.letin ⟨71, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨68, "s"⟩)) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))) (.app (.app (.var ⟨76, "%loop"⟩) (.var ⟨74, "%start"⟩)) (.var ⟨67, "s"⟩))))))) (fun _ _ => True) [(⟨65, "steps"⟩, steps₆₅_fn.clos), (⟨55, "tens"⟩, tens₅₅_fn.clos), (⟨37, "down"⟩, down₃₇_fn.clos), (⟨28, "twice"⟩, twice₂₈_fn.clos), (⟨15, "count"⟩, count₁₅_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [steps₆₅_fn, tens₅₅_fn, down₃₇_fn, twice₂₈_fn, count₁₅_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₁₅_body) twice₂₈_body) down₃₇_body) tens₅₅_body) steps₆₅_body) (top1_wp μ)
