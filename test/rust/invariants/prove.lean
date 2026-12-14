import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 12 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₁₃ : Int) (n₈ : Int), arg0 = .int i₁₃ ∧ ρ.lookup ⟨8, "n"⟩ = some (.int n₈) ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 1000)) ∧ (isSInt32 i₁₃) ∧ ((0 ≤ i₁₃) ∧ (i₁₃ ≤ n₈))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₈ : Int) («%result₁₇» : Int), ρ.lookup ⟨8, "n"⟩ = some (.int n₈) ∧ res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ («%result₁₇» = n₈) }
  | 24 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₂₅ : Int) (s₂₆ : Int) (n₁₈ : Int), arg0 = .int i₂₅ ∧ arg1 = .int s₂₆ ∧ ρ.lookup ⟨18, "n"⟩ = some (.int n₁₈) ∧ (isSInt32 n₁₈) ∧ ((0 ≤ n₁₈) ∧ (n₁₈ ≤ 1000)) ∧ (isSInt32 i₂₅) ∧ (isSInt32 s₂₆) ∧ ((0 ≤ i₂₅) ∧ (i₂₅ ≤ n₁₈)) ∧ (s₂₆ = (2 * i₂₅))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₈ : Int) («%result₃₀» : Int), ρ.lookup ⟨18, "n"⟩ = some (.int n₁₈) ∧ res = .int «%result₃₀» ∧ (isSInt32 «%result₃₀») ∧ («%result₃₀» = (2 * n₁₈)) }
  | 34 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (n₃₅ : Int) (n₃₁ : Int), arg0 = .int n₃₅ ∧ ρ.lookup ⟨31, "n"⟩ = some (.int n₃₁) ∧ (isSInt32 n₃₁) ∧ ((0 ≤ n₃₁) ∧ (n₃₁ ≤ 1000)) ∧ (isSInt32 n₃₅) ∧ ((0 ≤ n₃₅) ∧ (n₃₅ ≤ 1000))
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₃₉» : Int), res = .int «%result₃₉» ∧ (isSInt32 «%result₃₉») ∧ («%result₃₉» = 0) }
  | 46 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₄₇ : Int) (s₄₈ : Int) (n₄₀ : Int), arg0 = .int i₄₇ ∧ arg1 = .int s₄₈ ∧ ρ.lookup ⟨40, "n"⟩ = some (.int n₄₀) ∧ (isSInt32 n₄₀) ∧ ((0 ≤ n₄₀) ∧ (n₄₀ ≤ 100)) ∧ (isSInt32 i₄₇) ∧ (isSInt32 s₄₈) ∧ (((0 ≤ i₄₇) ∧ (i₄₇ ≤ n₄₀)) ∧ (s₄₈ = (10 * i₄₇)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₄₀ : Int) («%result₅₇» : Int), ρ.lookup ⟨40, "n"⟩ = some (.int n₄₀) ∧ res = .int «%result₅₇» ∧ (isSInt32 «%result₅₇») ∧ («%result₅₇» = (10 * n₄₀)) }
  | 51 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (j₅₂ : Int) (s₅₃ : Int) (n₄₀ : Int) (i₄₇ : Int), arg0 = .int j₅₂ ∧ arg1 = .int s₅₃ ∧ ρ.lookup ⟨40, "n"⟩ = some (.int n₄₀) ∧ ρ.lookup ⟨47, "i"⟩ = some (.int i₄₇) ∧ (isSInt32 n₄₀) ∧ ((0 ≤ n₄₀) ∧ (n₄₀ ≤ 100)) ∧ (isSInt32 j₅₂) ∧ (isSInt32 s₅₃) ∧ (((((0 ≤ j₅₂) ∧ (j₅₂ ≤ 10)) ∧ (0 ≤ i₄₇)) ∧ (i₄₇ < n₄₀)) ∧ (s₅₃ = ((10 * i₄₇) + j₅₂)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₄₀ : Int) («%result₅₇» : Int), ρ.lookup ⟨40, "n"⟩ = some (.int n₄₀) ∧ res = .int «%result₅₇» ∧ (isSInt32 «%result₅₇») ∧ («%result₅₇» = (10 * n₄₀)) }
  | 62 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₆₃ : Int) (n₅₈ : Int), arg0 = .int i₆₃ ∧ ρ.lookup ⟨58, "n"⟩ = some (.int n₅₈) ∧ (isSInt32 n₅₈) ∧ (isSInt32 i₆₃) ∧ ((0 ≤ i₆₃) ∧ (i₆₃ ≤ 100))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₅ : Int), res = .int result₅ ∧ (isSInt32 result₅) }
  | 77 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (k₇₈ : Int) (s₇₉ : Int), arg0 = .int k₇₈ ∧ arg1 = .int s₇₉ ∧ (isSInt32 k₇₈) ∧ (isSInt32 s₇₉) ∧ (((0 ≤ k₇₈) ∧ (k₇₈ ≤ 5)) ∧ (s₇₉ = (3 * k₇₈)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₅ : Int), res = .int result₅ ∧ True }
  | _ => none

/-- `let count n = ...`, with its contract. -/
def count₁₆_fn : RecFun where
  name := ⟨16, "count"⟩
  recursive := false
  x := ⟨8, "n"⟩
  body := (.letin ⟨9, "i"⟩ (.int 0) (.letrec ⟨12, "%loop"⟩ ⟨13, "i"⟩ (.ite (.binop .lt (.var ⟨13, "i"⟩) (.var ⟨8, "n"⟩)) (.letin ⟨15, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨13, "i"⟩) (.int 1)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨15, "i"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨10, "i"⟩ (.var ⟨13, "i"⟩) (.var ⟨10, "i"⟩)))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨9, "i"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) («%result₁₇» : Int), arg0 = .int n₈ ∧ res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ («%result₁₇» = n₈)
      | _, _, _, _ => False }

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₁₆_body : count₁₆_fn.BodyOk loopContracts [count₁₆_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  simp [count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₁₆_correct : count₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [count₁₆_fn]) (.cons .nil count₁₆_body) (by simp)

/-- `let twice n = ...`, with its contract. -/
def twice₂₉_fn : RecFun where
  name := ⟨29, "twice"⟩
  recursive := false
  x := ⟨18, "n"⟩
  body := (.letin ⟨19, "s"⟩ (.int 0) (.letin ⟨22, "%start"⟩ (.int 0) (.letin ⟨23, "%end"⟩ (.var ⟨18, "n"⟩) (.letrec ⟨24, "%loop"⟩ ⟨25, "i"⟩ (.lam ⟨26, "s"⟩ (.ite (.binop .lt (.var ⟨25, "i"⟩) (.var ⟨23, "%end"⟩)) (.letin ⟨28, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨26, "s"⟩) (.int 2)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨24, "%loop"⟩) (.binop .add (.var ⟨25, "i"⟩) (.int 1))) (.var ⟨28, "s"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨20, "s"⟩ (.var ⟨26, "s"⟩) (.var ⟨20, "s"⟩))))) (.app (.app (.var ⟨24, "%loop"⟩) (.var ⟨22, "%start"⟩)) (.var ⟨19, "s"⟩))))))
  ρ := [(⟨16, "count"⟩, count₁₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₈ : Int), arg0 = .int n₁₈ ∧ (isSInt32 n₁₈) ∧ ((0 ≤ n₁₈) ∧ (n₁₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₈ : Int) («%result₃₀» : Int), arg0 = .int n₁₈ ∧ res = .int «%result₃₀» ∧ (isSInt32 «%result₃₀») ∧ («%result₃₀» = (2 * n₁₈))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₉_body : twice₂₉_fn.BodyOk loopContracts [twice₂₉_fn, count₁₆_fn] := by
  intro va μ ⟨n₁₈, hva, hpre⟩
  subst hva
  simp [twice₂₉_fn, count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₉_correct : twice₂₉_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₉_fn, count₁₆_fn]) (.cons (.cons .nil count₁₆_body) twice₂₉_body) (by simp)

/-- `let down n = ...`, with its contract. -/
def down₃₈_fn : RecFun where
  name := ⟨38, "down"⟩
  recursive := false
  x := ⟨31, "n"⟩
  body := (.letrec ⟨34, "%loop"⟩ ⟨35, "n"⟩ (.ite (.binop .gt (.var ⟨35, "n"⟩) (.int 0)) (.letin ⟨37, "n"⟩ (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨35, "n"⟩) (.int 1)) (.letin ⟨36, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨34, "%loop"⟩) (.var ⟨37, "n"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨32, "n"⟩ (.var ⟨35, "n"⟩) (.var ⟨32, "n"⟩)))) (.app (.var ⟨34, "%loop"⟩) (.var ⟨31, "n"⟩)))
  ρ := [(⟨29, "twice"⟩, twice₂₉_fn.clos), (⟨16, "count"⟩, count₁₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₁ : Int), arg0 = .int n₃₁ ∧ (isSInt32 n₃₁) ∧ ((0 ≤ n₃₁) ∧ (n₃₁ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₁ : Int) («%result₃₉» : Int), arg0 = .int n₃₁ ∧ res = .int «%result₃₉» ∧ (isSInt32 «%result₃₉») ∧ («%result₃₉» = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `down`. If the proof fails, write one by hand. -/
theorem down₃₈_body : down₃₈_fn.BodyOk loopContracts [down₃₈_fn, twice₂₉_fn, count₁₆_fn] := by
  intro va μ ⟨n₃₁, hva, hpre⟩
  subst hva
  simp [down₃₈_fn, twice₂₉_fn, count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `down` meets its contract: every call of `down` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem down₃₈_correct : down₃₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [down₃₈_fn, twice₂₉_fn, count₁₆_fn]) (.cons (.cons (.cons .nil count₁₆_body) twice₂₉_body) down₃₈_body) (by simp)

/-- `let tens n = ...`, with its contract. -/
def tens₅₆_fn : RecFun where
  name := ⟨56, "tens"⟩
  recursive := false
  x := ⟨40, "n"⟩
  body := (.letin ⟨41, "s"⟩ (.int 0) (.letin ⟨44, "%start"⟩ (.int 0) (.letin ⟨45, "%end"⟩ (.var ⟨40, "n"⟩) (.letrec ⟨46, "%loop"⟩ ⟨47, "i"⟩ (.lam ⟨48, "s"⟩ (.ite (.binop .lt (.var ⟨47, "i"⟩) (.var ⟨45, "%end"⟩)) (.letin ⟨49, "%start"⟩ (.int 0) (.letin ⟨50, "%end"⟩ (.int 10) (.letrec ⟨51, "%loop"⟩ ⟨52, "j"⟩ (.lam ⟨53, "s"⟩ (.ite (.binop .lt (.var ⟨52, "j"⟩) (.var ⟨50, "%end"⟩)) (.letin ⟨55, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨53, "s"⟩) (.int 1)) (.letin ⟨54, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨51, "%loop"⟩) (.binop .add (.var ⟨52, "j"⟩) (.int 1))) (.var ⟨55, "s"⟩))) (.app (.app (.var ⟨46, "%loop"⟩) (.binop .add (.var ⟨47, "i"⟩) (.int 1))) (.var ⟨53, "s"⟩)))) (.app (.app (.var ⟨51, "%loop"⟩) (.var ⟨49, "%start"⟩)) (.var ⟨48, "s"⟩))))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨42, "s"⟩ (.var ⟨48, "s"⟩) (.var ⟨42, "s"⟩))))) (.app (.app (.var ⟨46, "%loop"⟩) (.var ⟨44, "%start"⟩)) (.var ⟨41, "s"⟩))))))
  ρ := [(⟨38, "down"⟩, down₃₈_fn.clos), (⟨29, "twice"⟩, twice₂₉_fn.clos), (⟨16, "count"⟩, count₁₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₄₀ : Int), arg0 = .int n₄₀ ∧ (isSInt32 n₄₀) ∧ ((0 ≤ n₄₀) ∧ (n₄₀ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₄₀ : Int) («%result₅₇» : Int), arg0 = .int n₄₀ ∧ res = .int «%result₅₇» ∧ (isSInt32 «%result₅₇») ∧ («%result₅₇» = (10 * n₄₀))
      | _, _, _, _ => False }

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₅₆_body : tens₅₆_fn.BodyOk loopContracts [tens₅₆_fn, down₃₈_fn, twice₂₉_fn, count₁₆_fn] := by
  intro va μ ⟨n₄₀, hva, hpre⟩
  subst hva
  simp [tens₅₆_fn, down₃₈_fn, twice₂₉_fn, count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₅₆_correct : tens₅₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₅₆_fn, down₃₈_fn, twice₂₉_fn, count₁₆_fn]) (.cons (.cons (.cons (.cons .nil count₁₆_body) twice₂₉_body) down₃₈_body) tens₅₆_body) (by simp)

/-- `let steps n = ...`, without a contract: it gets the empty contract. Its proof
    says that `steps` doesn't fail on integers. -/
def steps₆₆_fn : RecFun where
  name := ⟨66, "steps"⟩
  recursive := false
  x := ⟨58, "n"⟩
  body := (.letin ⟨59, "i"⟩ (.int 0) (.letrec ⟨62, "%loop"⟩ ⟨63, "i"⟩ (.ite (.ite (.binop .lt (.var ⟨63, "i"⟩) (.var ⟨58, "n"⟩)) (.binop .lt (.var ⟨63, "i"⟩) (.int 100)) (.bool false)) (.letin ⟨65, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨63, "i"⟩) (.int 1)) (.letin ⟨64, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨62, "%loop"⟩) (.var ⟨65, "i"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨60, "i"⟩ (.var ⟨63, "i"⟩) (.var ⟨60, "i"⟩)))) (.app (.var ⟨62, "%loop"⟩) (.var ⟨59, "i"⟩))))
  ρ := [(⟨56, "tens"⟩, tens₅₆_fn.clos), (⟨38, "down"⟩, down₃₈_fn.clos), (⟨29, "twice"⟩, twice₂₉_fn.clos), (⟨16, "count"⟩, count₁₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₅₈ : Int), arg0 = .int n₅₈ ∧ (isSInt32 n₅₈)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅₈ : Int) (result₅ : Int), arg0 = .int n₅₈ ∧ res = .int result₅ ∧ (isSInt32 result₅)
      | _, _, _, _ => False }

/-- The proof obligation of `steps`. If the proof fails, write one by hand. -/
theorem steps₆₆_body : steps₆₆_fn.BodyOk loopContracts [steps₆₆_fn, tens₅₆_fn, down₃₈_fn, twice₂₉_fn, count₁₆_fn] := by
  intro va μ ⟨n₅₈, hva, hpre⟩
  subst hva
  simp [steps₆₆_fn, tens₅₆_fn, down₃₈_fn, twice₂₉_fn, count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `steps` meets its contract: every call of `steps` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem steps₆₆_correct : steps₆₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [steps₆₆_fn, tens₅₆_fn, down₃₈_fn, twice₂₉_fn, count₁₆_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₁₆_body) twice₂₉_body) down₃₈_body) tens₅₆_body) steps₆₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (steps 7) in (let s = 0 in (let %start = 0 in (let %end = 5 in (let rec %loop k = (fun s -> (if (k < %end) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop (k + 1)) s)) else (let %call = () in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))) in ((%loop %start) s))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [steps₆₆_fn, tens₅₆_fn, down₃₈_fn, twice₂₉_fn, count₁₆_fn] (.letin ⟨67, "_"⟩ (.app (.var ⟨66, "steps"⟩) (.int 7)) (.letin ⟨68, "s"⟩ (.int 0) (.letin ⟨75, "%start"⟩ (.int 0) (.letin ⟨76, "%end"⟩ (.int 5) (.letrec ⟨77, "%loop"⟩ ⟨78, "k"⟩ (.lam ⟨79, "s"⟩ (.ite (.binop .lt (.var ⟨78, "k"⟩) (.var ⟨76, "%end"⟩)) (.letin ⟨81, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨79, "s"⟩) (.int 3)) (.letin ⟨80, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨77, "%loop"⟩) (.binop .add (.var ⟨78, "k"⟩) (.int 1))) (.var ⟨81, "s"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨69, "s"⟩ (.var ⟨79, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨16, "count"⟩) (.int 3)) (.app (.var ⟨29, "twice"⟩) (.int 4))) (.letin ⟨70, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨38, "down"⟩) (.int 5))) (.letin ⟨71, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨56, "tens"⟩) (.int 2))) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨69, "s"⟩)) (.letin ⟨73, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))) (.app (.app (.var ⟨77, "%loop"⟩) (.var ⟨75, "%start"⟩)) (.var ⟨68, "s"⟩))))))) (fun _ _ => True) [(⟨66, "steps"⟩, steps₆₆_fn.clos), (⟨56, "tens"⟩, tens₅₆_fn.clos), (⟨38, "down"⟩, down₃₈_fn.clos), (⟨29, "twice"⟩, twice₂₉_fn.clos), (⟨16, "count"⟩, count₁₆_fn.clos)] μ := by
  simp [steps₆₆_fn, tens₅₆_fn, down₃₈_fn, twice₂₉_fn, count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let _ = (steps 7) in (let s = 0 in (let %start = 0 in (let %end = 5 in (let rec %loop k = (fun s -> (if (k < %end) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop (k + 1)) s)) else (let %call = () in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))) in ((%loop %start) s))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨67, "_"⟩ (.app (.var ⟨66, "steps"⟩) (.int 7)) (.letin ⟨68, "s"⟩ (.int 0) (.letin ⟨75, "%start"⟩ (.int 0) (.letin ⟨76, "%end"⟩ (.int 5) (.letrec ⟨77, "%loop"⟩ ⟨78, "k"⟩ (.lam ⟨79, "s"⟩ (.ite (.binop .lt (.var ⟨78, "k"⟩) (.var ⟨76, "%end"⟩)) (.letin ⟨81, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨79, "s"⟩) (.int 3)) (.letin ⟨80, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨77, "%loop"⟩) (.binop .add (.var ⟨78, "k"⟩) (.int 1))) (.var ⟨81, "s"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨69, "s"⟩ (.var ⟨79, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨16, "count"⟩) (.int 3)) (.app (.var ⟨29, "twice"⟩) (.int 4))) (.letin ⟨70, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨38, "down"⟩) (.int 5))) (.letin ⟨71, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨56, "tens"⟩) (.int 2))) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨69, "s"⟩)) (.letin ⟨73, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))) (.app (.app (.var ⟨77, "%loop"⟩) (.var ⟨75, "%start"⟩)) (.var ⟨68, "s"⟩))))))) (fun _ _ => True) [(⟨66, "steps"⟩, steps₆₆_fn.clos), (⟨56, "tens"⟩, tens₅₆_fn.clos), (⟨38, "down"⟩, down₃₈_fn.clos), (⟨29, "twice"⟩, twice₂₉_fn.clos), (⟨16, "count"⟩, count₁₆_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [steps₆₆_fn, tens₅₆_fn, down₃₈_fn, twice₂₉_fn, count₁₆_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₁₆_body) twice₂₉_body) down₃₈_body) tens₅₆_body) steps₆₆_body) (top1_wp μ)
