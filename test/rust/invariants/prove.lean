import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 10 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₁₁ : Int) (n₆ : Int), arg0 = .int i₁₁ ∧ ρ.lookup ⟨6, "n"⟩ = some (.int n₆) ∧ (isSInt32 n₆) ∧ ((0 ≤ n₆) ∧ (n₆ ≤ 1000)) ∧ (isSInt32 i₁₁) ∧ ((0 ≤ i₁₁) ∧ (i₁₁ ≤ n₆))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₆ : Int) («%result₁₅» : Int), ρ.lookup ⟨6, "n"⟩ = some (.int n₆) ∧ res = .int «%result₁₅» ∧ (isSInt32 «%result₁₅») ∧ («%result₁₅» = n₆) }
  | 22 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₂₃ : Int) (s₂₄ : Int) (n₁₆ : Int), arg0 = .int i₂₃ ∧ arg1 = .int s₂₄ ∧ ρ.lookup ⟨16, "n"⟩ = some (.int n₁₆) ∧ (isSInt32 n₁₆) ∧ ((0 ≤ n₁₆) ∧ (n₁₆ ≤ 1000)) ∧ (isSInt32 i₂₃) ∧ (isSInt32 s₂₄) ∧ ((0 ≤ i₂₃) ∧ (i₂₃ ≤ n₁₆)) ∧ (s₂₄ = (2 * i₂₃))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₆ : Int) («%result₂₈» : Int), ρ.lookup ⟨16, "n"⟩ = some (.int n₁₆) ∧ res = .int «%result₂₈» ∧ (isSInt32 «%result₂₈») ∧ («%result₂₈» = (2 * n₁₆)) }
  | 32 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (n₃₃ : Int) (n₂₉ : Int), arg0 = .int n₃₃ ∧ ρ.lookup ⟨29, "n"⟩ = some (.int n₂₉) ∧ (isSInt32 n₂₉) ∧ ((0 ≤ n₂₉) ∧ (n₂₉ ≤ 1000)) ∧ (isSInt32 n₃₃) ∧ ((0 ≤ n₃₃) ∧ (n₃₃ ≤ 1000))
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₃₇» : Int), res = .int «%result₃₇» ∧ (isSInt32 «%result₃₇») ∧ («%result₃₇» = 0) }
  | 44 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₄₅ : Int) (s₄₆ : Int) (n₃₈ : Int), arg0 = .int i₄₅ ∧ arg1 = .int s₄₆ ∧ ρ.lookup ⟨38, "n"⟩ = some (.int n₃₈) ∧ (isSInt32 n₃₈) ∧ ((0 ≤ n₃₈) ∧ (n₃₈ ≤ 100)) ∧ (isSInt32 i₄₅) ∧ (isSInt32 s₄₆) ∧ (((0 ≤ i₄₅) ∧ (i₄₅ ≤ n₃₈)) ∧ (s₄₆ = (10 * i₄₅)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₈ : Int) («%result₅₅» : Int), ρ.lookup ⟨38, "n"⟩ = some (.int n₃₈) ∧ res = .int «%result₅₅» ∧ (isSInt32 «%result₅₅») ∧ («%result₅₅» = (10 * n₃₈)) }
  | 49 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (j₅₀ : Int) (s₅₁ : Int) (n₃₈ : Int) (i₄₅ : Int), arg0 = .int j₅₀ ∧ arg1 = .int s₅₁ ∧ ρ.lookup ⟨38, "n"⟩ = some (.int n₃₈) ∧ ρ.lookup ⟨45, "i"⟩ = some (.int i₄₅) ∧ (isSInt32 n₃₈) ∧ ((0 ≤ n₃₈) ∧ (n₃₈ ≤ 100)) ∧ (isSInt32 j₅₀) ∧ (isSInt32 s₅₁) ∧ (((((0 ≤ j₅₀) ∧ (j₅₀ ≤ 10)) ∧ (0 ≤ i₄₅)) ∧ (i₄₅ < n₃₈)) ∧ (s₅₁ = ((10 * i₄₅) + j₅₀)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₈ : Int) («%result₅₅» : Int), ρ.lookup ⟨38, "n"⟩ = some (.int n₃₈) ∧ res = .int «%result₅₅» ∧ (isSInt32 «%result₅₅») ∧ («%result₅₅» = (10 * n₃₈)) }
  | 60 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₆₁ : Int) (n₅₆ : Int), arg0 = .int i₆₁ ∧ ρ.lookup ⟨56, "n"⟩ = some (.int n₅₆) ∧ (isSInt32 n₅₆) ∧ (isSInt32 i₆₁) ∧ ((0 ≤ i₆₁) ∧ (i₆₁ ≤ 100))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₅ : Int), res = .int result₅ ∧ (isSInt32 result₅) }
  | 75 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (k₇₆ : Int) (s₇₇ : Int), arg0 = .int k₇₆ ∧ arg1 = .int s₇₇ ∧ (isSInt32 k₇₆) ∧ (isSInt32 s₇₇) ∧ (((0 ≤ k₇₆) ∧ (k₇₆ ≤ 5)) ∧ (s₇₇ = (3 * k₇₆)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₅ : Int), res = .int result₅ ∧ True }
  | _ => none

/-- `let count n = ...`, with its contract. -/
def count₁₄_fn : RecFun where
  name := ⟨14, "count"⟩
  recursive := false
  x := ⟨6, "n"⟩
  body := (.letin ⟨7, "i"⟩ (.int 0) (.letrec ⟨10, "%loop"⟩ ⟨11, "i"⟩ (.ite (.binop .lt (.var ⟨11, "i"⟩) (.var ⟨6, "n"⟩)) (.letin ⟨13, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨11, "i"⟩) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨10, "%loop"⟩) (.var ⟨13, "i"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨8, "i"⟩ (.var ⟨11, "i"⟩) (.var ⟨8, "i"⟩)))) (.app (.var ⟨10, "%loop"⟩) (.var ⟨7, "i"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₆ : Int), arg0 = .int n₆ ∧ (isSInt32 n₆) ∧ ((0 ≤ n₆) ∧ (n₆ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₆ : Int) («%result₁₅» : Int), arg0 = .int n₆ ∧ res = .int «%result₁₅» ∧ (isSInt32 «%result₁₅») ∧ («%result₁₅» = n₆)
      | _, _, _, _ => False }

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₁₄_body : count₁₄_fn.BodyOk loopContracts [count₁₄_fn] := by
  intro va μ ⟨n₆, hva, hpre⟩
  subst hva
  simp [count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₁₄_correct : count₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [count₁₄_fn]) (.cons .nil count₁₄_body) (by simp)

/-- `let twice n = ...`, with its contract. -/
def twice₂₇_fn : RecFun where
  name := ⟨27, "twice"⟩
  recursive := false
  x := ⟨16, "n"⟩
  body := (.letin ⟨17, "s"⟩ (.int 0) (.letin ⟨20, "%start"⟩ (.int 0) (.letin ⟨21, "%end"⟩ (.var ⟨16, "n"⟩) (.letrec ⟨22, "%loop"⟩ ⟨23, "i"⟩ (.lam ⟨24, "s"⟩ (.ite (.binop .lt (.var ⟨23, "i"⟩) (.var ⟨21, "%end"⟩)) (.letin ⟨26, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨24, "s"⟩) (.int 2)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨22, "%loop"⟩) (.binop .add (.var ⟨23, "i"⟩) (.int 1))) (.var ⟨26, "s"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨18, "s"⟩ (.var ⟨24, "s"⟩) (.var ⟨18, "s"⟩))))) (.app (.app (.var ⟨22, "%loop"⟩) (.var ⟨20, "%start"⟩)) (.var ⟨17, "s"⟩))))))
  ρ := [(⟨14, "count"⟩, count₁₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₆ : Int), arg0 = .int n₁₆ ∧ (isSInt32 n₁₆) ∧ ((0 ≤ n₁₆) ∧ (n₁₆ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₆ : Int) («%result₂₈» : Int), arg0 = .int n₁₆ ∧ res = .int «%result₂₈» ∧ (isSInt32 «%result₂₈») ∧ («%result₂₈» = (2 * n₁₆))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₇_body : twice₂₇_fn.BodyOk loopContracts [twice₂₇_fn, count₁₄_fn] := by
  intro va μ ⟨n₁₆, hva, hpre⟩
  subst hva
  simp [twice₂₇_fn, count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₇_correct : twice₂₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₇_fn, count₁₄_fn]) (.cons (.cons .nil count₁₄_body) twice₂₇_body) (by simp)

/-- `let down n = ...`, with its contract. -/
def down₃₆_fn : RecFun where
  name := ⟨36, "down"⟩
  recursive := false
  x := ⟨29, "n"⟩
  body := (.letrec ⟨32, "%loop"⟩ ⟨33, "n"⟩ (.ite (.binop .gt (.var ⟨33, "n"⟩) (.int 0)) (.letin ⟨35, "n"⟩ (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨33, "n"⟩) (.int 1)) (.letin ⟨34, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨32, "%loop"⟩) (.var ⟨35, "n"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨30, "n"⟩ (.var ⟨33, "n"⟩) (.var ⟨30, "n"⟩)))) (.app (.var ⟨32, "%loop"⟩) (.var ⟨29, "n"⟩)))
  ρ := [(⟨27, "twice"⟩, twice₂₇_fn.clos), (⟨14, "count"⟩, count₁₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂₉ : Int), arg0 = .int n₂₉ ∧ (isSInt32 n₂₉) ∧ ((0 ≤ n₂₉) ∧ (n₂₉ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂₉ : Int) («%result₃₇» : Int), arg0 = .int n₂₉ ∧ res = .int «%result₃₇» ∧ (isSInt32 «%result₃₇») ∧ («%result₃₇» = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `down`. If the proof fails, write one by hand. -/
theorem down₃₆_body : down₃₆_fn.BodyOk loopContracts [down₃₆_fn, twice₂₇_fn, count₁₄_fn] := by
  intro va μ ⟨n₂₉, hva, hpre⟩
  subst hva
  simp [down₃₆_fn, twice₂₇_fn, count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `down` meets its contract: every call of `down` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem down₃₆_correct : down₃₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [down₃₆_fn, twice₂₇_fn, count₁₄_fn]) (.cons (.cons (.cons .nil count₁₄_body) twice₂₇_body) down₃₆_body) (by simp)

/-- `let tens n = ...`, with its contract. -/
def tens₅₄_fn : RecFun where
  name := ⟨54, "tens"⟩
  recursive := false
  x := ⟨38, "n"⟩
  body := (.letin ⟨39, "s"⟩ (.int 0) (.letin ⟨42, "%start"⟩ (.int 0) (.letin ⟨43, "%end"⟩ (.var ⟨38, "n"⟩) (.letrec ⟨44, "%loop"⟩ ⟨45, "i"⟩ (.lam ⟨46, "s"⟩ (.ite (.binop .lt (.var ⟨45, "i"⟩) (.var ⟨43, "%end"⟩)) (.letin ⟨47, "%start"⟩ (.int 0) (.letin ⟨48, "%end"⟩ (.int 10) (.letrec ⟨49, "%loop"⟩ ⟨50, "j"⟩ (.lam ⟨51, "s"⟩ (.ite (.binop .lt (.var ⟨50, "j"⟩) (.var ⟨48, "%end"⟩)) (.letin ⟨53, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨51, "s"⟩) (.int 1)) (.letin ⟨52, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨49, "%loop"⟩) (.binop .add (.var ⟨50, "j"⟩) (.int 1))) (.var ⟨53, "s"⟩))) (.app (.app (.var ⟨44, "%loop"⟩) (.binop .add (.var ⟨45, "i"⟩) (.int 1))) (.var ⟨51, "s"⟩)))) (.app (.app (.var ⟨49, "%loop"⟩) (.var ⟨47, "%start"⟩)) (.var ⟨46, "s"⟩))))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨40, "s"⟩ (.var ⟨46, "s"⟩) (.var ⟨40, "s"⟩))))) (.app (.app (.var ⟨44, "%loop"⟩) (.var ⟨42, "%start"⟩)) (.var ⟨39, "s"⟩))))))
  ρ := [(⟨36, "down"⟩, down₃₆_fn.clos), (⟨27, "twice"⟩, twice₂₇_fn.clos), (⟨14, "count"⟩, count₁₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₈ : Int), arg0 = .int n₃₈ ∧ (isSInt32 n₃₈) ∧ ((0 ≤ n₃₈) ∧ (n₃₈ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₈ : Int) («%result₅₅» : Int), arg0 = .int n₃₈ ∧ res = .int «%result₅₅» ∧ (isSInt32 «%result₅₅») ∧ («%result₅₅» = (10 * n₃₈))
      | _, _, _, _ => False }

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₅₄_body : tens₅₄_fn.BodyOk loopContracts [tens₅₄_fn, down₃₆_fn, twice₂₇_fn, count₁₄_fn] := by
  intro va μ ⟨n₃₈, hva, hpre⟩
  subst hva
  simp [tens₅₄_fn, down₃₆_fn, twice₂₇_fn, count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₅₄_correct : tens₅₄_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₅₄_fn, down₃₆_fn, twice₂₇_fn, count₁₄_fn]) (.cons (.cons (.cons (.cons .nil count₁₄_body) twice₂₇_body) down₃₆_body) tens₅₄_body) (by simp)

/-- `let steps n = ...`, without a contract: it gets the empty contract. Its proof
    says that `steps` doesn't fail on integers. -/
def steps₆₄_fn : RecFun where
  name := ⟨64, "steps"⟩
  recursive := false
  x := ⟨56, "n"⟩
  body := (.letin ⟨57, "i"⟩ (.int 0) (.letrec ⟨60, "%loop"⟩ ⟨61, "i"⟩ (.ite (.ite (.binop .lt (.var ⟨61, "i"⟩) (.var ⟨56, "n"⟩)) (.binop .lt (.var ⟨61, "i"⟩) (.int 100)) (.bool false)) (.letin ⟨63, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨61, "i"⟩) (.int 1)) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨60, "%loop"⟩) (.var ⟨63, "i"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨58, "i"⟩ (.var ⟨61, "i"⟩) (.var ⟨58, "i"⟩)))) (.app (.var ⟨60, "%loop"⟩) (.var ⟨57, "i"⟩))))
  ρ := [(⟨54, "tens"⟩, tens₅₄_fn.clos), (⟨36, "down"⟩, down₃₆_fn.clos), (⟨27, "twice"⟩, twice₂₇_fn.clos), (⟨14, "count"⟩, count₁₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₅₆ : Int), arg0 = .int n₅₆ ∧ (isSInt32 n₅₆)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅₆ : Int) (result₅ : Int), arg0 = .int n₅₆ ∧ res = .int result₅ ∧ (isSInt32 result₅)
      | _, _, _, _ => False }

/-- The proof obligation of `steps`. If the proof fails, write one by hand. -/
theorem steps₆₄_body : steps₆₄_fn.BodyOk loopContracts [steps₆₄_fn, tens₅₄_fn, down₃₆_fn, twice₂₇_fn, count₁₄_fn] := by
  intro va μ ⟨n₅₆, hva, hpre⟩
  subst hva
  simp [steps₆₄_fn, tens₅₄_fn, down₃₆_fn, twice₂₇_fn, count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `steps` meets its contract: every call of `steps` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem steps₆₄_correct : steps₆₄_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [steps₆₄_fn, tens₅₄_fn, down₃₆_fn, twice₂₇_fn, count₁₄_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₁₄_body) twice₂₇_body) down₃₆_body) tens₅₄_body) steps₆₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (steps 7) in (let s = 0 in (let %start = 0 in (let %end = 5 in (let rec %loop k = (fun s -> (if (k < %end) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop (k + 1)) s)) else (let %call = () in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))) in ((%loop %start) s))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [steps₆₄_fn, tens₅₄_fn, down₃₆_fn, twice₂₇_fn, count₁₄_fn] (.letin ⟨65, "_"⟩ (.app (.var ⟨64, "steps"⟩) (.int 7)) (.letin ⟨66, "s"⟩ (.int 0) (.letin ⟨73, "%start"⟩ (.int 0) (.letin ⟨74, "%end"⟩ (.int 5) (.letrec ⟨75, "%loop"⟩ ⟨76, "k"⟩ (.lam ⟨77, "s"⟩ (.ite (.binop .lt (.var ⟨76, "k"⟩) (.var ⟨74, "%end"⟩)) (.letin ⟨79, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨77, "s"⟩) (.int 3)) (.letin ⟨78, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨75, "%loop"⟩) (.binop .add (.var ⟨76, "k"⟩) (.int 1))) (.var ⟨79, "s"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨67, "s"⟩ (.var ⟨77, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨14, "count"⟩) (.int 3)) (.app (.var ⟨27, "twice"⟩) (.int 4))) (.letin ⟨68, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨36, "down"⟩) (.int 5))) (.letin ⟨69, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨54, "tens"⟩) (.int 2))) (.letin ⟨70, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨67, "s"⟩)) (.letin ⟨71, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))) (.app (.app (.var ⟨75, "%loop"⟩) (.var ⟨73, "%start"⟩)) (.var ⟨66, "s"⟩))))))) (fun _ _ => True) [(⟨64, "steps"⟩, steps₆₄_fn.clos), (⟨54, "tens"⟩, tens₅₄_fn.clos), (⟨36, "down"⟩, down₃₆_fn.clos), (⟨27, "twice"⟩, twice₂₇_fn.clos), (⟨14, "count"⟩, count₁₄_fn.clos)] μ := by
  simp [steps₆₄_fn, tens₅₄_fn, down₃₆_fn, twice₂₇_fn, count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let _ = (steps 7) in (let s = 0 in (let %start = 0 in (let %end = 5 in (let rec %loop k = (fun s -> (if (k < %end) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop (k + 1)) s)) else (let %call = () in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))) in ((%loop %start) s))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨65, "_"⟩ (.app (.var ⟨64, "steps"⟩) (.int 7)) (.letin ⟨66, "s"⟩ (.int 0) (.letin ⟨73, "%start"⟩ (.int 0) (.letin ⟨74, "%end"⟩ (.int 5) (.letrec ⟨75, "%loop"⟩ ⟨76, "k"⟩ (.lam ⟨77, "s"⟩ (.ite (.binop .lt (.var ⟨76, "k"⟩) (.var ⟨74, "%end"⟩)) (.letin ⟨79, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨77, "s"⟩) (.int 3)) (.letin ⟨78, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨75, "%loop"⟩) (.binop .add (.var ⟨76, "k"⟩) (.int 1))) (.var ⟨79, "s"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨67, "s"⟩ (.var ⟨77, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨14, "count"⟩) (.int 3)) (.app (.var ⟨27, "twice"⟩) (.int 4))) (.letin ⟨68, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨36, "down"⟩) (.int 5))) (.letin ⟨69, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨54, "tens"⟩) (.int 2))) (.letin ⟨70, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨67, "s"⟩)) (.letin ⟨71, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))) (.app (.app (.var ⟨75, "%loop"⟩) (.var ⟨73, "%start"⟩)) (.var ⟨66, "s"⟩))))))) (fun _ _ => True) [(⟨64, "steps"⟩, steps₆₄_fn.clos), (⟨54, "tens"⟩, tens₅₄_fn.clos), (⟨36, "down"⟩, down₃₆_fn.clos), (⟨27, "twice"⟩, twice₂₇_fn.clos), (⟨14, "count"⟩, count₁₄_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [steps₆₄_fn, tens₅₄_fn, down₃₆_fn, twice₂₇_fn, count₁₄_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₁₄_body) twice₂₇_body) down₃₆_body) tens₅₄_body) steps₆₄_body) (top1_wp μ)
