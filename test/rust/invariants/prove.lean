import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 4 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₅ : Int) (n₀ : Int), arg0 = .int i₅ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 i₅) ∧ ((0 ≤ i₅) ∧ (i₅ ≤ n₀))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₀ : Int) («%result₉» : Int), ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ res = .int «%result₉» ∧ (isSInt32 «%result₉») ∧ («%result₉» = n₀) }
  | 16 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₁₇ : Int) (s₁₈ : Int) (n₁₀ : Int), arg0 = .int i₁₇ ∧ arg1 = .int s₁₈ ∧ ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 i₁₇) ∧ (isSInt32 s₁₈) ∧ ((0 ≤ i₁₇) ∧ (i₁₇ ≤ n₁₀)) ∧ (s₁₈ = (2 * i₁₇))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₀ : Int) («%result₂₂» : Int), ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ res = .int «%result₂₂» ∧ (isSInt32 «%result₂₂») ∧ («%result₂₂» = (2 * n₁₀)) }
  | 26 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (n₂₇ : Int) (n₂₃ : Int), arg0 = .int n₂₇ ∧ ρ.lookup ⟨23, "n"⟩ = some (.int n₂₃) ∧ (isSInt32 n₂₃) ∧ ((0 ≤ n₂₃) ∧ (n₂₃ ≤ 1000)) ∧ (isSInt32 n₂₇) ∧ ((0 ≤ n₂₇) ∧ (n₂₇ ≤ 1000))
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₃₁» : Int), res = .int «%result₃₁» ∧ (isSInt32 «%result₃₁») ∧ («%result₃₁» = 0) }
  | 38 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₃₉ : Int) (s₄₀ : Int) (n₃₂ : Int), arg0 = .int i₃₉ ∧ arg1 = .int s₄₀ ∧ ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 i₃₉) ∧ (isSInt32 s₄₀) ∧ (((0 ≤ i₃₉) ∧ (i₃₉ ≤ n₃₂)) ∧ (s₄₀ = (10 * i₃₉)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₂ : Int) («%result₄₉» : Int), ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ res = .int «%result₄₉» ∧ (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂)) }
  | 43 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (j₄₄ : Int) (s₄₅ : Int) (n₃₂ : Int) (i₃₉ : Int), arg0 = .int j₄₄ ∧ arg1 = .int s₄₅ ∧ ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ ρ.lookup ⟨39, "i"⟩ = some (.int i₃₉) ∧ (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 j₄₄) ∧ (isSInt32 s₄₅) ∧ (((((0 ≤ j₄₄) ∧ (j₄₄ ≤ 10)) ∧ (0 ≤ i₃₉)) ∧ (i₃₉ < n₃₂)) ∧ (s₄₅ = ((10 * i₃₉) + j₄₄)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₂ : Int) («%result₄₉» : Int), ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ res = .int «%result₄₉» ∧ (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂)) }
  | 54 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₅₅ : Int) (n₅₀ : Int), arg0 = .int i₅₅ ∧ ρ.lookup ⟨50, "n"⟩ = some (.int n₅₀) ∧ (isSInt32 n₅₀) ∧ (isSInt32 i₅₅) ∧ ((0 ≤ i₅₅) ∧ (i₅₅ ≤ 100))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result : Int), res = .int result ∧ (isSInt32 result) }
  | 69 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (k₇₀ : Int) (s₇₁ : Int), arg0 = .int k₇₀ ∧ arg1 = .int s₇₁ ∧ (isSInt32 k₇₀) ∧ (isSInt32 s₇₁) ∧ (((0 ≤ k₇₀) ∧ (k₇₀ ≤ 5)) ∧ (s₇₁ = (3 * k₇₀)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result : Int), res = .int result ∧ True }
  | _ => none

/-- `let count n = ...`, with its contract. -/
def count₈_fn : RecFun where
  name := ⟨8, "count"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "i"⟩ (.int 0) (.letrec ⟨4, "%loop"⟩ ⟨5, "i"⟩ (.ite (.binop .lt (.var ⟨5, "i"⟩) (.var ⟨0, "n"⟩)) (.letin ⟨7, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨5, "i"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨7, "i"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨2, "i"⟩ (.var ⟨5, "i"⟩) (.var ⟨2, "i"⟩)))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨1, "i"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) («%result₉» : Int), arg0 = .int n₀ ∧ res = .int «%result₉» ∧ (isSInt32 «%result₉») ∧ («%result₉» = n₀)
      | _, _, _, _ => False }

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₈_body : count₈_fn.BodyOk loopContracts [count₈_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  simp [count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₈_correct : count₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [count₈_fn]) (.cons .nil count₈_body) (by simp)

/-- `let twice n = ...`, with its contract. -/
def twice₂₁_fn : RecFun where
  name := ⟨21, "twice"⟩
  recursive := false
  x := ⟨10, "n"⟩
  body := (.letin ⟨11, "s"⟩ (.int 0) (.letin ⟨14, "%start"⟩ (.int 0) (.letin ⟨15, "%end"⟩ (.var ⟨10, "n"⟩) (.letrec ⟨16, "%loop"⟩ ⟨17, "i"⟩ (.lam ⟨18, "s"⟩ (.ite (.binop .lt (.var ⟨17, "i"⟩) (.var ⟨15, "%end"⟩)) (.letin ⟨20, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨18, "s"⟩) (.int 2)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨16, "%loop"⟩) (.binop .add (.var ⟨17, "i"⟩) (.int 1))) (.var ⟨20, "s"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨12, "s"⟩ (.var ⟨18, "s"⟩) (.var ⟨12, "s"⟩))))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨14, "%start"⟩)) (.var ⟨11, "s"⟩))))))
  ρ := [(⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₀ : Int), arg0 = .int n₁₀ ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₀ : Int) («%result₂₂» : Int), arg0 = .int n₁₀ ∧ res = .int «%result₂₂» ∧ (isSInt32 «%result₂₂») ∧ («%result₂₂» = (2 * n₁₀))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₁_body : twice₂₁_fn.BodyOk loopContracts [twice₂₁_fn, count₈_fn] := by
  intro va μ ⟨n₁₀, hva, hpre⟩
  subst hva
  simp [twice₂₁_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₁_correct : twice₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₁_fn, count₈_fn]) (.cons (.cons .nil count₈_body) twice₂₁_body) (by simp)

/-- `let down n = ...`, with its contract. -/
def down₃₀_fn : RecFun where
  name := ⟨30, "down"⟩
  recursive := false
  x := ⟨23, "n"⟩
  body := (.letrec ⟨26, "%loop"⟩ ⟨27, "n"⟩ (.ite (.binop .gt (.var ⟨27, "n"⟩) (.int 0)) (.letin ⟨29, "n"⟩ (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨27, "n"⟩) (.int 1)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨26, "%loop"⟩) (.var ⟨29, "n"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨24, "n"⟩ (.var ⟨27, "n"⟩) (.var ⟨24, "n"⟩)))) (.app (.var ⟨26, "%loop"⟩) (.var ⟨23, "n"⟩)))
  ρ := [(⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂₃ : Int), arg0 = .int n₂₃ ∧ (isSInt32 n₂₃) ∧ ((0 ≤ n₂₃) ∧ (n₂₃ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂₃ : Int) («%result₃₁» : Int), arg0 = .int n₂₃ ∧ res = .int «%result₃₁» ∧ (isSInt32 «%result₃₁») ∧ («%result₃₁» = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `down`. If the proof fails, write one by hand. -/
theorem down₃₀_body : down₃₀_fn.BodyOk loopContracts [down₃₀_fn, twice₂₁_fn, count₈_fn] := by
  intro va μ ⟨n₂₃, hva, hpre⟩
  subst hva
  simp [down₃₀_fn, twice₂₁_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `down` meets its contract: every call of `down` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem down₃₀_correct : down₃₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [down₃₀_fn, twice₂₁_fn, count₈_fn]) (.cons (.cons (.cons .nil count₈_body) twice₂₁_body) down₃₀_body) (by simp)

/-- `let tens n = ...`, with its contract. -/
def tens₄₈_fn : RecFun where
  name := ⟨48, "tens"⟩
  recursive := false
  x := ⟨32, "n"⟩
  body := (.letin ⟨33, "s"⟩ (.int 0) (.letin ⟨36, "%start"⟩ (.int 0) (.letin ⟨37, "%end"⟩ (.var ⟨32, "n"⟩) (.letrec ⟨38, "%loop"⟩ ⟨39, "i"⟩ (.lam ⟨40, "s"⟩ (.ite (.binop .lt (.var ⟨39, "i"⟩) (.var ⟨37, "%end"⟩)) (.letin ⟨41, "%start"⟩ (.int 0) (.letin ⟨42, "%end"⟩ (.int 10) (.letrec ⟨43, "%loop"⟩ ⟨44, "j"⟩ (.lam ⟨45, "s"⟩ (.ite (.binop .lt (.var ⟨44, "j"⟩) (.var ⟨42, "%end"⟩)) (.letin ⟨47, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨45, "s"⟩) (.int 1)) (.letin ⟨46, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨43, "%loop"⟩) (.binop .add (.var ⟨44, "j"⟩) (.int 1))) (.var ⟨47, "s"⟩))) (.app (.app (.var ⟨38, "%loop"⟩) (.binop .add (.var ⟨39, "i"⟩) (.int 1))) (.var ⟨45, "s"⟩)))) (.app (.app (.var ⟨43, "%loop"⟩) (.var ⟨41, "%start"⟩)) (.var ⟨40, "s"⟩))))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨34, "s"⟩ (.var ⟨40, "s"⟩) (.var ⟨34, "s"⟩))))) (.app (.app (.var ⟨38, "%loop"⟩) (.var ⟨36, "%start"⟩)) (.var ⟨33, "s"⟩))))))
  ρ := [(⟨30, "down"⟩, down₃₀_fn.clos), (⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₂ : Int), arg0 = .int n₃₂ ∧ (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₂ : Int) («%result₄₉» : Int), arg0 = .int n₃₂ ∧ res = .int «%result₄₉» ∧ (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂))
      | _, _, _, _ => False }

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₄₈_body : tens₄₈_fn.BodyOk loopContracts [tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn] := by
  intro va μ ⟨n₃₂, hva, hpre⟩
  subst hva
  simp [tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₄₈_correct : tens₄₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn]) (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₁_body) down₃₀_body) tens₄₈_body) (by simp)

/-- `let steps n = ...`, without a contract: it gets the empty contract. Its proof
    says that `steps` doesn't fail on integers. -/
def steps₅₈_fn : RecFun where
  name := ⟨58, "steps"⟩
  recursive := false
  x := ⟨50, "n"⟩
  body := (.letin ⟨51, "i"⟩ (.int 0) (.letrec ⟨54, "%loop"⟩ ⟨55, "i"⟩ (.ite (.ite (.binop .lt (.var ⟨55, "i"⟩) (.var ⟨50, "n"⟩)) (.binop .lt (.var ⟨55, "i"⟩) (.int 100)) (.bool false)) (.letin ⟨57, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨55, "i"⟩) (.int 1)) (.letin ⟨56, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨54, "%loop"⟩) (.var ⟨57, "i"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨52, "i"⟩ (.var ⟨55, "i"⟩) (.var ⟨52, "i"⟩)))) (.app (.var ⟨54, "%loop"⟩) (.var ⟨51, "i"⟩))))
  ρ := [(⟨48, "tens"⟩, tens₄₈_fn.clos), (⟨30, "down"⟩, down₃₀_fn.clos), (⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₅₀ : Int), arg0 = .int n₅₀ ∧ (isSInt32 n₅₀)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅₀ : Int) (result : Int), arg0 = .int n₅₀ ∧ res = .int result ∧ (isSInt32 result)
      | _, _, _, _ => False }

/-- The proof obligation of `steps`. If the proof fails, write one by hand. -/
theorem steps₅₈_body : steps₅₈_fn.BodyOk loopContracts [steps₅₈_fn, tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn] := by
  intro va μ ⟨n₅₀, hva, hpre⟩
  subst hva
  simp [steps₅₈_fn, tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `steps` meets its contract: every call of `steps` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem steps₅₈_correct : steps₅₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [steps₅₈_fn, tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₁_body) down₃₀_body) tens₄₈_body) steps₅₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (steps 7) in (let s = 0 in (let %start = 0 in (let %end = 5 in (let rec %loop k = (fun s -> (if (k < %end) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop (k + 1)) s)) else (let %call = () in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))) in ((%loop %start) s))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [steps₅₈_fn, tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn] (.letin ⟨59, "_"⟩ (.app (.var ⟨58, "steps"⟩) (.int 7)) (.letin ⟨60, "s"⟩ (.int 0) (.letin ⟨67, "%start"⟩ (.int 0) (.letin ⟨68, "%end"⟩ (.int 5) (.letrec ⟨69, "%loop"⟩ ⟨70, "k"⟩ (.lam ⟨71, "s"⟩ (.ite (.binop .lt (.var ⟨70, "k"⟩) (.var ⟨68, "%end"⟩)) (.letin ⟨73, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨71, "s"⟩) (.int 3)) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨69, "%loop"⟩) (.binop .add (.var ⟨70, "k"⟩) (.int 1))) (.var ⟨73, "s"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨61, "s"⟩ (.var ⟨71, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨21, "twice"⟩) (.int 4))) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨30, "down"⟩) (.int 5))) (.letin ⟨63, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨48, "tens"⟩) (.int 2))) (.letin ⟨64, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨61, "s"⟩)) (.letin ⟨65, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))) (.app (.app (.var ⟨69, "%loop"⟩) (.var ⟨67, "%start"⟩)) (.var ⟨60, "s"⟩))))))) (fun _ _ => True) [(⟨58, "steps"⟩, steps₅₈_fn.clos), (⟨48, "tens"⟩, tens₄₈_fn.clos), (⟨30, "down"⟩, down₃₀_fn.clos), (⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ := by
  simp [steps₅₈_fn, tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let _ = (steps 7) in (let s = 0 in (let %start = 0 in (let %end = 5 in (let rec %loop k = (fun s -> (if (k < %end) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop (k + 1)) s)) else (let %call = () in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))) in ((%loop %start) s))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨59, "_"⟩ (.app (.var ⟨58, "steps"⟩) (.int 7)) (.letin ⟨60, "s"⟩ (.int 0) (.letin ⟨67, "%start"⟩ (.int 0) (.letin ⟨68, "%end"⟩ (.int 5) (.letrec ⟨69, "%loop"⟩ ⟨70, "k"⟩ (.lam ⟨71, "s"⟩ (.ite (.binop .lt (.var ⟨70, "k"⟩) (.var ⟨68, "%end"⟩)) (.letin ⟨73, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨71, "s"⟩) (.int 3)) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨69, "%loop"⟩) (.binop .add (.var ⟨70, "k"⟩) (.int 1))) (.var ⟨73, "s"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨61, "s"⟩ (.var ⟨71, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨21, "twice"⟩) (.int 4))) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨30, "down"⟩) (.int 5))) (.letin ⟨63, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨48, "tens"⟩) (.int 2))) (.letin ⟨64, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨61, "s"⟩)) (.letin ⟨65, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))) (.app (.app (.var ⟨69, "%loop"⟩) (.var ⟨67, "%start"⟩)) (.var ⟨60, "s"⟩))))))) (fun _ _ => True) [(⟨58, "steps"⟩, steps₅₈_fn.clos), (⟨48, "tens"⟩, tens₄₈_fn.clos), (⟨30, "down"⟩, down₃₀_fn.clos), (⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [steps₅₈_fn, tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₁_body) down₃₀_body) tens₄₈_body) steps₅₈_body) (top1_wp μ)
