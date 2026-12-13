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
      post := fun _ _ res _ => ∃ (n₆ : Int) (result₁₅ : Int), ρ.lookup ⟨6, "n"⟩ = some (.int n₆) ∧ res = .int result₁₅ ∧ (isSInt32 result₁₅) ∧ (result₁₅ = n₆) }
  | 22 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₂₃ : Int) (s₂₄ : Int) (n₁₆ : Int), arg0 = .int i₂₃ ∧ arg1 = .int s₂₄ ∧ ρ.lookup ⟨16, "n"⟩ = some (.int n₁₆) ∧ (isSInt32 n₁₆) ∧ ((0 ≤ n₁₆) ∧ (n₁₆ ≤ 1000)) ∧ (isSInt32 i₂₃) ∧ (isSInt32 s₂₄) ∧ ((0 ≤ i₂₃) ∧ (i₂₃ ≤ n₁₆)) ∧ (s₂₄ = (2 * i₂₃))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₆ : Int) (result₃₀ : Int), ρ.lookup ⟨16, "n"⟩ = some (.int n₁₆) ∧ res = .int result₃₀ ∧ (isSInt32 result₃₀) ∧ (result₃₀ = (2 * n₁₆)) }
  | 34 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (n₃₅ : Int) (n₃₁ : Int), arg0 = .int n₃₅ ∧ ρ.lookup ⟨31, "n"⟩ = some (.int n₃₁) ∧ (isSInt32 n₃₁) ∧ ((0 ≤ n₃₁) ∧ (n₃₁ ≤ 1000)) ∧ (isSInt32 n₃₅) ∧ ((0 ≤ n₃₅) ∧ (n₃₅ ≤ 1000))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₃₉ : Int), res = .int result₃₉ ∧ (isSInt32 result₃₉) ∧ (result₃₉ = 0) }
  | 46 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₄₇ : Int) (s₄₈ : Int) (n₄₀ : Int), arg0 = .int i₄₇ ∧ arg1 = .int s₄₈ ∧ ρ.lookup ⟨40, "n"⟩ = some (.int n₄₀) ∧ (isSInt32 n₄₀) ∧ ((0 ≤ n₄₀) ∧ (n₄₀ ≤ 100)) ∧ (isSInt32 i₄₇) ∧ (isSInt32 s₄₈) ∧ ((0 ≤ i₄₇) ∧ ((i₄₇ ≤ n₄₀) ∧ (s₄₈ = (10 * i₄₇))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₄₀ : Int) (result₆₃ : Int), ρ.lookup ⟨40, "n"⟩ = some (.int n₄₀) ∧ res = .int result₆₃ ∧ (isSInt32 result₆₃) ∧ (result₆₃ = (10 * n₄₀)) }
  | 55 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (j₅₆ : Int) (s₅₇ : Int) (n₄₀ : Int) (i₄₇ : Int), arg0 = .int j₅₆ ∧ arg1 = .int s₅₇ ∧ ρ.lookup ⟨40, "n"⟩ = some (.int n₄₀) ∧ ρ.lookup ⟨47, "i"⟩ = some (.int i₄₇) ∧ (isSInt32 n₄₀) ∧ ((0 ≤ n₄₀) ∧ (n₄₀ ≤ 100)) ∧ (isSInt32 j₅₆) ∧ (isSInt32 s₅₇) ∧ ((0 ≤ j₅₆) ∧ ((j₅₆ ≤ 10) ∧ ((0 ≤ i₄₇) ∧ ((i₄₇ < n₄₀) ∧ (s₅₇ = ((10 * i₄₇) + j₅₆))))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₄₀ : Int) (result₆₃ : Int), ρ.lookup ⟨40, "n"⟩ = some (.int n₄₀) ∧ res = .int result₆₃ ∧ (isSInt32 result₆₃) ∧ (result₆₃ = (10 * n₄₀)) }
  | 68 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₆₉ : Int) (n₆₄ : Int), arg0 = .int i₆₉ ∧ ρ.lookup ⟨64, "n"⟩ = some (.int n₆₄) ∧ (isSInt32 n₆₄) ∧ (isSInt32 i₆₉) ∧ ((0 ≤ i₆₉) ∧ (i₆₉ ≤ 100))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₅ : Int), res = .int result₅ ∧ (isSInt32 result₅) }
  | 83 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (k₈₄ : Int) (s₈₅ : Int), arg0 = .int k₈₄ ∧ arg1 = .int s₈₅ ∧ (isSInt32 k₈₄) ∧ (isSInt32 s₈₅) ∧ ((0 ≤ k₈₄) ∧ ((k₈₄ ≤ 5) ∧ (s₈₅ = (3 * k₈₄))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₅ : Int), res = .int result₅ ∧ (isSInt32 result₅) }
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
      | [arg0], _, res, _ => ∃ (n₆ : Int) (result₁₅ : Int), arg0 = .int n₆ ∧ res = .int result₁₅ ∧ (isSInt32 result₁₅) ∧ (result₁₅ = n₆)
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
def twice₂₉_fn : RecFun where
  name := ⟨29, "twice"⟩
  recursive := false
  x := ⟨16, "n"⟩
  body := (.letin ⟨17, "s"⟩ (.int 0) (.letin ⟨18, "i"⟩ (.int 0) (.letrec ⟨22, "%loop"⟩ ⟨23, "i"⟩ (.lam ⟨24, "s"⟩ (.ite (.binop .lt (.var ⟨23, "i"⟩) (.var ⟨16, "n"⟩)) (.letin ⟨26, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨24, "s"⟩) (.int 2)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨28, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨23, "i"⟩) (.int 1)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨22, "%loop"⟩) (.var ⟨28, "i"⟩)) (.var ⟨26, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨19, "i"⟩ (.var ⟨23, "i"⟩) (.letin ⟨20, "s"⟩ (.var ⟨24, "s"⟩) (.var ⟨20, "s"⟩)))))) (.app (.app (.var ⟨22, "%loop"⟩) (.var ⟨18, "i"⟩)) (.var ⟨17, "s"⟩)))))
  ρ := [(⟨14, "count"⟩, count₁₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₆ : Int), arg0 = .int n₁₆ ∧ (isSInt32 n₁₆) ∧ ((0 ≤ n₁₆) ∧ (n₁₆ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₆ : Int) (result₃₀ : Int), arg0 = .int n₁₆ ∧ res = .int result₃₀ ∧ (isSInt32 result₃₀) ∧ (result₃₀ = (2 * n₁₆))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₉_body : twice₂₉_fn.BodyOk loopContracts [twice₂₉_fn, count₁₄_fn] := by
  intro va μ ⟨n₁₆, hva, hpre⟩
  subst hva
  simp [twice₂₉_fn, count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₉_correct : twice₂₉_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₉_fn, count₁₄_fn]) (.cons (.cons .nil count₁₄_body) twice₂₉_body) (by simp)

/-- `let down n = ...`, with its contract. -/
def down₃₈_fn : RecFun where
  name := ⟨38, "down"⟩
  recursive := false
  x := ⟨31, "n"⟩
  body := (.letrec ⟨34, "%loop"⟩ ⟨35, "n"⟩ (.ite (.binop .gt (.var ⟨35, "n"⟩) (.int 0)) (.letin ⟨37, "n"⟩ (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨35, "n"⟩) (.int 1)) (.letin ⟨36, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨34, "%loop"⟩) (.var ⟨37, "n"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨32, "n"⟩ (.var ⟨35, "n"⟩) (.var ⟨32, "n"⟩)))) (.app (.var ⟨34, "%loop"⟩) (.var ⟨31, "n"⟩)))
  ρ := [(⟨29, "twice"⟩, twice₂₉_fn.clos), (⟨14, "count"⟩, count₁₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₁ : Int), arg0 = .int n₃₁ ∧ (isSInt32 n₃₁) ∧ ((0 ≤ n₃₁) ∧ (n₃₁ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₁ : Int) (result₃₉ : Int), arg0 = .int n₃₁ ∧ res = .int result₃₉ ∧ (isSInt32 result₃₉) ∧ (result₃₉ = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `down`. If the proof fails, write one by hand. -/
theorem down₃₈_body : down₃₈_fn.BodyOk loopContracts [down₃₈_fn, twice₂₉_fn, count₁₄_fn] := by
  intro va μ ⟨n₃₁, hva, hpre⟩
  subst hva
  simp [down₃₈_fn, twice₂₉_fn, count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `down` meets its contract: every call of `down` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem down₃₈_correct : down₃₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [down₃₈_fn, twice₂₉_fn, count₁₄_fn]) (.cons (.cons (.cons .nil count₁₄_body) twice₂₉_body) down₃₈_body) (by simp)

/-- `let tens n = ...`, with its contract. -/
def tens₆₂_fn : RecFun where
  name := ⟨62, "tens"⟩
  recursive := false
  x := ⟨40, "n"⟩
  body := (.letin ⟨41, "s"⟩ (.int 0) (.letin ⟨42, "i"⟩ (.int 0) (.letrec ⟨46, "%loop"⟩ ⟨47, "i"⟩ (.lam ⟨48, "s"⟩ (.ite (.binop .lt (.var ⟨47, "i"⟩) (.var ⟨40, "n"⟩)) (.letin ⟨49, "j"⟩ (.int 0) (.letrec ⟨55, "%loop"⟩ ⟨56, "j"⟩ (.lam ⟨57, "s"⟩ (.ite (.binop .lt (.var ⟨56, "j"⟩) (.int 10)) (.letin ⟨59, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨57, "s"⟩) (.int 1)) (.letin ⟨58, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨61, "j"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨56, "j"⟩) (.int 1)) (.letin ⟨60, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨55, "%loop"⟩) (.var ⟨61, "j"⟩)) (.var ⟨59, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨50, "j"⟩ (.var ⟨56, "j"⟩) (.letin ⟨51, "s"⟩ (.var ⟨57, "s"⟩) (.letin ⟨53, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨47, "i"⟩) (.int 1)) (.letin ⟨52, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨46, "%loop"⟩) (.var ⟨53, "i"⟩)) (.var ⟨51, "s"⟩)))))))) (.app (.app (.var ⟨55, "%loop"⟩) (.var ⟨49, "j"⟩)) (.var ⟨48, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨43, "i"⟩ (.var ⟨47, "i"⟩) (.letin ⟨44, "s"⟩ (.var ⟨48, "s"⟩) (.var ⟨44, "s"⟩)))))) (.app (.app (.var ⟨46, "%loop"⟩) (.var ⟨42, "i"⟩)) (.var ⟨41, "s"⟩)))))
  ρ := [(⟨38, "down"⟩, down₃₈_fn.clos), (⟨29, "twice"⟩, twice₂₉_fn.clos), (⟨14, "count"⟩, count₁₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₄₀ : Int), arg0 = .int n₄₀ ∧ (isSInt32 n₄₀) ∧ ((0 ≤ n₄₀) ∧ (n₄₀ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₄₀ : Int) (result₆₃ : Int), arg0 = .int n₄₀ ∧ res = .int result₆₃ ∧ (isSInt32 result₆₃) ∧ (result₆₃ = (10 * n₄₀))
      | _, _, _, _ => False }

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₆₂_body : tens₆₂_fn.BodyOk loopContracts [tens₆₂_fn, down₃₈_fn, twice₂₉_fn, count₁₄_fn] := by
  intro va μ ⟨n₄₀, hva, hpre⟩
  subst hva
  simp [tens₆₂_fn, down₃₈_fn, twice₂₉_fn, count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₆₂_correct : tens₆₂_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₆₂_fn, down₃₈_fn, twice₂₉_fn, count₁₄_fn]) (.cons (.cons (.cons (.cons .nil count₁₄_body) twice₂₉_body) down₃₈_body) tens₆₂_body) (by simp)

/-- `let steps n = ...`, without a contract: it gets the empty contract. Its proof
    says that `steps` doesn't fail on integers. -/
def steps₇₂_fn : RecFun where
  name := ⟨72, "steps"⟩
  recursive := false
  x := ⟨64, "n"⟩
  body := (.letin ⟨65, "i"⟩ (.int 0) (.letrec ⟨68, "%loop"⟩ ⟨69, "i"⟩ (.ite (.ite (.binop .lt (.var ⟨69, "i"⟩) (.var ⟨64, "n"⟩)) (.binop .lt (.var ⟨69, "i"⟩) (.int 100)) (.bool false)) (.letin ⟨71, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨69, "i"⟩) (.int 1)) (.letin ⟨70, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨68, "%loop"⟩) (.var ⟨71, "i"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨66, "i"⟩ (.var ⟨69, "i"⟩) (.var ⟨66, "i"⟩)))) (.app (.var ⟨68, "%loop"⟩) (.var ⟨65, "i"⟩))))
  ρ := [(⟨62, "tens"⟩, tens₆₂_fn.clos), (⟨38, "down"⟩, down₃₈_fn.clos), (⟨29, "twice"⟩, twice₂₉_fn.clos), (⟨14, "count"⟩, count₁₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₆₄ : Int), arg0 = .int n₆₄ ∧ (isSInt32 n₆₄)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₆₄ : Int) (result₅ : Int), arg0 = .int n₆₄ ∧ res = .int result₅ ∧ (isSInt32 result₅)
      | _, _, _, _ => False }

/-- The proof obligation of `steps`. If the proof fails, write one by hand. -/
theorem steps₇₂_body : steps₇₂_fn.BodyOk loopContracts [steps₇₂_fn, tens₆₂_fn, down₃₈_fn, twice₂₉_fn, count₁₄_fn] := by
  intro va μ ⟨n₆₄, hva, hpre⟩
  subst hva
  simp [steps₇₂_fn, tens₆₂_fn, down₃₈_fn, twice₂₉_fn, count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `steps` meets its contract: every call of `steps` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem steps₇₂_correct : steps₇₂_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [steps₇₂_fn, tens₆₂_fn, down₃₈_fn, twice₂₉_fn, count₁₄_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₁₄_body) twice₂₉_body) down₃₈_body) tens₆₂_body) steps₇₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (steps 7) in (let s = 0 in (let k = 0 in (let rec %loop k = (fun s -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop k) s))) else (let %call = () in (let k = k in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop k) s)))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [steps₇₂_fn, tens₆₂_fn, down₃₈_fn, twice₂₉_fn, count₁₄_fn] (.letin ⟨73, "_"⟩ (.app (.var ⟨72, "steps"⟩) (.int 7)) (.letin ⟨74, "s"⟩ (.int 0) (.letin ⟨75, "k"⟩ (.int 0) (.letrec ⟨83, "%loop"⟩ ⟨84, "k"⟩ (.lam ⟨85, "s"⟩ (.ite (.binop .lt (.var ⟨84, "k"⟩) (.int 5)) (.letin ⟨87, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨85, "s"⟩) (.int 3)) (.letin ⟨86, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨89, "k"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨84, "k"⟩) (.int 1)) (.letin ⟨88, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨83, "%loop"⟩) (.var ⟨89, "k"⟩)) (.var ⟨87, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨76, "k"⟩ (.var ⟨84, "k"⟩) (.letin ⟨77, "s"⟩ (.var ⟨85, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨14, "count"⟩) (.int 3)) (.app (.var ⟨29, "twice"⟩) (.int 4))) (.letin ⟨78, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨38, "down"⟩) (.int 5))) (.letin ⟨79, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨62, "tens"⟩) (.int 2))) (.letin ⟨80, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨77, "s"⟩)) (.letin ⟨81, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (.app (.app (.var ⟨83, "%loop"⟩) (.var ⟨75, "k"⟩)) (.var ⟨74, "s"⟩)))))) (fun _ _ => True) [(⟨72, "steps"⟩, steps₇₂_fn.clos), (⟨62, "tens"⟩, tens₆₂_fn.clos), (⟨38, "down"⟩, down₃₈_fn.clos), (⟨29, "twice"⟩, twice₂₉_fn.clos), (⟨14, "count"⟩, count₁₄_fn.clos)] μ := by
  simp [steps₇₂_fn, tens₆₂_fn, down₃₈_fn, twice₂₉_fn, count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let _ = (steps 7) in (let s = 0 in (let k = 0 in (let rec %loop k = (fun s -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop k) s))) else (let %call = () in (let k = k in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop k) s)))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨73, "_"⟩ (.app (.var ⟨72, "steps"⟩) (.int 7)) (.letin ⟨74, "s"⟩ (.int 0) (.letin ⟨75, "k"⟩ (.int 0) (.letrec ⟨83, "%loop"⟩ ⟨84, "k"⟩ (.lam ⟨85, "s"⟩ (.ite (.binop .lt (.var ⟨84, "k"⟩) (.int 5)) (.letin ⟨87, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨85, "s"⟩) (.int 3)) (.letin ⟨86, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨89, "k"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨84, "k"⟩) (.int 1)) (.letin ⟨88, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨83, "%loop"⟩) (.var ⟨89, "k"⟩)) (.var ⟨87, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨76, "k"⟩ (.var ⟨84, "k"⟩) (.letin ⟨77, "s"⟩ (.var ⟨85, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨14, "count"⟩) (.int 3)) (.app (.var ⟨29, "twice"⟩) (.int 4))) (.letin ⟨78, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨38, "down"⟩) (.int 5))) (.letin ⟨79, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨62, "tens"⟩) (.int 2))) (.letin ⟨80, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨77, "s"⟩)) (.letin ⟨81, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (.app (.app (.var ⟨83, "%loop"⟩) (.var ⟨75, "k"⟩)) (.var ⟨74, "s"⟩)))))) (fun _ _ => True) [(⟨72, "steps"⟩, steps₇₂_fn.clos), (⟨62, "tens"⟩, tens₆₂_fn.clos), (⟨38, "down"⟩, down₃₈_fn.clos), (⟨29, "twice"⟩, twice₂₉_fn.clos), (⟨14, "count"⟩, count₁₄_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [steps₇₂_fn, tens₆₂_fn, down₃₈_fn, twice₂₉_fn, count₁₄_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₁₄_body) twice₂₉_body) down₃₈_body) tens₆₂_body) steps₇₂_body) (top1_wp μ)
