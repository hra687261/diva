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
      post := fun _ _ res _ => ∃ (n₈ : Int) (result₁₇ : Int), ρ.lookup ⟨8, "n"⟩ = some (.int n₈) ∧ res = .int result₁₇ ∧ (isSInt32 result₁₇) ∧ (result₁₇ = n₈) }
  | 24 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₂₅ : Int) (s₂₆ : Int) (n₁₈ : Int), arg0 = .int i₂₅ ∧ arg1 = .int s₂₆ ∧ ρ.lookup ⟨18, "n"⟩ = some (.int n₁₈) ∧ (isSInt32 n₁₈) ∧ ((0 ≤ n₁₈) ∧ (n₁₈ ≤ 1000)) ∧ (isSInt32 i₂₅) ∧ (isSInt32 s₂₆) ∧ ((0 ≤ i₂₅) ∧ (i₂₅ ≤ n₁₈)) ∧ (s₂₆ = (2 * i₂₅))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₈ : Int) (result₃₂ : Int), ρ.lookup ⟨18, "n"⟩ = some (.int n₁₈) ∧ res = .int result₃₂ ∧ (isSInt32 result₃₂) ∧ (result₃₂ = (2 * n₁₈)) }
  | 36 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (n₃₇ : Int) (n₃₃ : Int), arg0 = .int n₃₇ ∧ ρ.lookup ⟨33, "n"⟩ = some (.int n₃₃) ∧ (isSInt32 n₃₃) ∧ ((0 ≤ n₃₃) ∧ (n₃₃ ≤ 1000)) ∧ (isSInt32 n₃₇) ∧ ((0 ≤ n₃₇) ∧ (n₃₇ ≤ 1000))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₄₁ : Int), res = .int result₄₁ ∧ (isSInt32 result₄₁) ∧ (result₄₁ = 0) }
  | 48 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₄₉ : Int) (s₅₀ : Int) (n₄₂ : Int), arg0 = .int i₄₉ ∧ arg1 = .int s₅₀ ∧ ρ.lookup ⟨42, "n"⟩ = some (.int n₄₂) ∧ (isSInt32 n₄₂) ∧ ((0 ≤ n₄₂) ∧ (n₄₂ ≤ 100)) ∧ (isSInt32 i₄₉) ∧ (isSInt32 s₅₀) ∧ ((0 ≤ i₄₉) ∧ ((i₄₉ ≤ n₄₂) ∧ (s₅₀ = (10 * i₄₉))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₄₂ : Int) (result₆₅ : Int), ρ.lookup ⟨42, "n"⟩ = some (.int n₄₂) ∧ res = .int result₆₅ ∧ (isSInt32 result₆₅) ∧ (result₆₅ = (10 * n₄₂)) }
  | 57 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (j₅₈ : Int) (s₅₉ : Int) (n₄₂ : Int) (i₄₉ : Int), arg0 = .int j₅₈ ∧ arg1 = .int s₅₉ ∧ ρ.lookup ⟨42, "n"⟩ = some (.int n₄₂) ∧ ρ.lookup ⟨49, "i"⟩ = some (.int i₄₉) ∧ (isSInt32 n₄₂) ∧ ((0 ≤ n₄₂) ∧ (n₄₂ ≤ 100)) ∧ (isSInt32 j₅₈) ∧ (isSInt32 s₅₉) ∧ ((0 ≤ j₅₈) ∧ ((j₅₈ ≤ 10) ∧ ((0 ≤ i₄₉) ∧ ((i₄₉ < n₄₂) ∧ (s₅₉ = ((10 * i₄₉) + j₅₈))))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₄₂ : Int) (result₆₅ : Int), ρ.lookup ⟨42, "n"⟩ = some (.int n₄₂) ∧ res = .int result₆₅ ∧ (isSInt32 result₆₅) ∧ (result₆₅ = (10 * n₄₂)) }
  | 70 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₇₁ : Int) (n₆₆ : Int), arg0 = .int i₇₁ ∧ ρ.lookup ⟨66, "n"⟩ = some (.int n₆₆) ∧ (isSInt32 n₆₆) ∧ (isSInt32 i₇₁) ∧ ((0 ≤ i₇₁) ∧ (i₇₁ ≤ 100))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₅ : Int), res = .int result₅ ∧ (isSInt32 result₅) }
  | 85 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (k₈₆ : Int) (s₈₇ : Int), arg0 = .int k₈₆ ∧ arg1 = .int s₈₇ ∧ (isSInt32 k₈₆) ∧ (isSInt32 s₈₇) ∧ ((0 ≤ k₈₆) ∧ ((k₈₆ ≤ 5) ∧ (s₈₇ = (3 * k₈₆))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₅ : Int), res = .int result₅ ∧ (isSInt32 result₅) }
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
      | [arg0], _, res, _ => ∃ (n₈ : Int) (result₁₇ : Int), arg0 = .int n₈ ∧ res = .int result₁₇ ∧ (isSInt32 result₁₇) ∧ (result₁₇ = n₈)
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
def twice₃₁_fn : RecFun where
  name := ⟨31, "twice"⟩
  recursive := false
  x := ⟨18, "n"⟩
  body := (.letin ⟨19, "s"⟩ (.int 0) (.letin ⟨20, "i"⟩ (.int 0) (.letrec ⟨24, "%loop"⟩ ⟨25, "i"⟩ (.lam ⟨26, "s"⟩ (.ite (.binop .lt (.var ⟨25, "i"⟩) (.var ⟨18, "n"⟩)) (.letin ⟨28, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨26, "s"⟩) (.int 2)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨30, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨25, "i"⟩) (.int 1)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨24, "%loop"⟩) (.var ⟨30, "i"⟩)) (.var ⟨28, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨21, "i"⟩ (.var ⟨25, "i"⟩) (.letin ⟨22, "s"⟩ (.var ⟨26, "s"⟩) (.var ⟨22, "s"⟩)))))) (.app (.app (.var ⟨24, "%loop"⟩) (.var ⟨20, "i"⟩)) (.var ⟨19, "s"⟩)))))
  ρ := [(⟨16, "count"⟩, count₁₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₈ : Int), arg0 = .int n₁₈ ∧ (isSInt32 n₁₈) ∧ ((0 ≤ n₁₈) ∧ (n₁₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₈ : Int) (result₃₂ : Int), arg0 = .int n₁₈ ∧ res = .int result₃₂ ∧ (isSInt32 result₃₂) ∧ (result₃₂ = (2 * n₁₈))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₃₁_body : twice₃₁_fn.BodyOk loopContracts [twice₃₁_fn, count₁₆_fn] := by
  intro va μ ⟨n₁₈, hva, hpre⟩
  subst hva
  simp [twice₃₁_fn, count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₃₁_correct : twice₃₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₃₁_fn, count₁₆_fn]) (.cons (.cons .nil count₁₆_body) twice₃₁_body) (by simp)

/-- `let down n = ...`, with its contract. -/
def down₄₀_fn : RecFun where
  name := ⟨40, "down"⟩
  recursive := false
  x := ⟨33, "n"⟩
  body := (.letrec ⟨36, "%loop"⟩ ⟨37, "n"⟩ (.ite (.binop .gt (.var ⟨37, "n"⟩) (.int 0)) (.letin ⟨39, "n"⟩ (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨37, "n"⟩) (.int 1)) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨36, "%loop"⟩) (.var ⟨39, "n"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨34, "n"⟩ (.var ⟨37, "n"⟩) (.var ⟨34, "n"⟩)))) (.app (.var ⟨36, "%loop"⟩) (.var ⟨33, "n"⟩)))
  ρ := [(⟨31, "twice"⟩, twice₃₁_fn.clos), (⟨16, "count"⟩, count₁₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₃ : Int), arg0 = .int n₃₃ ∧ (isSInt32 n₃₃) ∧ ((0 ≤ n₃₃) ∧ (n₃₃ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₃ : Int) (result₄₁ : Int), arg0 = .int n₃₃ ∧ res = .int result₄₁ ∧ (isSInt32 result₄₁) ∧ (result₄₁ = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `down`. If the proof fails, write one by hand. -/
theorem down₄₀_body : down₄₀_fn.BodyOk loopContracts [down₄₀_fn, twice₃₁_fn, count₁₆_fn] := by
  intro va μ ⟨n₃₃, hva, hpre⟩
  subst hva
  simp [down₄₀_fn, twice₃₁_fn, count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `down` meets its contract: every call of `down` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem down₄₀_correct : down₄₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [down₄₀_fn, twice₃₁_fn, count₁₆_fn]) (.cons (.cons (.cons .nil count₁₆_body) twice₃₁_body) down₄₀_body) (by simp)

/-- `let tens n = ...`, with its contract. -/
def tens₆₄_fn : RecFun where
  name := ⟨64, "tens"⟩
  recursive := false
  x := ⟨42, "n"⟩
  body := (.letin ⟨43, "s"⟩ (.int 0) (.letin ⟨44, "i"⟩ (.int 0) (.letrec ⟨48, "%loop"⟩ ⟨49, "i"⟩ (.lam ⟨50, "s"⟩ (.ite (.binop .lt (.var ⟨49, "i"⟩) (.var ⟨42, "n"⟩)) (.letin ⟨51, "j"⟩ (.int 0) (.letrec ⟨57, "%loop"⟩ ⟨58, "j"⟩ (.lam ⟨59, "s"⟩ (.ite (.binop .lt (.var ⟨58, "j"⟩) (.int 10)) (.letin ⟨61, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨59, "s"⟩) (.int 1)) (.letin ⟨60, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨63, "j"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨58, "j"⟩) (.int 1)) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨57, "%loop"⟩) (.var ⟨63, "j"⟩)) (.var ⟨61, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨52, "j"⟩ (.var ⟨58, "j"⟩) (.letin ⟨53, "s"⟩ (.var ⟨59, "s"⟩) (.letin ⟨55, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨49, "i"⟩) (.int 1)) (.letin ⟨54, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨48, "%loop"⟩) (.var ⟨55, "i"⟩)) (.var ⟨53, "s"⟩)))))))) (.app (.app (.var ⟨57, "%loop"⟩) (.var ⟨51, "j"⟩)) (.var ⟨50, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨45, "i"⟩ (.var ⟨49, "i"⟩) (.letin ⟨46, "s"⟩ (.var ⟨50, "s"⟩) (.var ⟨46, "s"⟩)))))) (.app (.app (.var ⟨48, "%loop"⟩) (.var ⟨44, "i"⟩)) (.var ⟨43, "s"⟩)))))
  ρ := [(⟨40, "down"⟩, down₄₀_fn.clos), (⟨31, "twice"⟩, twice₃₁_fn.clos), (⟨16, "count"⟩, count₁₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₄₂ : Int), arg0 = .int n₄₂ ∧ (isSInt32 n₄₂) ∧ ((0 ≤ n₄₂) ∧ (n₄₂ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₄₂ : Int) (result₆₅ : Int), arg0 = .int n₄₂ ∧ res = .int result₆₅ ∧ (isSInt32 result₆₅) ∧ (result₆₅ = (10 * n₄₂))
      | _, _, _, _ => False }

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₆₄_body : tens₆₄_fn.BodyOk loopContracts [tens₆₄_fn, down₄₀_fn, twice₃₁_fn, count₁₆_fn] := by
  intro va μ ⟨n₄₂, hva, hpre⟩
  subst hva
  simp [tens₆₄_fn, down₄₀_fn, twice₃₁_fn, count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₆₄_correct : tens₆₄_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₆₄_fn, down₄₀_fn, twice₃₁_fn, count₁₆_fn]) (.cons (.cons (.cons (.cons .nil count₁₆_body) twice₃₁_body) down₄₀_body) tens₆₄_body) (by simp)

/-- `let steps n = ...`, without a contract: it gets the empty contract. Its proof
    says that `steps` doesn't fail on integers. -/
def steps₇₄_fn : RecFun where
  name := ⟨74, "steps"⟩
  recursive := false
  x := ⟨66, "n"⟩
  body := (.letin ⟨67, "i"⟩ (.int 0) (.letrec ⟨70, "%loop"⟩ ⟨71, "i"⟩ (.ite (.ite (.binop .lt (.var ⟨71, "i"⟩) (.var ⟨66, "n"⟩)) (.binop .lt (.var ⟨71, "i"⟩) (.int 100)) (.bool false)) (.letin ⟨73, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨71, "i"⟩) (.int 1)) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨70, "%loop"⟩) (.var ⟨73, "i"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨68, "i"⟩ (.var ⟨71, "i"⟩) (.var ⟨68, "i"⟩)))) (.app (.var ⟨70, "%loop"⟩) (.var ⟨67, "i"⟩))))
  ρ := [(⟨64, "tens"⟩, tens₆₄_fn.clos), (⟨40, "down"⟩, down₄₀_fn.clos), (⟨31, "twice"⟩, twice₃₁_fn.clos), (⟨16, "count"⟩, count₁₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₆₆ : Int), arg0 = .int n₆₆ ∧ (isSInt32 n₆₆)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₆₆ : Int) (result₅ : Int), arg0 = .int n₆₆ ∧ res = .int result₅ ∧ (isSInt32 result₅)
      | _, _, _, _ => False }

/-- The proof obligation of `steps`. If the proof fails, write one by hand. -/
theorem steps₇₄_body : steps₇₄_fn.BodyOk loopContracts [steps₇₄_fn, tens₆₄_fn, down₄₀_fn, twice₃₁_fn, count₁₆_fn] := by
  intro va μ ⟨n₆₆, hva, hpre⟩
  subst hva
  simp [steps₇₄_fn, tens₆₄_fn, down₄₀_fn, twice₃₁_fn, count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `steps` meets its contract: every call of `steps` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem steps₇₄_correct : steps₇₄_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [steps₇₄_fn, tens₆₄_fn, down₄₀_fn, twice₃₁_fn, count₁₆_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₁₆_body) twice₃₁_body) down₄₀_body) tens₆₄_body) steps₇₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (steps 7) in (let s = 0 in (let k = 0 in (let rec %loop k = (fun s -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop k) s))) else (let %call = () in (let k = k in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop k) s)))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [steps₇₄_fn, tens₆₄_fn, down₄₀_fn, twice₃₁_fn, count₁₆_fn] (.letin ⟨75, "_"⟩ (.app (.var ⟨74, "steps"⟩) (.int 7)) (.letin ⟨76, "s"⟩ (.int 0) (.letin ⟨77, "k"⟩ (.int 0) (.letrec ⟨85, "%loop"⟩ ⟨86, "k"⟩ (.lam ⟨87, "s"⟩ (.ite (.binop .lt (.var ⟨86, "k"⟩) (.int 5)) (.letin ⟨89, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨87, "s"⟩) (.int 3)) (.letin ⟨88, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨91, "k"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨86, "k"⟩) (.int 1)) (.letin ⟨90, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨85, "%loop"⟩) (.var ⟨91, "k"⟩)) (.var ⟨89, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨78, "k"⟩ (.var ⟨86, "k"⟩) (.letin ⟨79, "s"⟩ (.var ⟨87, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨16, "count"⟩) (.int 3)) (.app (.var ⟨31, "twice"⟩) (.int 4))) (.letin ⟨80, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨40, "down"⟩) (.int 5))) (.letin ⟨81, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨64, "tens"⟩) (.int 2))) (.letin ⟨82, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨79, "s"⟩)) (.letin ⟨83, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (.app (.app (.var ⟨85, "%loop"⟩) (.var ⟨77, "k"⟩)) (.var ⟨76, "s"⟩)))))) (fun _ _ => True) [(⟨74, "steps"⟩, steps₇₄_fn.clos), (⟨64, "tens"⟩, tens₆₄_fn.clos), (⟨40, "down"⟩, down₄₀_fn.clos), (⟨31, "twice"⟩, twice₃₁_fn.clos), (⟨16, "count"⟩, count₁₆_fn.clos)] μ := by
  simp [steps₇₄_fn, tens₆₄_fn, down₄₀_fn, twice₃₁_fn, count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let _ = (steps 7) in (let s = 0 in (let k = 0 in (let rec %loop k = (fun s -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop k) s))) else (let %call = () in (let k = k in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop k) s)))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨75, "_"⟩ (.app (.var ⟨74, "steps"⟩) (.int 7)) (.letin ⟨76, "s"⟩ (.int 0) (.letin ⟨77, "k"⟩ (.int 0) (.letrec ⟨85, "%loop"⟩ ⟨86, "k"⟩ (.lam ⟨87, "s"⟩ (.ite (.binop .lt (.var ⟨86, "k"⟩) (.int 5)) (.letin ⟨89, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨87, "s"⟩) (.int 3)) (.letin ⟨88, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨91, "k"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨86, "k"⟩) (.int 1)) (.letin ⟨90, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨85, "%loop"⟩) (.var ⟨91, "k"⟩)) (.var ⟨89, "s"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨78, "k"⟩ (.var ⟨86, "k"⟩) (.letin ⟨79, "s"⟩ (.var ⟨87, "s"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨16, "count"⟩) (.int 3)) (.app (.var ⟨31, "twice"⟩) (.int 4))) (.letin ⟨80, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨40, "down"⟩) (.int 5))) (.letin ⟨81, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨64, "tens"⟩) (.int 2))) (.letin ⟨82, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨79, "s"⟩)) (.letin ⟨83, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (.app (.app (.var ⟨85, "%loop"⟩) (.var ⟨77, "k"⟩)) (.var ⟨76, "s"⟩)))))) (fun _ _ => True) [(⟨74, "steps"⟩, steps₇₄_fn.clos), (⟨64, "tens"⟩, tens₆₄_fn.clos), (⟨40, "down"⟩, down₄₀_fn.clos), (⟨31, "twice"⟩, twice₃₁_fn.clos), (⟨16, "count"⟩, count₁₆_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [steps₇₄_fn, tens₆₄_fn, down₄₀_fn, twice₃₁_fn, count₁₆_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₁₆_body) twice₃₁_body) down₄₀_body) tens₆₄_body) steps₇₄_body) (top1_wp μ)
