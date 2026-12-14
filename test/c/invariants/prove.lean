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
      post := fun _ _ res _ => ∃ (n₀ : Int) (result₉ : Int), ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ res = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ = n₀) }
  | 16 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₁₇ : Int) (s₁₈ : Int) (n₁₀ : Int), arg0 = .int i₁₇ ∧ arg1 = .int s₁₈ ∧ ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 i₁₇) ∧ (isSInt32 s₁₈) ∧ ((0 ≤ i₁₇) ∧ (i₁₇ ≤ n₁₀)) ∧ (s₁₈ = (2 * i₁₇))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₀ : Int) (result₂₄ : Int), ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ res = .int result₂₄ ∧ (isSInt32 result₂₄) ∧ (result₂₄ = (2 * n₁₀)) }
  | 28 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (n₂₉ : Int) (n₂₅ : Int), arg0 = .int n₂₉ ∧ ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 1000)) ∧ (isSInt32 n₂₉) ∧ ((0 ≤ n₂₉) ∧ (n₂₉ ≤ 1000))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₃₃ : Int), res = .int result₃₃ ∧ (isSInt32 result₃₃) ∧ (result₃₃ = 0) }
  | 40 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₄₁ : Int) (s₄₂ : Int) (n₃₄ : Int), arg0 = .int i₄₁ ∧ arg1 = .int s₄₂ ∧ ρ.lookup ⟨34, "n"⟩ = some (.int n₃₄) ∧ (isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100)) ∧ (isSInt32 i₄₁) ∧ (isSInt32 s₄₂) ∧ ((0 ≤ i₄₁) ∧ ((i₄₁ ≤ n₃₄) ∧ (s₄₂ = (10 * i₄₁))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₄ : Int) (result₅₇ : Int), ρ.lookup ⟨34, "n"⟩ = some (.int n₃₄) ∧ res = .int result₅₇ ∧ (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄)) }
  | 49 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (j₅₀ : Int) (s₅₁ : Int) (n₃₄ : Int) (i₄₁ : Int), arg0 = .int j₅₀ ∧ arg1 = .int s₅₁ ∧ ρ.lookup ⟨34, "n"⟩ = some (.int n₃₄) ∧ ρ.lookup ⟨41, "i"⟩ = some (.int i₄₁) ∧ (isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100)) ∧ (isSInt32 j₅₀) ∧ (isSInt32 s₅₁) ∧ ((0 ≤ j₅₀) ∧ ((j₅₀ ≤ 10) ∧ ((0 ≤ i₄₁) ∧ ((i₄₁ < n₃₄) ∧ (s₅₁ = ((10 * i₄₁) + j₅₀))))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₄ : Int) (result₅₇ : Int), ρ.lookup ⟨34, "n"⟩ = some (.int n₃₄) ∧ res = .int result₅₇ ∧ (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄)) }
  | 62 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₆₃ : Int) (n₅₈ : Int), arg0 = .int i₆₃ ∧ ρ.lookup ⟨58, "n"⟩ = some (.int n₅₈) ∧ (isSInt32 n₅₈) ∧ (isSInt32 i₆₃) ∧ ((0 ≤ i₆₃) ∧ (i₆₃ ≤ 100))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result : Int), res = .int result ∧ (isSInt32 result) }
  | 77 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (k₇₈ : Int) (s₇₉ : Int), arg0 = .int k₇₈ ∧ arg1 = .int s₇₉ ∧ (isSInt32 k₇₈) ∧ (isSInt32 s₇₉) ∧ ((0 ≤ k₇₈) ∧ ((k₇₈ ≤ 5) ∧ (s₇₉ = (3 * k₇₈))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result : Int), res = .int result ∧ (isSInt32 result) }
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
      | [arg0], _, res, _ => ∃ (n₀ : Int) (result₉ : Int), arg0 = .int n₀ ∧ res = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ = n₀)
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
def twice₂₃_fn : RecFun where
  name := ⟨23, "twice"⟩
  recursive := false
  x := ⟨10, "n"⟩
  body := (.letin ⟨11, "s"⟩ (.int 0) (.letin ⟨12, "i"⟩ (.int 0) (.letrec ⟨16, "%loop"⟩ ⟨17, "i"⟩ (.lam ⟨18, "s"⟩ (.ite (.binop .lt (.var ⟨17, "i"⟩) (.var ⟨10, "n"⟩)) (.letin ⟨20, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨18, "s"⟩) (.int 2)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨22, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨17, "i"⟩) (.int 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨22, "i"⟩)) (.var ⟨20, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨13, "i"⟩ (.var ⟨17, "i"⟩) (.letin ⟨14, "s"⟩ (.var ⟨18, "s"⟩) (.var ⟨14, "s"⟩)))))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨12, "i"⟩)) (.var ⟨11, "s"⟩)))))
  ρ := [(⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₀ : Int), arg0 = .int n₁₀ ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₀ : Int) (result₂₄ : Int), arg0 = .int n₁₀ ∧ res = .int result₂₄ ∧ (isSInt32 result₂₄) ∧ (result₂₄ = (2 * n₁₀))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₃_body : twice₂₃_fn.BodyOk loopContracts [twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₁₀, hva, hpre⟩
  subst hva
  simp [twice₂₃_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₃_correct : twice₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₃_fn, count₈_fn]) (.cons (.cons .nil count₈_body) twice₂₃_body) (by simp)

/-- `let down n = ...`, with its contract. -/
def down₃₂_fn : RecFun where
  name := ⟨32, "down"⟩
  recursive := false
  x := ⟨25, "n"⟩
  body := (.letrec ⟨28, "%loop"⟩ ⟨29, "n"⟩ (.ite (.binop .gt (.var ⟨29, "n"⟩) (.int 0)) (.letin ⟨31, "n"⟩ (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨29, "n"⟩) (.int 1)) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨28, "%loop"⟩) (.var ⟨31, "n"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨26, "n"⟩ (.var ⟨29, "n"⟩) (.var ⟨26, "n"⟩)))) (.app (.var ⟨28, "%loop"⟩) (.var ⟨25, "n"⟩)))
  ρ := [(⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂₅ : Int), arg0 = .int n₂₅ ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂₅ : Int) (result₃₃ : Int), arg0 = .int n₂₅ ∧ res = .int result₃₃ ∧ (isSInt32 result₃₃) ∧ (result₃₃ = 0)
      | _, _, _, _ => False }

/-- The proof obligation of `down`. If the proof fails, write one by hand. -/
theorem down₃₂_body : down₃₂_fn.BodyOk loopContracts [down₃₂_fn, twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₂₅, hva, hpre⟩
  subst hva
  simp [down₃₂_fn, twice₂₃_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `down` meets its contract: every call of `down` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem down₃₂_correct : down₃₂_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [down₃₂_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) down₃₂_body) (by simp)

/-- `let tens n = ...`, with its contract. -/
def tens₅₆_fn : RecFun where
  name := ⟨56, "tens"⟩
  recursive := false
  x := ⟨34, "n"⟩
  body := (.letin ⟨35, "s"⟩ (.int 0) (.letin ⟨36, "i"⟩ (.int 0) (.letrec ⟨40, "%loop"⟩ ⟨41, "i"⟩ (.lam ⟨42, "s"⟩ (.ite (.binop .lt (.var ⟨41, "i"⟩) (.var ⟨34, "n"⟩)) (.letin ⟨43, "j"⟩ (.int 0) (.letrec ⟨49, "%loop"⟩ ⟨50, "j"⟩ (.lam ⟨51, "s"⟩ (.ite (.binop .lt (.var ⟨50, "j"⟩) (.int 10)) (.letin ⟨53, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨51, "s"⟩) (.int 1)) (.letin ⟨52, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨55, "j"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨50, "j"⟩) (.int 1)) (.letin ⟨54, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨49, "%loop"⟩) (.var ⟨55, "j"⟩)) (.var ⟨53, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨44, "j"⟩ (.var ⟨50, "j"⟩) (.letin ⟨45, "s"⟩ (.var ⟨51, "s"⟩) (.letin ⟨47, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨41, "i"⟩) (.int 1)) (.letin ⟨46, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨40, "%loop"⟩) (.var ⟨47, "i"⟩)) (.var ⟨45, "s"⟩)))))))) (.app (.app (.var ⟨49, "%loop"⟩) (.var ⟨43, "j"⟩)) (.var ⟨42, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨37, "i"⟩ (.var ⟨41, "i"⟩) (.letin ⟨38, "s"⟩ (.var ⟨42, "s"⟩) (.var ⟨38, "s"⟩)))))) (.app (.app (.var ⟨40, "%loop"⟩) (.var ⟨36, "i"⟩)) (.var ⟨35, "s"⟩)))))
  ρ := [(⟨32, "down"⟩, down₃₂_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₄ : Int), arg0 = .int n₃₄ ∧ (isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₄ : Int) (result₅₇ : Int), arg0 = .int n₃₄ ∧ res = .int result₅₇ ∧ (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄))
      | _, _, _, _ => False }

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₅₆_body : tens₅₆_fn.BodyOk loopContracts [tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₃₄, hva, hpre⟩
  subst hva
  simp [tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₅₆_correct : tens₅₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) down₃₂_body) tens₅₆_body) (by simp)

/-- `let steps n = ...`, without a contract: it gets the empty contract. Its proof
    says that `steps` doesn't fail on integers. -/
def steps₆₆_fn : RecFun where
  name := ⟨66, "steps"⟩
  recursive := false
  x := ⟨58, "n"⟩
  body := (.letin ⟨59, "i"⟩ (.int 0) (.letrec ⟨62, "%loop"⟩ ⟨63, "i"⟩ (.ite (.ite (.binop .lt (.var ⟨63, "i"⟩) (.var ⟨58, "n"⟩)) (.binop .lt (.var ⟨63, "i"⟩) (.int 100)) (.bool false)) (.letin ⟨65, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨63, "i"⟩) (.int 1)) (.letin ⟨64, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨62, "%loop"⟩) (.var ⟨65, "i"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨60, "i"⟩ (.var ⟨63, "i"⟩) (.var ⟨60, "i"⟩)))) (.app (.var ⟨62, "%loop"⟩) (.var ⟨59, "i"⟩))))
  ρ := [(⟨56, "tens"⟩, tens₅₆_fn.clos), (⟨32, "down"⟩, down₃₂_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₅₈ : Int), arg0 = .int n₅₈ ∧ (isSInt32 n₅₈)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅₈ : Int) (result : Int), arg0 = .int n₅₈ ∧ res = .int result ∧ (isSInt32 result)
      | _, _, _, _ => False }

/-- The proof obligation of `steps`. If the proof fails, write one by hand. -/
theorem steps₆₆_body : steps₆₆_fn.BodyOk loopContracts [steps₆₆_fn, tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₅₈, hva, hpre⟩
  subst hva
  simp [steps₆₆_fn, tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `steps` meets its contract: every call of `steps` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem steps₆₆_correct : steps₆₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [steps₆₆_fn, tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) down₃₂_body) tens₅₆_body) steps₆₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (steps 7) in (let s = 0 in (let k = 0 in (let rec %loop k = (fun s -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop k) s))) else (let %call = () in (let k = k in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop k) s)))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [steps₆₆_fn, tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn] (.letin ⟨67, "_"⟩ (.app (.var ⟨66, "steps"⟩) (.int 7)) (.letin ⟨68, "s"⟩ (.int 0) (.letin ⟨69, "k"⟩ (.int 0) (.letrec ⟨77, "%loop"⟩ ⟨78, "k"⟩ (.lam ⟨79, "s"⟩ (.ite (.binop .lt (.var ⟨78, "k"⟩) (.int 5)) (.letin ⟨81, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨79, "s"⟩) (.int 3)) (.letin ⟨80, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨83, "k"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨78, "k"⟩) (.int 1)) (.letin ⟨82, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨77, "%loop"⟩) (.var ⟨83, "k"⟩)) (.var ⟨81, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨70, "k"⟩ (.var ⟨78, "k"⟩) (.letin ⟨71, "s"⟩ (.var ⟨79, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨23, "twice"⟩) (.int 4))) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨32, "down"⟩) (.int 5))) (.letin ⟨73, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨56, "tens"⟩) (.int 2))) (.letin ⟨74, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨71, "s"⟩)) (.letin ⟨75, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (.app (.app (.var ⟨77, "%loop"⟩) (.var ⟨69, "k"⟩)) (.var ⟨68, "s"⟩)))))) (fun _ _ => True) [(⟨66, "steps"⟩, steps₆₆_fn.clos), (⟨56, "tens"⟩, tens₅₆_fn.clos), (⟨32, "down"⟩, down₃₂_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ := by
  simp [steps₆₆_fn, tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let _ = (steps 7) in (let s = 0 in (let k = 0 in (let rec %loop k = (fun s -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop k) s))) else (let %call = () in (let k = k in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop k) s)))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨67, "_"⟩ (.app (.var ⟨66, "steps"⟩) (.int 7)) (.letin ⟨68, "s"⟩ (.int 0) (.letin ⟨69, "k"⟩ (.int 0) (.letrec ⟨77, "%loop"⟩ ⟨78, "k"⟩ (.lam ⟨79, "s"⟩ (.ite (.binop .lt (.var ⟨78, "k"⟩) (.int 5)) (.letin ⟨81, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨79, "s"⟩) (.int 3)) (.letin ⟨80, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨83, "k"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨78, "k"⟩) (.int 1)) (.letin ⟨82, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨77, "%loop"⟩) (.var ⟨83, "k"⟩)) (.var ⟨81, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨70, "k"⟩ (.var ⟨78, "k"⟩) (.letin ⟨71, "s"⟩ (.var ⟨79, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨23, "twice"⟩) (.int 4))) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨32, "down"⟩) (.int 5))) (.letin ⟨73, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨56, "tens"⟩) (.int 2))) (.letin ⟨74, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨71, "s"⟩)) (.letin ⟨75, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (.app (.app (.var ⟨77, "%loop"⟩) (.var ⟨69, "k"⟩)) (.var ⟨68, "s"⟩)))))) (fun _ _ => True) [(⟨66, "steps"⟩, steps₆₆_fn.clos), (⟨56, "tens"⟩, tens₅₆_fn.clos), (⟨32, "down"⟩, down₃₂_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [steps₆₆_fn, tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) down₃₂_body) tens₅₆_body) steps₆₆_body) (top1_wp μ)
