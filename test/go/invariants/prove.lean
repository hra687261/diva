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
        | [arg0, arg1], _ => ∃ (s₁₇ : Int) (i₁₈ : Int) (n₁₀ : Int), arg0 = .int s₁₇ ∧ arg1 = .int i₁₈ ∧ ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 s₁₇) ∧ (isSInt32 i₁₈) ∧ ((0 ≤ i₁₈) ∧ (i₁₈ ≤ n₁₀)) ∧ (s₁₇ = (2 * i₁₈))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₀ : Int) («%result₂₄» : Int), ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ res = .int «%result₂₄» ∧ (isSInt32 «%result₂₄») ∧ («%result₂₄» = (2 * n₁₀)) }
  | 31 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₃₂ : Int) (i₃₃ : Int) (n₂₅ : Int), arg0 = .int s₃₂ ∧ arg1 = .int i₃₃ ∧ ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100)) ∧ (isSInt32 s₃₂) ∧ (isSInt32 i₃₃) ∧ (((0 ≤ i₃₃) ∧ (i₃₃ ≤ n₂₅)) ∧ (s₃₂ = (10 * i₃₃)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₂₅ : Int) («%result₄₈» : Int), ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ res = .int «%result₄₈» ∧ (isSInt32 «%result₄₈») ∧ («%result₄₈» = (10 * n₂₅)) }
  | 40 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₄₁ : Int) (j₄₂ : Int) (n₂₅ : Int) (i₃₃ : Int), arg0 = .int s₄₁ ∧ arg1 = .int j₄₂ ∧ ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ ρ.lookup ⟨33, "i"⟩ = some (.int i₃₃) ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100)) ∧ (isSInt32 s₄₁) ∧ (isSInt32 j₄₂) ∧ (((((0 ≤ j₄₂) ∧ (j₄₂ ≤ 10)) ∧ (0 ≤ i₃₃)) ∧ (i₃₃ < n₂₅)) ∧ (s₄₁ = ((10 * i₃₃) + j₄₂)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₂₅ : Int) («%result₄₈» : Int), ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ res = .int «%result₄₈» ∧ (isSInt32 «%result₄₈») ∧ («%result₄₈» = (10 * n₂₅)) }
  | 57 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₅₈ : Int) (k₅₉ : Int), arg0 = .int s₅₈ ∧ arg1 = .int k₅₉ ∧ (isSInt32 s₅₈) ∧ (isSInt32 k₅₉) ∧ (((0 ≤ k₅₉) ∧ (k₅₉ ≤ 5)) ∧ (s₅₈ = (3 * k₅₉)))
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
def twice₂₃_fn : RecFun where
  name := ⟨23, "twice"⟩
  recursive := false
  x := ⟨10, "n"⟩
  body := (.letin ⟨11, "s"⟩ (.int 0) (.letin ⟨12, "i"⟩ (.int 0) (.letrec ⟨16, "%loop"⟩ ⟨17, "s"⟩ (.lam ⟨18, "i"⟩ (.ite (.binop .lt (.var ⟨18, "i"⟩) (.var ⟨10, "n"⟩)) (.letin ⟨20, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨17, "s"⟩) (.int 2)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨22, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨18, "i"⟩) (.int 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨20, "s"⟩)) (.var ⟨22, "i"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨13, "s"⟩ (.var ⟨17, "s"⟩) (.letin ⟨14, "i"⟩ (.var ⟨18, "i"⟩) (.var ⟨13, "s"⟩)))))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨11, "s"⟩)) (.var ⟨12, "i"⟩)))))
  ρ := [(⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₀ : Int), arg0 = .int n₁₀ ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₀ : Int) («%result₂₄» : Int), arg0 = .int n₁₀ ∧ res = .int «%result₂₄» ∧ (isSInt32 «%result₂₄») ∧ («%result₂₄» = (2 * n₁₀))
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

/-- `let tens n = ...`, with its contract. -/
def tens₄₇_fn : RecFun where
  name := ⟨47, "tens"⟩
  recursive := false
  x := ⟨25, "n"⟩
  body := (.letin ⟨26, "s"⟩ (.int 0) (.letin ⟨27, "i"⟩ (.int 0) (.letrec ⟨31, "%loop"⟩ ⟨32, "s"⟩ (.lam ⟨33, "i"⟩ (.ite (.binop .lt (.var ⟨33, "i"⟩) (.var ⟨25, "n"⟩)) (.letin ⟨34, "j"⟩ (.int 0) (.letrec ⟨40, "%loop"⟩ ⟨41, "s"⟩ (.lam ⟨42, "j"⟩ (.ite (.binop .lt (.var ⟨42, "j"⟩) (.int 10)) (.letin ⟨44, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨41, "s"⟩) (.int 1)) (.letin ⟨43, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨46, "j"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨42, "j"⟩) (.int 1)) (.letin ⟨45, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨40, "%loop"⟩) (.var ⟨44, "s"⟩)) (.var ⟨46, "j"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨35, "s"⟩ (.var ⟨41, "s"⟩) (.letin ⟨36, "j"⟩ (.var ⟨42, "j"⟩) (.letin ⟨38, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨33, "i"⟩) (.int 1)) (.letin ⟨37, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨31, "%loop"⟩) (.var ⟨35, "s"⟩)) (.var ⟨38, "i"⟩)))))))) (.app (.app (.var ⟨40, "%loop"⟩) (.var ⟨32, "s"⟩)) (.var ⟨34, "j"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨28, "s"⟩ (.var ⟨32, "s"⟩) (.letin ⟨29, "i"⟩ (.var ⟨33, "i"⟩) (.var ⟨28, "s"⟩)))))) (.app (.app (.var ⟨31, "%loop"⟩) (.var ⟨26, "s"⟩)) (.var ⟨27, "i"⟩)))))
  ρ := [(⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂₅ : Int), arg0 = .int n₂₅ ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂₅ : Int) («%result₄₈» : Int), arg0 = .int n₂₅ ∧ res = .int «%result₄₈» ∧ (isSInt32 «%result₄₈») ∧ («%result₄₈» = (10 * n₂₅))
      | _, _, _, _ => False }

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₄₇_body : tens₄₇_fn.BodyOk loopContracts [tens₄₇_fn, twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₂₅, hva, hpre⟩
  subst hva
  simp [tens₄₇_fn, twice₂₃_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₄₇_correct : tens₄₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₄₇_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) tens₄₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let s = 0 in (let k = 0 in (let rec %loop s = (fun k -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop s) k))) else (let %call = () in (let s = s in (let k = k in (let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop s) k))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [tens₄₇_fn, twice₂₃_fn, count₈_fn] (.letin ⟨49, "s"⟩ (.int 0) (.letin ⟨50, "k"⟩ (.int 0) (.letrec ⟨57, "%loop"⟩ ⟨58, "s"⟩ (.lam ⟨59, "k"⟩ (.ite (.binop .lt (.var ⟨59, "k"⟩) (.int 5)) (.letin ⟨61, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨58, "s"⟩) (.int 3)) (.letin ⟨60, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨63, "k"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨59, "k"⟩) (.int 1)) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨57, "%loop"⟩) (.var ⟨61, "s"⟩)) (.var ⟨63, "k"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨51, "s"⟩ (.var ⟨58, "s"⟩) (.letin ⟨52, "k"⟩ (.var ⟨59, "k"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨23, "twice"⟩) (.int 4))) (.letin ⟨53, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨47, "tens"⟩) (.int 2))) (.letin ⟨54, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨51, "s"⟩)) (.letin ⟨55, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (.app (.app (.var ⟨57, "%loop"⟩) (.var ⟨49, "s"⟩)) (.var ⟨50, "k"⟩))))) (fun _ _ => True) [(⟨47, "tens"⟩, tens₄₇_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ := by
  simp [tens₄₇_fn, twice₂₃_fn, count₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let s = 0 in (let k = 0 in (let rec %loop s = (fun k -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop s) k))) else (let %call = () in (let s = s in (let k = k in (let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop s) k))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨49, "s"⟩ (.int 0) (.letin ⟨50, "k"⟩ (.int 0) (.letrec ⟨57, "%loop"⟩ ⟨58, "s"⟩ (.lam ⟨59, "k"⟩ (.ite (.binop .lt (.var ⟨59, "k"⟩) (.int 5)) (.letin ⟨61, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨58, "s"⟩) (.int 3)) (.letin ⟨60, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨63, "k"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨59, "k"⟩) (.int 1)) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨57, "%loop"⟩) (.var ⟨61, "s"⟩)) (.var ⟨63, "k"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨51, "s"⟩ (.var ⟨58, "s"⟩) (.letin ⟨52, "k"⟩ (.var ⟨59, "k"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨23, "twice"⟩) (.int 4))) (.letin ⟨53, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨47, "tens"⟩) (.int 2))) (.letin ⟨54, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨51, "s"⟩)) (.letin ⟨55, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (.app (.app (.var ⟨57, "%loop"⟩) (.var ⟨49, "s"⟩)) (.var ⟨50, "k"⟩))))) (fun _ _ => True) [(⟨47, "tens"⟩, tens₄₇_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [tens₄₇_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) tens₄₇_body) (top1_wp μ)
