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
        | [arg0, arg1], _ => ∃ (s₂₄ : Int) (i₂₅ : Int) (n₁₇ : Int), arg0 = .int s₂₄ ∧ arg1 = .int i₂₅ ∧ ρ.lookup ⟨17, "n"⟩ = some (.int n₁₇) ∧ (isSInt32 n₁₇) ∧ ((0 ≤ n₁₇) ∧ (n₁₇ ≤ 1000)) ∧ (isSInt32 s₂₄) ∧ (isSInt32 i₂₅) ∧ ((0 ≤ i₂₅) ∧ (i₂₅ ≤ n₁₇)) ∧ (s₂₄ = (2 * i₂₅))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₇ : Int) («%result₃₁» : Int), ρ.lookup ⟨17, "n"⟩ = some (.int n₁₇) ∧ res = .int «%result₃₁» ∧ (isSInt32 «%result₃₁») ∧ («%result₃₁» = (2 * n₁₇)) }
  | 38 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₃₉ : Int) (i₄₀ : Int) (n₃₂ : Int), arg0 = .int s₃₉ ∧ arg1 = .int i₄₀ ∧ ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 s₃₉) ∧ (isSInt32 i₄₀) ∧ (((0 ≤ i₄₀) ∧ (i₄₀ ≤ n₃₂)) ∧ (s₃₉ = (10 * i₄₀)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₂ : Int) («%result₅₅» : Int), ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ res = .int «%result₅₅» ∧ (isSInt32 «%result₅₅») ∧ («%result₅₅» = (10 * n₃₂)) }
  | 47 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₄₈ : Int) (j₄₉ : Int) (n₃₂ : Int) (i₄₀ : Int), arg0 = .int s₄₈ ∧ arg1 = .int j₄₉ ∧ ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ ρ.lookup ⟨40, "i"⟩ = some (.int i₄₀) ∧ (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 s₄₈) ∧ (isSInt32 j₄₉) ∧ (((((0 ≤ j₄₉) ∧ (j₄₉ ≤ 10)) ∧ (0 ≤ i₄₀)) ∧ (i₄₀ < n₃₂)) ∧ (s₄₈ = ((10 * i₄₀) + j₄₉)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₂ : Int) («%result₅₅» : Int), ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ res = .int «%result₅₅» ∧ (isSInt32 «%result₅₅») ∧ («%result₅₅» = (10 * n₃₂)) }
  | 64 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₆₅ : Int) (k₆₆ : Int), arg0 = .int s₆₅ ∧ arg1 = .int k₆₆ ∧ (isSInt32 s₆₅) ∧ (isSInt32 k₆₆) ∧ (((0 ≤ k₆₆) ∧ (k₆₆ ≤ 5)) ∧ (s₆₅ = (3 * k₆₆)))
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
def twice₃₀_fn : RecFun where
  name := ⟨30, "twice"⟩
  recursive := false
  x := ⟨17, "n"⟩
  body := (.letin ⟨18, "s"⟩ (.int 0) (.letin ⟨19, "i"⟩ (.int 0) (.letrec ⟨23, "%loop"⟩ ⟨24, "s"⟩ (.lam ⟨25, "i"⟩ (.ite (.binop .lt (.var ⟨25, "i"⟩) (.var ⟨17, "n"⟩)) (.letin ⟨27, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨24, "s"⟩) (.int 2)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨29, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨25, "i"⟩) (.int 1)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨23, "%loop"⟩) (.var ⟨27, "s"⟩)) (.var ⟨29, "i"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨20, "s"⟩ (.var ⟨24, "s"⟩) (.letin ⟨21, "i"⟩ (.var ⟨25, "i"⟩) (.var ⟨20, "s"⟩)))))) (.app (.app (.var ⟨23, "%loop"⟩) (.var ⟨18, "s"⟩)) (.var ⟨19, "i"⟩)))))
  ρ := [(⟨15, "count"⟩, count₁₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₇ : Int), arg0 = .int n₁₇ ∧ (isSInt32 n₁₇) ∧ ((0 ≤ n₁₇) ∧ (n₁₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₇ : Int) («%result₃₁» : Int), arg0 = .int n₁₇ ∧ res = .int «%result₃₁» ∧ (isSInt32 «%result₃₁») ∧ («%result₃₁» = (2 * n₁₇))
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

/-- `let tens n = ...`, with its contract. -/
def tens₅₄_fn : RecFun where
  name := ⟨54, "tens"⟩
  recursive := false
  x := ⟨32, "n"⟩
  body := (.letin ⟨33, "s"⟩ (.int 0) (.letin ⟨34, "i"⟩ (.int 0) (.letrec ⟨38, "%loop"⟩ ⟨39, "s"⟩ (.lam ⟨40, "i"⟩ (.ite (.binop .lt (.var ⟨40, "i"⟩) (.var ⟨32, "n"⟩)) (.letin ⟨41, "j"⟩ (.int 0) (.letrec ⟨47, "%loop"⟩ ⟨48, "s"⟩ (.lam ⟨49, "j"⟩ (.ite (.binop .lt (.var ⟨49, "j"⟩) (.int 10)) (.letin ⟨51, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨48, "s"⟩) (.int 1)) (.letin ⟨50, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨53, "j"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨49, "j"⟩) (.int 1)) (.letin ⟨52, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨47, "%loop"⟩) (.var ⟨51, "s"⟩)) (.var ⟨53, "j"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨42, "s"⟩ (.var ⟨48, "s"⟩) (.letin ⟨43, "j"⟩ (.var ⟨49, "j"⟩) (.letin ⟨45, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨40, "i"⟩) (.int 1)) (.letin ⟨44, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨38, "%loop"⟩) (.var ⟨42, "s"⟩)) (.var ⟨45, "i"⟩)))))))) (.app (.app (.var ⟨47, "%loop"⟩) (.var ⟨39, "s"⟩)) (.var ⟨41, "j"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨35, "s"⟩ (.var ⟨39, "s"⟩) (.letin ⟨36, "i"⟩ (.var ⟨40, "i"⟩) (.var ⟨35, "s"⟩)))))) (.app (.app (.var ⟨38, "%loop"⟩) (.var ⟨33, "s"⟩)) (.var ⟨34, "i"⟩)))))
  ρ := [(⟨30, "twice"⟩, twice₃₀_fn.clos), (⟨15, "count"⟩, count₁₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₂ : Int), arg0 = .int n₃₂ ∧ (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₂ : Int) («%result₅₅» : Int), arg0 = .int n₃₂ ∧ res = .int «%result₅₅» ∧ (isSInt32 «%result₅₅») ∧ («%result₅₅» = (10 * n₃₂))
      | _, _, _, _ => False }

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₅₄_body : tens₅₄_fn.BodyOk loopContracts [tens₅₄_fn, twice₃₀_fn, count₁₅_fn] := by
  intro va μ ⟨n₃₂, hva, hpre⟩
  subst hva
  simp [tens₅₄_fn, twice₃₀_fn, count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₅₄_correct : tens₅₄_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₅₄_fn, twice₃₀_fn, count₁₅_fn]) (.cons (.cons (.cons .nil count₁₅_body) twice₃₀_body) tens₅₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let s = 0 in (let k = 0 in (let rec %loop s = (fun k -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop s) k))) else (let %call = () in (let s = s in (let k = k in (let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop s) k))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [tens₅₄_fn, twice₃₀_fn, count₁₅_fn] (.letin ⟨56, "s"⟩ (.int 0) (.letin ⟨57, "k"⟩ (.int 0) (.letrec ⟨64, "%loop"⟩ ⟨65, "s"⟩ (.lam ⟨66, "k"⟩ (.ite (.binop .lt (.var ⟨66, "k"⟩) (.int 5)) (.letin ⟨68, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨65, "s"⟩) (.int 3)) (.letin ⟨67, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨70, "k"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨66, "k"⟩) (.int 1)) (.letin ⟨69, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨64, "%loop"⟩) (.var ⟨68, "s"⟩)) (.var ⟨70, "k"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨58, "s"⟩ (.var ⟨65, "s"⟩) (.letin ⟨59, "k"⟩ (.var ⟨66, "k"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨15, "count"⟩) (.int 3)) (.app (.var ⟨30, "twice"⟩) (.int 4))) (.letin ⟨60, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨54, "tens"⟩) (.int 2))) (.letin ⟨61, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨58, "s"⟩)) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (.app (.app (.var ⟨64, "%loop"⟩) (.var ⟨56, "s"⟩)) (.var ⟨57, "k"⟩))))) (fun _ _ => True) [(⟨54, "tens"⟩, tens₅₄_fn.clos), (⟨30, "twice"⟩, twice₃₀_fn.clos), (⟨15, "count"⟩, count₁₅_fn.clos)] μ := by
  simp [tens₅₄_fn, twice₃₀_fn, count₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let s = 0 in (let k = 0 in (let rec %loop s = (fun k -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop s) k))) else (let %call = () in (let s = s in (let k = k in (let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop s) k))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨56, "s"⟩ (.int 0) (.letin ⟨57, "k"⟩ (.int 0) (.letrec ⟨64, "%loop"⟩ ⟨65, "s"⟩ (.lam ⟨66, "k"⟩ (.ite (.binop .lt (.var ⟨66, "k"⟩) (.int 5)) (.letin ⟨68, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨65, "s"⟩) (.int 3)) (.letin ⟨67, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨70, "k"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨66, "k"⟩) (.int 1)) (.letin ⟨69, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨64, "%loop"⟩) (.var ⟨68, "s"⟩)) (.var ⟨70, "k"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨58, "s"⟩ (.var ⟨65, "s"⟩) (.letin ⟨59, "k"⟩ (.var ⟨66, "k"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨15, "count"⟩) (.int 3)) (.app (.var ⟨30, "twice"⟩) (.int 4))) (.letin ⟨60, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨54, "tens"⟩) (.int 2))) (.letin ⟨61, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨58, "s"⟩)) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (.app (.app (.var ⟨64, "%loop"⟩) (.var ⟨56, "s"⟩)) (.var ⟨57, "k"⟩))))) (fun _ _ => True) [(⟨54, "tens"⟩, tens₅₄_fn.clos), (⟨30, "twice"⟩, twice₃₀_fn.clos), (⟨15, "count"⟩, count₁₅_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [tens₅₄_fn, twice₃₀_fn, count₁₅_fn]) (.cons (.cons (.cons .nil count₁₅_body) twice₃₀_body) tens₅₄_body) (top1_wp μ)
