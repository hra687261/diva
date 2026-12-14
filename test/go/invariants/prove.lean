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
        | [arg0, arg1], _ => ∃ (s₂₅ : Int) (i₂₆ : Int) (n₁₈ : Int), arg0 = .int s₂₅ ∧ arg1 = .int i₂₆ ∧ ρ.lookup ⟨18, "n"⟩ = some (.int n₁₈) ∧ (isSInt32 n₁₈) ∧ ((0 ≤ n₁₈) ∧ (n₁₈ ≤ 1000)) ∧ (isSInt32 s₂₅) ∧ (isSInt32 i₂₆) ∧ ((0 ≤ i₂₆) ∧ (i₂₆ ≤ n₁₈)) ∧ (s₂₅ = (2 * i₂₆))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₈ : Int) («%result₃₂» : Int), ρ.lookup ⟨18, "n"⟩ = some (.int n₁₈) ∧ res = .int «%result₃₂» ∧ (isSInt32 «%result₃₂») ∧ («%result₃₂» = (2 * n₁₈)) }
  | 39 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₄₀ : Int) (i₄₁ : Int) (n₃₃ : Int), arg0 = .int s₄₀ ∧ arg1 = .int i₄₁ ∧ ρ.lookup ⟨33, "n"⟩ = some (.int n₃₃) ∧ (isSInt32 n₃₃) ∧ ((0 ≤ n₃₃) ∧ (n₃₃ ≤ 100)) ∧ (isSInt32 s₄₀) ∧ (isSInt32 i₄₁) ∧ (((0 ≤ i₄₁) ∧ (i₄₁ ≤ n₃₃)) ∧ (s₄₀ = (10 * i₄₁)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₃ : Int) («%result₅₆» : Int), ρ.lookup ⟨33, "n"⟩ = some (.int n₃₃) ∧ res = .int «%result₅₆» ∧ (isSInt32 «%result₅₆») ∧ («%result₅₆» = (10 * n₃₃)) }
  | 48 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₄₉ : Int) (j₅₀ : Int) (n₃₃ : Int) (i₄₁ : Int), arg0 = .int s₄₉ ∧ arg1 = .int j₅₀ ∧ ρ.lookup ⟨33, "n"⟩ = some (.int n₃₃) ∧ ρ.lookup ⟨41, "i"⟩ = some (.int i₄₁) ∧ (isSInt32 n₃₃) ∧ ((0 ≤ n₃₃) ∧ (n₃₃ ≤ 100)) ∧ (isSInt32 s₄₉) ∧ (isSInt32 j₅₀) ∧ (((((0 ≤ j₅₀) ∧ (j₅₀ ≤ 10)) ∧ (0 ≤ i₄₁)) ∧ (i₄₁ < n₃₃)) ∧ (s₄₉ = ((10 * i₄₁) + j₅₀)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₃ : Int) («%result₅₆» : Int), ρ.lookup ⟨33, "n"⟩ = some (.int n₃₃) ∧ res = .int «%result₅₆» ∧ (isSInt32 «%result₅₆») ∧ («%result₅₆» = (10 * n₃₃)) }
  | 65 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₆₆ : Int) (k₆₇ : Int), arg0 = .int s₆₆ ∧ arg1 = .int k₆₇ ∧ (isSInt32 s₆₆) ∧ (isSInt32 k₆₇) ∧ (((0 ≤ k₆₇) ∧ (k₆₇ ≤ 5)) ∧ (s₆₆ = (3 * k₆₇)))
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
def twice₃₁_fn : RecFun where
  name := ⟨31, "twice"⟩
  recursive := false
  x := ⟨18, "n"⟩
  body := (.letin ⟨19, "s"⟩ (.int 0) (.letin ⟨20, "i"⟩ (.int 0) (.letrec ⟨24, "%loop"⟩ ⟨25, "s"⟩ (.lam ⟨26, "i"⟩ (.ite (.binop .lt (.var ⟨26, "i"⟩) (.var ⟨18, "n"⟩)) (.letin ⟨28, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨25, "s"⟩) (.int 2)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨30, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨26, "i"⟩) (.int 1)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨24, "%loop"⟩) (.var ⟨28, "s"⟩)) (.var ⟨30, "i"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨21, "s"⟩ (.var ⟨25, "s"⟩) (.letin ⟨22, "i"⟩ (.var ⟨26, "i"⟩) (.var ⟨21, "s"⟩)))))) (.app (.app (.var ⟨24, "%loop"⟩) (.var ⟨19, "s"⟩)) (.var ⟨20, "i"⟩)))))
  ρ := [(⟨16, "count"⟩, count₁₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₈ : Int), arg0 = .int n₁₈ ∧ (isSInt32 n₁₈) ∧ ((0 ≤ n₁₈) ∧ (n₁₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₈ : Int) («%result₃₂» : Int), arg0 = .int n₁₈ ∧ res = .int «%result₃₂» ∧ (isSInt32 «%result₃₂») ∧ («%result₃₂» = (2 * n₁₈))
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

/-- `let tens n = ...`, with its contract. -/
def tens₅₅_fn : RecFun where
  name := ⟨55, "tens"⟩
  recursive := false
  x := ⟨33, "n"⟩
  body := (.letin ⟨34, "s"⟩ (.int 0) (.letin ⟨35, "i"⟩ (.int 0) (.letrec ⟨39, "%loop"⟩ ⟨40, "s"⟩ (.lam ⟨41, "i"⟩ (.ite (.binop .lt (.var ⟨41, "i"⟩) (.var ⟨33, "n"⟩)) (.letin ⟨42, "j"⟩ (.int 0) (.letrec ⟨48, "%loop"⟩ ⟨49, "s"⟩ (.lam ⟨50, "j"⟩ (.ite (.binop .lt (.var ⟨50, "j"⟩) (.int 10)) (.letin ⟨52, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨49, "s"⟩) (.int 1)) (.letin ⟨51, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨54, "j"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨50, "j"⟩) (.int 1)) (.letin ⟨53, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨48, "%loop"⟩) (.var ⟨52, "s"⟩)) (.var ⟨54, "j"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨43, "s"⟩ (.var ⟨49, "s"⟩) (.letin ⟨44, "j"⟩ (.var ⟨50, "j"⟩) (.letin ⟨46, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨41, "i"⟩) (.int 1)) (.letin ⟨45, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨39, "%loop"⟩) (.var ⟨43, "s"⟩)) (.var ⟨46, "i"⟩)))))))) (.app (.app (.var ⟨48, "%loop"⟩) (.var ⟨40, "s"⟩)) (.var ⟨42, "j"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨36, "s"⟩ (.var ⟨40, "s"⟩) (.letin ⟨37, "i"⟩ (.var ⟨41, "i"⟩) (.var ⟨36, "s"⟩)))))) (.app (.app (.var ⟨39, "%loop"⟩) (.var ⟨34, "s"⟩)) (.var ⟨35, "i"⟩)))))
  ρ := [(⟨31, "twice"⟩, twice₃₁_fn.clos), (⟨16, "count"⟩, count₁₆_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₃ : Int), arg0 = .int n₃₃ ∧ (isSInt32 n₃₃) ∧ ((0 ≤ n₃₃) ∧ (n₃₃ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₃ : Int) («%result₅₆» : Int), arg0 = .int n₃₃ ∧ res = .int «%result₅₆» ∧ (isSInt32 «%result₅₆») ∧ («%result₅₆» = (10 * n₃₃))
      | _, _, _, _ => False }

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₅₅_body : tens₅₅_fn.BodyOk loopContracts [tens₅₅_fn, twice₃₁_fn, count₁₆_fn] := by
  intro va μ ⟨n₃₃, hva, hpre⟩
  subst hva
  simp [tens₅₅_fn, twice₃₁_fn, count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₅₅_correct : tens₅₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₅₅_fn, twice₃₁_fn, count₁₆_fn]) (.cons (.cons (.cons .nil count₁₆_body) twice₃₁_body) tens₅₅_body) (by simp)

/-- The proof obligation of the top-level expression `(let s = 0 in (let k = 0 in (let rec %loop s = (fun k -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop s) k))) else (let %call = () in (let s = s in (let k = k in (let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop s) k))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [tens₅₅_fn, twice₃₁_fn, count₁₆_fn] (.letin ⟨57, "s"⟩ (.int 0) (.letin ⟨58, "k"⟩ (.int 0) (.letrec ⟨65, "%loop"⟩ ⟨66, "s"⟩ (.lam ⟨67, "k"⟩ (.ite (.binop .lt (.var ⟨67, "k"⟩) (.int 5)) (.letin ⟨69, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨66, "s"⟩) (.int 3)) (.letin ⟨68, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨71, "k"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨67, "k"⟩) (.int 1)) (.letin ⟨70, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨65, "%loop"⟩) (.var ⟨69, "s"⟩)) (.var ⟨71, "k"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨59, "s"⟩ (.var ⟨66, "s"⟩) (.letin ⟨60, "k"⟩ (.var ⟨67, "k"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨16, "count"⟩) (.int 3)) (.app (.var ⟨31, "twice"⟩) (.int 4))) (.letin ⟨61, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨55, "tens"⟩) (.int 2))) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨59, "s"⟩)) (.letin ⟨63, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (.app (.app (.var ⟨65, "%loop"⟩) (.var ⟨57, "s"⟩)) (.var ⟨58, "k"⟩))))) (fun _ _ => True) [(⟨55, "tens"⟩, tens₅₅_fn.clos), (⟨31, "twice"⟩, twice₃₁_fn.clos), (⟨16, "count"⟩, count₁₆_fn.clos)] μ := by
  simp [tens₅₅_fn, twice₃₁_fn, count₁₆_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let s = 0 in (let k = 0 in (let rec %loop s = (fun k -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop s) k))) else (let %call = () in (let s = s in (let k = k in (let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop s) k))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨57, "s"⟩ (.int 0) (.letin ⟨58, "k"⟩ (.int 0) (.letrec ⟨65, "%loop"⟩ ⟨66, "s"⟩ (.lam ⟨67, "k"⟩ (.ite (.binop .lt (.var ⟨67, "k"⟩) (.int 5)) (.letin ⟨69, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨66, "s"⟩) (.int 3)) (.letin ⟨68, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨71, "k"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨67, "k"⟩) (.int 1)) (.letin ⟨70, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨65, "%loop"⟩) (.var ⟨69, "s"⟩)) (.var ⟨71, "k"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨59, "s"⟩ (.var ⟨66, "s"⟩) (.letin ⟨60, "k"⟩ (.var ⟨67, "k"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨16, "count"⟩) (.int 3)) (.app (.var ⟨31, "twice"⟩) (.int 4))) (.letin ⟨61, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨55, "tens"⟩) (.int 2))) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨59, "s"⟩)) (.letin ⟨63, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (.app (.app (.var ⟨65, "%loop"⟩) (.var ⟨57, "s"⟩)) (.var ⟨58, "k"⟩))))) (fun _ _ => True) [(⟨55, "tens"⟩, tens₅₅_fn.clos), (⟨31, "twice"⟩, twice₃₁_fn.clos), (⟨16, "count"⟩, count₁₆_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [tens₅₅_fn, twice₃₁_fn, count₁₆_fn]) (.cons (.cons (.cons .nil count₁₆_body) twice₃₁_body) tens₅₅_body) (top1_wp μ)
