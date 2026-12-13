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
        | [arg0, arg1], _ => ∃ (s₂₃ : Int) (i₂₄ : Int) (n₁₆ : Int), arg0 = .int s₂₃ ∧ arg1 = .int i₂₄ ∧ ρ.lookup ⟨16, "n"⟩ = some (.int n₁₆) ∧ (isSInt32 n₁₆) ∧ ((0 ≤ n₁₆) ∧ (n₁₆ ≤ 1000)) ∧ (isSInt32 s₂₃) ∧ (isSInt32 i₂₄) ∧ ((0 ≤ i₂₄) ∧ (i₂₄ ≤ n₁₆)) ∧ (s₂₃ = (2 * i₂₄))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₆ : Int) («%result₃₀» : Int), ρ.lookup ⟨16, "n"⟩ = some (.int n₁₆) ∧ res = .int «%result₃₀» ∧ (isSInt32 «%result₃₀») ∧ («%result₃₀» = (2 * n₁₆)) }
  | 37 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₃₈ : Int) (i₃₉ : Int) (n₃₁ : Int), arg0 = .int s₃₈ ∧ arg1 = .int i₃₉ ∧ ρ.lookup ⟨31, "n"⟩ = some (.int n₃₁) ∧ (isSInt32 n₃₁) ∧ ((0 ≤ n₃₁) ∧ (n₃₁ ≤ 100)) ∧ (isSInt32 s₃₈) ∧ (isSInt32 i₃₉) ∧ (((0 ≤ i₃₉) ∧ (i₃₉ ≤ n₃₁)) ∧ (s₃₈ = (10 * i₃₉)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₁ : Int) («%result₅₄» : Int), ρ.lookup ⟨31, "n"⟩ = some (.int n₃₁) ∧ res = .int «%result₅₄» ∧ (isSInt32 «%result₅₄») ∧ («%result₅₄» = (10 * n₃₁)) }
  | 46 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₄₇ : Int) (j₄₈ : Int) (n₃₁ : Int) (i₃₉ : Int), arg0 = .int s₄₇ ∧ arg1 = .int j₄₈ ∧ ρ.lookup ⟨31, "n"⟩ = some (.int n₃₁) ∧ ρ.lookup ⟨39, "i"⟩ = some (.int i₃₉) ∧ (isSInt32 n₃₁) ∧ ((0 ≤ n₃₁) ∧ (n₃₁ ≤ 100)) ∧ (isSInt32 s₄₇) ∧ (isSInt32 j₄₈) ∧ (((((0 ≤ j₄₈) ∧ (j₄₈ ≤ 10)) ∧ (0 ≤ i₃₉)) ∧ (i₃₉ < n₃₁)) ∧ (s₄₇ = ((10 * i₃₉) + j₄₈)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₁ : Int) («%result₅₄» : Int), ρ.lookup ⟨31, "n"⟩ = some (.int n₃₁) ∧ res = .int «%result₅₄» ∧ (isSInt32 «%result₅₄») ∧ («%result₅₄» = (10 * n₃₁)) }
  | 63 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₆₄ : Int) (k₆₅ : Int), arg0 = .int s₆₄ ∧ arg1 = .int k₆₅ ∧ (isSInt32 s₆₄) ∧ (isSInt32 k₆₅) ∧ (((0 ≤ k₆₅) ∧ (k₆₅ ≤ 5)) ∧ (s₆₄ = (3 * k₆₅)))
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
def twice₂₉_fn : RecFun where
  name := ⟨29, "twice"⟩
  recursive := false
  x := ⟨16, "n"⟩
  body := (.letin ⟨17, "s"⟩ (.int 0) (.letin ⟨18, "i"⟩ (.int 0) (.letrec ⟨22, "%loop"⟩ ⟨23, "s"⟩ (.lam ⟨24, "i"⟩ (.ite (.binop .lt (.var ⟨24, "i"⟩) (.var ⟨16, "n"⟩)) (.letin ⟨26, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨23, "s"⟩) (.int 2)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨28, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨24, "i"⟩) (.int 1)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨22, "%loop"⟩) (.var ⟨26, "s"⟩)) (.var ⟨28, "i"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨19, "s"⟩ (.var ⟨23, "s"⟩) (.letin ⟨20, "i"⟩ (.var ⟨24, "i"⟩) (.var ⟨19, "s"⟩)))))) (.app (.app (.var ⟨22, "%loop"⟩) (.var ⟨17, "s"⟩)) (.var ⟨18, "i"⟩)))))
  ρ := [(⟨14, "count"⟩, count₁₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₆ : Int), arg0 = .int n₁₆ ∧ (isSInt32 n₁₆) ∧ ((0 ≤ n₁₆) ∧ (n₁₆ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₆ : Int) («%result₃₀» : Int), arg0 = .int n₁₆ ∧ res = .int «%result₃₀» ∧ (isSInt32 «%result₃₀») ∧ («%result₃₀» = (2 * n₁₆))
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

/-- `let tens n = ...`, with its contract. -/
def tens₅₃_fn : RecFun where
  name := ⟨53, "tens"⟩
  recursive := false
  x := ⟨31, "n"⟩
  body := (.letin ⟨32, "s"⟩ (.int 0) (.letin ⟨33, "i"⟩ (.int 0) (.letrec ⟨37, "%loop"⟩ ⟨38, "s"⟩ (.lam ⟨39, "i"⟩ (.ite (.binop .lt (.var ⟨39, "i"⟩) (.var ⟨31, "n"⟩)) (.letin ⟨40, "j"⟩ (.int 0) (.letrec ⟨46, "%loop"⟩ ⟨47, "s"⟩ (.lam ⟨48, "j"⟩ (.ite (.binop .lt (.var ⟨48, "j"⟩) (.int 10)) (.letin ⟨50, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨47, "s"⟩) (.int 1)) (.letin ⟨49, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨52, "j"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨48, "j"⟩) (.int 1)) (.letin ⟨51, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨46, "%loop"⟩) (.var ⟨50, "s"⟩)) (.var ⟨52, "j"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨41, "s"⟩ (.var ⟨47, "s"⟩) (.letin ⟨42, "j"⟩ (.var ⟨48, "j"⟩) (.letin ⟨44, "i"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨39, "i"⟩) (.int 1)) (.letin ⟨43, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨37, "%loop"⟩) (.var ⟨41, "s"⟩)) (.var ⟨44, "i"⟩)))))))) (.app (.app (.var ⟨46, "%loop"⟩) (.var ⟨38, "s"⟩)) (.var ⟨40, "j"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨34, "s"⟩ (.var ⟨38, "s"⟩) (.letin ⟨35, "i"⟩ (.var ⟨39, "i"⟩) (.var ⟨34, "s"⟩)))))) (.app (.app (.var ⟨37, "%loop"⟩) (.var ⟨32, "s"⟩)) (.var ⟨33, "i"⟩)))))
  ρ := [(⟨29, "twice"⟩, twice₂₉_fn.clos), (⟨14, "count"⟩, count₁₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₁ : Int), arg0 = .int n₃₁ ∧ (isSInt32 n₃₁) ∧ ((0 ≤ n₃₁) ∧ (n₃₁ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₁ : Int) («%result₅₄» : Int), arg0 = .int n₃₁ ∧ res = .int «%result₅₄» ∧ (isSInt32 «%result₅₄») ∧ («%result₅₄» = (10 * n₃₁))
      | _, _, _, _ => False }

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₅₃_body : tens₅₃_fn.BodyOk loopContracts [tens₅₃_fn, twice₂₉_fn, count₁₄_fn] := by
  intro va μ ⟨n₃₁, hva, hpre⟩
  subst hva
  simp [tens₅₃_fn, twice₂₉_fn, count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₅₃_correct : tens₅₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₅₃_fn, twice₂₉_fn, count₁₄_fn]) (.cons (.cons (.cons .nil count₁₄_body) twice₂₉_body) tens₅₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let s = 0 in (let k = 0 in (let rec %loop s = (fun k -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop s) k))) else (let %call = () in (let s = s in (let k = k in (let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop s) k))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [tens₅₃_fn, twice₂₉_fn, count₁₄_fn] (.letin ⟨55, "s"⟩ (.int 0) (.letin ⟨56, "k"⟩ (.int 0) (.letrec ⟨63, "%loop"⟩ ⟨64, "s"⟩ (.lam ⟨65, "k"⟩ (.ite (.binop .lt (.var ⟨65, "k"⟩) (.int 5)) (.letin ⟨67, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨64, "s"⟩) (.int 3)) (.letin ⟨66, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨69, "k"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨65, "k"⟩) (.int 1)) (.letin ⟨68, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨63, "%loop"⟩) (.var ⟨67, "s"⟩)) (.var ⟨69, "k"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨57, "s"⟩ (.var ⟨64, "s"⟩) (.letin ⟨58, "k"⟩ (.var ⟨65, "k"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨14, "count"⟩) (.int 3)) (.app (.var ⟨29, "twice"⟩) (.int 4))) (.letin ⟨59, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨53, "tens"⟩) (.int 2))) (.letin ⟨60, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨57, "s"⟩)) (.letin ⟨61, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (.app (.app (.var ⟨63, "%loop"⟩) (.var ⟨55, "s"⟩)) (.var ⟨56, "k"⟩))))) (fun _ _ => True) [(⟨53, "tens"⟩, tens₅₃_fn.clos), (⟨29, "twice"⟩, twice₂₉_fn.clos), (⟨14, "count"⟩, count₁₄_fn.clos)] μ := by
  simp [tens₅₃_fn, twice₂₉_fn, count₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let s = 0 in (let k = 0 in (let rec %loop s = (fun k -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop s) k))) else (let %call = () in (let s = s in (let k = k in (let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop s) k))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨55, "s"⟩ (.int 0) (.letin ⟨56, "k"⟩ (.int 0) (.letrec ⟨63, "%loop"⟩ ⟨64, "s"⟩ (.lam ⟨65, "k"⟩ (.ite (.binop .lt (.var ⟨65, "k"⟩) (.int 5)) (.letin ⟨67, "s"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨64, "s"⟩) (.int 3)) (.letin ⟨66, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.letin ⟨69, "k"⟩ (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨65, "k"⟩) (.int 1)) (.letin ⟨68, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.app (.var ⟨63, "%loop"⟩) (.var ⟨67, "s"⟩)) (.var ⟨69, "k"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨57, "s"⟩ (.var ⟨64, "s"⟩) (.letin ⟨58, "k"⟩ (.var ⟨65, "k"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨14, "count"⟩) (.int 3)) (.app (.var ⟨29, "twice"⟩) (.int 4))) (.letin ⟨59, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨53, "tens"⟩) (.int 2))) (.letin ⟨60, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨57, "s"⟩)) (.letin ⟨61, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))))) (.app (.app (.var ⟨63, "%loop"⟩) (.var ⟨55, "s"⟩)) (.var ⟨56, "k"⟩))))) (fun _ _ => True) [(⟨53, "tens"⟩, tens₅₃_fn.clos), (⟨29, "twice"⟩, twice₂₉_fn.clos), (⟨14, "count"⟩, count₁₄_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [tens₅₃_fn, twice₂₉_fn, count₁₄_fn]) (.cons (.cons (.cons .nil count₁₄_body) twice₂₉_body) tens₅₃_body) (top1_wp μ)
