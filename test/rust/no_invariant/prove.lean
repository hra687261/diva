import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 3 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (x₄ : Int) (x₀ : Int), arg0 = .int x₄ ∧ ρ.lookup ⟨0, "x"⟩ = some (.int x₀) ∧ (isSInt32 x₀) ∧ (isSInt32 x₄)
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₈» : Int), res = .int «%result₈» ∧ (isSInt32 «%result₈») ∧ («%result₈» ≤ 0) }
  | 12 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (x₁₃ : Int) (x₉ : Int), arg0 = .int x₁₃ ∧ ρ.lookup ⟨9, "x"⟩ = some (.int x₉) ∧ (isSInt32 x₉) ∧ (isSInt32 x₁₃)
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₁₇» : Int), res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ ((«%result₁₇» ≤ 0) ∨ («%result₁₇» ≥ 1000)) }
  | _ => none

/-- `let halve x = ...`, with its contract. -/
def halve₇_fn : RecFun where
  name := ⟨7, "halve"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letrec ⟨3, "%loop"⟩ ⟨4, "x"⟩ (.ite (.binop .gt (.var ⟨4, "x"⟩) (.int 0)) (.letin ⟨6, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .div (.var ⟨4, "x"⟩) (.int 2)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨3, "%loop"⟩) (.var ⟨6, "x"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨1, "x"⟩ (.var ⟨4, "x"⟩) (.var ⟨1, "x"⟩)))) (.app (.var ⟨3, "%loop"⟩) (.var ⟨0, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) («%result₈» : Int), arg0 = .int x₀ ∧ res = .int «%result₈» ∧ (isSInt32 «%result₈») ∧ («%result₈» ≤ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `halve`. If the proof fails, write one by hand. -/
theorem halve₇_body : halve₇_fn.BodyOk loopContracts [halve₇_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  simp [halve₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `halve` meets its contract: every call of `halve` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem halve₇_correct : halve₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [halve₇_fn]) (.cons .nil halve₇_body) (by simp)

/-- `let grow x = ...`, with its contract. -/
def grow₁₆_fn : RecFun where
  name := ⟨16, "grow"⟩
  recursive := false
  x := ⟨9, "x"⟩
  body := (.letrec ⟨12, "%loop"⟩ ⟨13, "x"⟩ (.ite (.ite (.binop .gt (.var ⟨13, "x"⟩) (.int 0)) (.binop .lt (.var ⟨13, "x"⟩) (.int 1000)) (.bool false)) (.letin ⟨15, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨13, "x"⟩) (.int 2)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨15, "x"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨10, "x"⟩ (.var ⟨13, "x"⟩) (.var ⟨10, "x"⟩)))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨9, "x"⟩)))
  ρ := [(⟨7, "halve"⟩, halve₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₉ : Int), arg0 = .int x₉ ∧ (isSInt32 x₉)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₉ : Int) («%result₁₇» : Int), arg0 = .int x₉ ∧ res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ ((«%result₁₇» ≤ 0) ∨ («%result₁₇» ≥ 1000))
      | _, _, _, _ => False }

/-- The proof obligation of `grow`. If the proof fails, write one by hand. -/
theorem grow₁₆_body : grow₁₆_fn.BodyOk loopContracts [grow₁₆_fn, halve₇_fn] := by
  intro va μ ⟨x₉, hva, hpre⟩
  subst hva
  simp [grow₁₆_fn, halve₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `grow` meets its contract: every call of `grow` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem grow₁₆_correct : grow₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [grow₁₆_fn, halve₇_fn]) (.cons (.cons .nil halve₇_body) grow₁₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (halve 37) in (grow 3))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [grow₁₆_fn, halve₇_fn] (.letin ⟨18, "_"⟩ (.app (.var ⟨7, "halve"⟩) (.int 37)) (.app (.var ⟨16, "grow"⟩) (.int 3))) (fun _ _ => True) [(⟨16, "grow"⟩, grow₁₆_fn.clos), (⟨7, "halve"⟩, halve₇_fn.clos)] μ := by
  simp [grow₁₆_fn, halve₇_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let _ = (halve 37) in (grow 3))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨18, "_"⟩ (.app (.var ⟨7, "halve"⟩) (.int 37)) (.app (.var ⟨16, "grow"⟩) (.int 3))) (fun _ _ => True) [(⟨16, "grow"⟩, grow₁₆_fn.clos), (⟨7, "halve"⟩, halve₇_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [grow₁₆_fn, halve₇_fn]) (.cons (.cons .nil halve₇_body) grow₁₆_body) (top1_wp μ)
