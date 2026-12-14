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
        | [arg0], _ => ∃ (x₁₂ : Int) (x₈ : Int), arg0 = .int x₁₂ ∧ ρ.lookup ⟨8, "x"⟩ = some (.int x₈) ∧ (isSInt32 x₈) ∧ (isSInt32 x₁₂)
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₁₆» : Int), res = .int «%result₁₆» ∧ (isSInt32 «%result₁₆») ∧ («%result₁₆» ≤ 0) }
  | 20 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (x₂₁ : Int) (x₁₇ : Int), arg0 = .int x₂₁ ∧ ρ.lookup ⟨17, "x"⟩ = some (.int x₁₇) ∧ (isSInt32 x₁₇) ∧ (isSInt32 x₂₁)
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₂₅» : Int), res = .int «%result₂₅» ∧ (isSInt32 «%result₂₅») ∧ ((«%result₂₅» ≤ 0) ∨ («%result₂₅» ≥ 1000)) }
  | _ => none

/-- `let halve x = ...`, with its contract. -/
def halve₁₅_fn : RecFun where
  name := ⟨15, "halve"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letrec ⟨11, "%loop"⟩ ⟨12, "x"⟩ (.ite (.binop .gt (.var ⟨12, "x"⟩) (.int 0)) (.letin ⟨14, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨12, "x"⟩) (.int 2)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨14, "x"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨9, "x"⟩ (.var ⟨12, "x"⟩) (.var ⟨9, "x"⟩)))) (.app (.var ⟨11, "%loop"⟩) (.var ⟨8, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (isSInt32 x₈)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) («%result₁₆» : Int), arg0 = .int x₈ ∧ res = .int «%result₁₆» ∧ (isSInt32 «%result₁₆») ∧ («%result₁₆» ≤ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `halve`. If the proof fails, write one by hand. -/
theorem halve₁₅_body : halve₁₅_fn.BodyOk loopContracts [halve₁₅_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [halve₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `halve` meets its contract: every call of `halve` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem halve₁₅_correct : halve₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [halve₁₅_fn]) (.cons .nil halve₁₅_body) (by simp)

/-- `let grow x = ...`, with its contract. -/
def grow₂₄_fn : RecFun where
  name := ⟨24, "grow"⟩
  recursive := false
  x := ⟨17, "x"⟩
  body := (.letrec ⟨20, "%loop"⟩ ⟨21, "x"⟩ (.ite (.ite (.binop .gt (.var ⟨21, "x"⟩) (.int 0)) (.binop .lt (.var ⟨21, "x"⟩) (.int 1000)) (.bool false)) (.letin ⟨23, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨21, "x"⟩) (.int 2)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨20, "%loop"⟩) (.var ⟨23, "x"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨18, "x"⟩ (.var ⟨21, "x"⟩) (.var ⟨18, "x"⟩)))) (.app (.var ⟨20, "%loop"⟩) (.var ⟨17, "x"⟩)))
  ρ := [(⟨15, "halve"⟩, halve₁₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₇ : Int), arg0 = .int x₁₇ ∧ (isSInt32 x₁₇)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₇ : Int) («%result₂₅» : Int), arg0 = .int x₁₇ ∧ res = .int «%result₂₅» ∧ (isSInt32 «%result₂₅») ∧ ((«%result₂₅» ≤ 0) ∨ («%result₂₅» ≥ 1000))
      | _, _, _, _ => False }

/-- The proof obligation of `grow`. If the proof fails, write one by hand. -/
theorem grow₂₄_body : grow₂₄_fn.BodyOk loopContracts [grow₂₄_fn, halve₁₅_fn] := by
  intro va μ ⟨x₁₇, hva, hpre⟩
  subst hva
  simp [grow₂₄_fn, halve₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `grow` meets its contract: every call of `grow` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem grow₂₄_correct : grow₂₄_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [grow₂₄_fn, halve₁₅_fn]) (.cons (.cons .nil halve₁₅_body) grow₂₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (halve 37) in (grow 3))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [grow₂₄_fn, halve₁₅_fn] (.letin ⟨26, "_"⟩ (.app (.var ⟨15, "halve"⟩) (.int 37)) (.app (.var ⟨24, "grow"⟩) (.int 3))) (fun _ _ => True) [(⟨24, "grow"⟩, grow₂₄_fn.clos), (⟨15, "halve"⟩, halve₁₅_fn.clos)] μ := by
  simp [grow₂₄_fn, halve₁₅_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let _ = (halve 37) in (grow 3))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨26, "_"⟩ (.app (.var ⟨15, "halve"⟩) (.int 37)) (.app (.var ⟨24, "grow"⟩) (.int 3))) (fun _ _ => True) [(⟨24, "grow"⟩, grow₂₄_fn.clos), (⟨15, "halve"⟩, halve₁₅_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [grow₂₄_fn, halve₁₅_fn]) (.cons (.cons .nil halve₁₅_body) grow₂₄_body) (top1_wp μ)
