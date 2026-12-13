import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 9 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (x₁₀ : Int) (x₆ : Int), arg0 = .int x₁₀ ∧ ρ.lookup ⟨6, "x"⟩ = some (.int x₆) ∧ (isSInt32 x₆) ∧ (isSInt32 x₁₀)
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₁₄» : Int), res = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») ∧ («%result₁₄» ≤ 0) }
  | 18 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (x₁₉ : Int) (x₁₅ : Int), arg0 = .int x₁₉ ∧ ρ.lookup ⟨15, "x"⟩ = some (.int x₁₅) ∧ (isSInt32 x₁₅) ∧ (isSInt32 x₁₉)
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₂₃» : Int), res = .int «%result₂₃» ∧ (isSInt32 «%result₂₃») ∧ ((«%result₂₃» ≤ 0) ∨ («%result₂₃» ≥ 1000)) }
  | _ => none

/-- `let halve x = ...`, with its contract. -/
def halve₁₃_fn : RecFun where
  name := ⟨13, "halve"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.letrec ⟨9, "%loop"⟩ ⟨10, "x"⟩ (.ite (.binop .gt (.var ⟨10, "x"⟩) (.int 0)) (.letin ⟨12, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨10, "x"⟩) (.int 2)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨9, "%loop"⟩) (.var ⟨12, "x"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨7, "x"⟩ (.var ⟨10, "x"⟩) (.var ⟨7, "x"⟩)))) (.app (.var ⟨9, "%loop"⟩) (.var ⟨6, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ (isSInt32 x₆)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) («%result₁₄» : Int), arg0 = .int x₆ ∧ res = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») ∧ («%result₁₄» ≤ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `halve`. If the proof fails, write one by hand. -/
theorem halve₁₃_body : halve₁₃_fn.BodyOk loopContracts [halve₁₃_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [halve₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `halve` meets its contract: every call of `halve` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem halve₁₃_correct : halve₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [halve₁₃_fn]) (.cons .nil halve₁₃_body) (by simp)

/-- `let grow x = ...`, with its contract. -/
def grow₂₂_fn : RecFun where
  name := ⟨22, "grow"⟩
  recursive := false
  x := ⟨15, "x"⟩
  body := (.letrec ⟨18, "%loop"⟩ ⟨19, "x"⟩ (.ite (.ite (.binop .gt (.var ⟨19, "x"⟩) (.int 0)) (.binop .lt (.var ⟨19, "x"⟩) (.int 1000)) (.bool false)) (.letin ⟨21, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨19, "x"⟩) (.int 2)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨18, "%loop"⟩) (.var ⟨21, "x"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨16, "x"⟩ (.var ⟨19, "x"⟩) (.var ⟨16, "x"⟩)))) (.app (.var ⟨18, "%loop"⟩) (.var ⟨15, "x"⟩)))
  ρ := [(⟨13, "halve"⟩, halve₁₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₅ : Int), arg0 = .int x₁₅ ∧ (isSInt32 x₁₅)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₅ : Int) («%result₂₃» : Int), arg0 = .int x₁₅ ∧ res = .int «%result₂₃» ∧ (isSInt32 «%result₂₃») ∧ ((«%result₂₃» ≤ 0) ∨ («%result₂₃» ≥ 1000))
      | _, _, _, _ => False }

/-- The proof obligation of `grow`. If the proof fails, write one by hand. -/
theorem grow₂₂_body : grow₂₂_fn.BodyOk loopContracts [grow₂₂_fn, halve₁₃_fn] := by
  intro va μ ⟨x₁₅, hva, hpre⟩
  subst hva
  simp [grow₂₂_fn, halve₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `grow` meets its contract: every call of `grow` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem grow₂₂_correct : grow₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [grow₂₂_fn, halve₁₃_fn]) (.cons (.cons .nil halve₁₃_body) grow₂₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (halve 37) in (grow 3))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [grow₂₂_fn, halve₁₃_fn] (.letin ⟨24, "_"⟩ (.app (.var ⟨13, "halve"⟩) (.int 37)) (.app (.var ⟨22, "grow"⟩) (.int 3))) (fun _ _ => True) [(⟨22, "grow"⟩, grow₂₂_fn.clos), (⟨13, "halve"⟩, halve₁₃_fn.clos)] μ := by
  simp [grow₂₂_fn, halve₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let _ = (halve 37) in (grow 3))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨24, "_"⟩ (.app (.var ⟨13, "halve"⟩) (.int 37)) (.app (.var ⟨22, "grow"⟩) (.int 3))) (fun _ _ => True) [(⟨22, "grow"⟩, grow₂₂_fn.clos), (⟨13, "halve"⟩, halve₁₃_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [grow₂₂_fn, halve₁₃_fn]) (.cons (.cons .nil halve₁₃_body) grow₂₂_body) (top1_wp μ)
