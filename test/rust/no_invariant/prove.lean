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
        | [arg0], _ => ∃ (x₁₁ : Int) (x₇ : Int), arg0 = .int x₁₁ ∧ ρ.lookup ⟨7, "x"⟩ = some (.int x₇) ∧ (isSInt32 x₇) ∧ (isSInt32 x₁₁)
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₁₅» : Int), res = .int «%result₁₅» ∧ (isSInt32 «%result₁₅») ∧ («%result₁₅» ≤ 0) }
  | 19 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (x₂₀ : Int) (x₁₆ : Int), arg0 = .int x₂₀ ∧ ρ.lookup ⟨16, "x"⟩ = some (.int x₁₆) ∧ (isSInt32 x₁₆) ∧ (isSInt32 x₂₀)
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₂₄» : Int), res = .int «%result₂₄» ∧ (isSInt32 «%result₂₄») ∧ ((«%result₂₄» ≤ 0) ∨ («%result₂₄» ≥ 1000)) }
  | _ => none

/-- `let halve x = ...`, with its contract. -/
def halve₁₄_fn : RecFun where
  name := ⟨14, "halve"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letrec ⟨10, "%loop"⟩ ⟨11, "x"⟩ (.ite (.binop .gt (.var ⟨11, "x"⟩) (.int 0)) (.letin ⟨13, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .div (.var ⟨11, "x"⟩) (.int 2)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨10, "%loop"⟩) (.var ⟨13, "x"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨8, "x"⟩ (.var ⟨11, "x"⟩) (.var ⟨8, "x"⟩)))) (.app (.var ⟨10, "%loop"⟩) (.var ⟨7, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ (isSInt32 x₇)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) («%result₁₅» : Int), arg0 = .int x₇ ∧ res = .int «%result₁₅» ∧ (isSInt32 «%result₁₅») ∧ («%result₁₅» ≤ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `halve`. If the proof fails, write one by hand. -/
theorem halve₁₄_body : halve₁₄_fn.BodyOk loopContracts [halve₁₄_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [halve₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `halve` meets its contract: every call of `halve` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem halve₁₄_correct : halve₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [halve₁₄_fn]) (.cons .nil halve₁₄_body) (by simp)

/-- `let grow x = ...`, with its contract. -/
def grow₂₃_fn : RecFun where
  name := ⟨23, "grow"⟩
  recursive := false
  x := ⟨16, "x"⟩
  body := (.letrec ⟨19, "%loop"⟩ ⟨20, "x"⟩ (.ite (.ite (.binop .gt (.var ⟨20, "x"⟩) (.int 0)) (.binop .lt (.var ⟨20, "x"⟩) (.int 1000)) (.bool false)) (.letin ⟨22, "x"⟩ (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨20, "x"⟩) (.int 2)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨19, "%loop"⟩) (.var ⟨22, "x"⟩))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨17, "x"⟩ (.var ⟨20, "x"⟩) (.var ⟨17, "x"⟩)))) (.app (.var ⟨19, "%loop"⟩) (.var ⟨16, "x"⟩)))
  ρ := [(⟨14, "halve"⟩, halve₁₄_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₆ : Int), arg0 = .int x₁₆ ∧ (isSInt32 x₁₆)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₆ : Int) («%result₂₄» : Int), arg0 = .int x₁₆ ∧ res = .int «%result₂₄» ∧ (isSInt32 «%result₂₄») ∧ ((«%result₂₄» ≤ 0) ∨ («%result₂₄» ≥ 1000))
      | _, _, _, _ => False }

/-- The proof obligation of `grow`. If the proof fails, write one by hand. -/
theorem grow₂₃_body : grow₂₃_fn.BodyOk loopContracts [grow₂₃_fn, halve₁₄_fn] := by
  intro va μ ⟨x₁₆, hva, hpre⟩
  subst hva
  simp [grow₂₃_fn, halve₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `grow` meets its contract: every call of `grow` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem grow₂₃_correct : grow₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [grow₂₃_fn, halve₁₄_fn]) (.cons (.cons .nil halve₁₄_body) grow₂₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (halve 37) in (grow 3))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [grow₂₃_fn, halve₁₄_fn] (.letin ⟨25, "_"⟩ (.app (.var ⟨14, "halve"⟩) (.int 37)) (.app (.var ⟨23, "grow"⟩) (.int 3))) (fun _ _ => True) [(⟨23, "grow"⟩, grow₂₃_fn.clos), (⟨14, "halve"⟩, halve₁₄_fn.clos)] μ := by
  simp [grow₂₃_fn, halve₁₄_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(let _ = (halve 37) in (grow 3))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨25, "_"⟩ (.app (.var ⟨14, "halve"⟩) (.int 37)) (.app (.var ⟨23, "grow"⟩) (.int 3))) (fun _ _ => True) [(⟨23, "grow"⟩, grow₂₃_fn.clos), (⟨14, "halve"⟩, halve₁₄_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [grow₂₃_fn, halve₁₄_fn]) (.cons (.cons .nil halve₁₄_body) grow₂₃_body) (top1_wp μ)
