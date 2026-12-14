import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 6 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₇ : Int) (s₈ : Int) (n₀ : Int), arg0 = .int i₇ ∧ arg1 = .int s₈ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 100)) ∧ (isSInt32 i₇) ∧ (isSInt32 s₈)
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₁₄ : Int), res = .int result₁₄ ∧ (isSInt32 result₁₄) ∧ (result₁₄ ≥ 0) }
  | _ => none

/-- `let sum n = ...`, with its contract. -/
def sum₁₃_fn : RecFun where
  name := ⟨13, "sum"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "i"⟩ (.int 0) (.letrec ⟨6, "%loop"⟩ ⟨7, "i"⟩ (.lam ⟨8, "s"⟩ (.ite (.binop .lt (.var ⟨7, "i"⟩) (.var ⟨0, "n"⟩)) (.letin ⟨10, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "s"⟩) (.var ⟨7, "i"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨12, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨7, "i"⟩) (.int 1)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨6, "%loop"⟩) (.var ⟨12, "i"⟩)) (.var ⟨10, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨3, "i"⟩ (.var ⟨7, "i"⟩) (.letin ⟨4, "s"⟩ (.var ⟨8, "s"⟩) (.var ⟨4, "s"⟩)))))) (.app (.app (.var ⟨6, "%loop"⟩) (.var ⟨2, "i"⟩)) (.var ⟨1, "s"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) (result₁₄ : Int), arg0 = .int n₀ ∧ res = .int result₁₄ ∧ (isSInt32 result₁₄) ∧ (result₁₄ ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₁₃_body : sum₁₃_fn.BodyOk loopContracts [sum₁₃_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  simp [sum₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₁₃_correct : sum₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [sum₁₃_fn]) (.cons .nil sum₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(sum 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [sum₁₃_fn] (.app (.var ⟨13, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨13, "sum"⟩, sum₁₃_fn.clos)] μ := by
  simp [sum₁₃_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(sum 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨13, "sum"⟩) (.int 10)) (fun _ _ => True) [(⟨13, "sum"⟩, sum₁₃_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [sum₁₃_fn]) (.cons .nil sum₁₃_body) (top1_wp μ)
