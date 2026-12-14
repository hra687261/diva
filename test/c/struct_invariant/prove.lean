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
        | [arg0], _ => ∃ (c₁₃_0 : Int) (c₁₃_1 : Int) (n₈ : Int), arg0 = .record [.int c₁₃_0, .int c₁₃_1] ∧ ρ.lookup ⟨8, "n"⟩ = some (.int n₈) ∧ isSInt32 c₁₃_0 ∧ isSInt32 c₁₃_1 ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 1000)) ∧ ((0 ≤ c₁₃_0) ∧ (c₁₃_0 ≤ n₈)) ∧ (c₁₃_1 = (2 * c₁₃_0))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₈ : Int) (result₁₉ : Int), ρ.lookup ⟨8, "n"⟩ = some (.int n₈) ∧ res = .int result₁₉ ∧ (isSInt32 result₁₉) ∧ (result₁₉ = (2 * n₈)) }
  | _ => none

/-- `let twice n = ...`, with its contract. -/
def twice₁₈_fn : RecFun where
  name := ⟨18, "twice"⟩
  recursive := false
  x := ⟨8, "n"⟩
  body := (.letin ⟨9, "c"⟩ (.record [(.int 0), (.int 0)]) (.letrec ⟨12, "%loop"⟩ ⟨13, "c"⟩ (.ite (.binop .lt (.field (.var ⟨13, "c"⟩) 0) (.var ⟨8, "n"⟩)) (.letin ⟨15, "c"⟩ (.setField (.var ⟨13, "c"⟩) 1 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨13, "c"⟩) 1) (.int 2)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.letin ⟨17, "c"⟩ (.setField (.var ⟨15, "c"⟩) 0 (.letin ⟨4, "%r"⟩ (.binop .add (.field (.var ⟨15, "c"⟩) 0) (.int 1)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨17, "c"⟩)))) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨10, "c"⟩ (.var ⟨13, "c"⟩) (.field (.var ⟨10, "c"⟩) 1)))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨9, "c"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ (isSInt32 n₈) ∧ ((0 ≤ n₈) ∧ (n₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) (result₁₉ : Int), arg0 = .int n₈ ∧ res = .int result₁₉ ∧ (isSInt32 result₁₉) ∧ (result₁₉ = (2 * n₈))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₈_body : twice₁₈_fn.BodyOk loopContracts [twice₁₈_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  simp [twice₁₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₈_correct : twice₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₈_fn]) (.cons .nil twice₁₈_body) (by simp)

/-- The proof obligation of the top-level expression `(twice 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₈_fn] (.app (.var ⟨18, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨18, "twice"⟩, twice₁₈_fn.clos)] μ := by
  simp [twice₁₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_omega

/-- The top-level expression `(twice 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨18, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨18, "twice"⟩, twice₁₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₈_fn]) (.cons .nil twice₁₈_body) (top1_wp μ)
