import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let twice x = ...`, with its contract. -/
def twice₈_fn : RecFun where
  name := ⟨8, "twice"⟩
  recursive := false
  x := ⟨6, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨6, "x"⟩) (.int 2)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₆ : Int), arg0 = .int x₆ ∧ (isSInt32 x₆) ∧ ((0 ≤ x₆) ∧ (x₆ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₆ : Int) («%result₉» : Int), arg0 = .int x₆ ∧ res = .int «%result₉» ∧ (isSInt32 «%result₉») ∧ («%result₉» = (2 * x₆))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₈_body : twice₈_fn.BodyOk .none [twice₈_fn] := by
  intro va μ ⟨x₆, hva, hpre⟩
  subst hva
  simp [twice₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₈_correct : twice₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₈_fn]) (.cons .nil twice₈_body) (by simp)

/-- `let max a b = ...`, with its contract. -/
def max₁₄_fn : RecFun where
  name := ⟨14, "max"⟩
  recursive := false
  x := ⟨10, "a"⟩
  rest := [⟨11, "b"⟩]
  body := (.ite (.binop .gt (.var ⟨10, "a"⟩) (.var ⟨11, "b"⟩)) (.var ⟨10, "a"⟩) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨12, "_"⟩ .unit (.var ⟨11, "b"⟩))))
  ρ := [(⟨8, "twice"⟩, twice₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₁₀ : Int) (b₁₁ : Int), arg0 = .int a₁₀ ∧ arg1 = .int b₁₁ ∧ (isSInt32 a₁₀) ∧ (isSInt32 b₁₁) ∧ ((0 ≤ a₁₀) ∧ (a₁₀ ≤ 100)) ∧ ((0 ≤ b₁₁) ∧ (b₁₁ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₁₀ : Int) (b₁₁ : Int) («%result₁₅» : Int), arg0 = .int a₁₀ ∧ arg1 = .int b₁₁ ∧ res = .int «%result₁₅» ∧ (isSInt32 «%result₁₅») ∧ ((«%result₁₅» ≥ a₁₀) ∧ («%result₁₅» ≥ b₁₁)) ∧ («%result₁₅» ≤ 100)
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₁₄_body : max₁₄_fn.BodyOk .none [max₁₄_fn, twice₈_fn] := by
  intro va0 va1 μ ⟨a₁₀, b₁₁, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [max₁₄_fn, twice₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₁₄_correct : max₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₁₄_fn, twice₈_fn]) (.cons (.cons .nil twice₈_body) max₁₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [max₁₄_fn, twice₈_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨8, "twice"⟩) (.int 3)) (.app (.app (.var ⟨14, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨14, "max"⟩, max₁₄_fn.clos), (⟨8, "twice"⟩, twice₈_fn.clos)] μ := by
  simp [max₁₄_fn, twice₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨8, "twice"⟩) (.int 3)) (.app (.app (.var ⟨14, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨14, "max"⟩, max₁₄_fn.clos), (⟨8, "twice"⟩, twice₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [max₁₄_fn, twice₈_fn]) (.cons (.cons .nil twice₈_body) max₁₄_body) (top1_wp μ)
