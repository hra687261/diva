import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let twice x = ...`, with its contract. -/
def twice₁₀_fn : RecFun where
  name := ⟨10, "twice"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨8, "x"⟩) (.int 2)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (isSInt32 x₈) ∧ ((0 ≤ x₈) ∧ (x₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) («%result₁₁» : Int), arg0 = .int x₈ ∧ res = .int «%result₁₁» ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = (2 * x₈))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₀_body : twice₁₀_fn.BodyOk .none [twice₁₀_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  simp [twice₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₀_correct : twice₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₁₀_fn]) (.cons .nil twice₁₀_body) (by simp)

/-- `let max a b = ...`, with its contract. -/
def max₁₆_fn : RecFun where
  name := ⟨16, "max"⟩
  recursive := false
  x := ⟨12, "a"⟩
  rest := [⟨13, "b"⟩]
  body := (.ite (.binop .gt (.var ⟨12, "a"⟩) (.var ⟨13, "b"⟩)) (.var ⟨12, "a"⟩) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨14, "_"⟩ .unit (.var ⟨13, "b"⟩))))
  ρ := [(⟨10, "twice"⟩, twice₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₁₂ : Int) (b₁₃ : Int), arg0 = .int a₁₂ ∧ arg1 = .int b₁₃ ∧ (isSInt32 a₁₂) ∧ (isSInt32 b₁₃) ∧ ((0 ≤ a₁₂) ∧ (a₁₂ ≤ 100)) ∧ ((0 ≤ b₁₃) ∧ (b₁₃ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₁₂ : Int) (b₁₃ : Int) («%result₁₇» : Int), arg0 = .int a₁₂ ∧ arg1 = .int b₁₃ ∧ res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ ((«%result₁₇» ≥ a₁₂) ∧ («%result₁₇» ≥ b₁₃)) ∧ («%result₁₇» ≤ 100)
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₁₆_body : max₁₆_fn.BodyOk .none [max₁₆_fn, twice₁₀_fn] := by
  intro va0 va1 μ ⟨a₁₂, b₁₃, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [max₁₆_fn, twice₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₁₆_correct : max₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₁₆_fn, twice₁₀_fn]) (.cons (.cons .nil twice₁₀_body) max₁₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [max₁₆_fn, twice₁₀_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨10, "twice"⟩) (.int 3)) (.app (.app (.var ⟨16, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨16, "max"⟩, max₁₆_fn.clos), (⟨10, "twice"⟩, twice₁₀_fn.clos)] μ := by
  simp [max₁₆_fn, twice₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨10, "twice"⟩) (.int 3)) (.app (.app (.var ⟨16, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨16, "max"⟩, max₁₆_fn.clos), (⟨10, "twice"⟩, twice₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [max₁₆_fn, twice₁₀_fn]) (.cons (.cons .nil twice₁₀_body) max₁₆_body) (top1_wp μ)
