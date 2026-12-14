import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let twice x = ...`, with its contract. -/
def twice₉_fn : RecFun where
  name := ⟨9, "twice"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨7, "x"⟩) (.int 2)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ (isSInt32 x₇) ∧ ((0 ≤ x₇) ∧ (x₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) («%result₁₀» : Int), arg0 = .int x₇ ∧ res = .int «%result₁₀» ∧ (isSInt32 «%result₁₀») ∧ («%result₁₀» = (2 * x₇))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₉_body : twice₉_fn.BodyOk .none [twice₉_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [twice₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₉_correct : twice₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₉_fn]) (.cons .nil twice₉_body) (by simp)

/-- `let max a b = ...`, with its contract. -/
def max₁₅_fn : RecFun where
  name := ⟨15, "max"⟩
  recursive := false
  x := ⟨11, "a"⟩
  rest := [⟨12, "b"⟩]
  body := (.ite (.binop .gt (.var ⟨11, "a"⟩) (.var ⟨12, "b"⟩)) (.var ⟨11, "a"⟩) (.letin ⟨3, "%call"⟩ .unit (.letin ⟨13, "_"⟩ .unit (.var ⟨12, "b"⟩))))
  ρ := [(⟨9, "twice"⟩, twice₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₁₁ : Int) (b₁₂ : Int), arg0 = .int a₁₁ ∧ arg1 = .int b₁₂ ∧ (isSInt32 a₁₁) ∧ (isSInt32 b₁₂) ∧ ((0 ≤ a₁₁) ∧ (a₁₁ ≤ 100)) ∧ ((0 ≤ b₁₂) ∧ (b₁₂ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₁₁ : Int) (b₁₂ : Int) («%result₁₆» : Int), arg0 = .int a₁₁ ∧ arg1 = .int b₁₂ ∧ res = .int «%result₁₆» ∧ (isSInt32 «%result₁₆») ∧ ((«%result₁₆» ≥ a₁₁) ∧ («%result₁₆» ≥ b₁₂)) ∧ («%result₁₆» ≤ 100)
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₁₅_body : max₁₅_fn.BodyOk .none [max₁₅_fn, twice₉_fn] := by
  intro va0 va1 μ ⟨a₁₁, b₁₂, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [max₁₅_fn, twice₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₁₅_correct : max₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₁₅_fn, twice₉_fn]) (.cons (.cons .nil twice₉_body) max₁₅_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [max₁₅_fn, twice₉_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨9, "twice"⟩) (.int 3)) (.app (.app (.var ⟨15, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨15, "max"⟩, max₁₅_fn.clos), (⟨9, "twice"⟩, twice₉_fn.clos)] μ := by
  simp [max₁₅_fn, twice₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨9, "twice"⟩) (.int 3)) (.app (.app (.var ⟨15, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨15, "max"⟩, max₁₅_fn.clos), (⟨9, "twice"⟩, twice₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [max₁₅_fn, twice₉_fn]) (.cons (.cons .nil twice₉_body) max₁₅_body) (top1_wp μ)
