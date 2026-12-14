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
def max₁₄_fn : RecFun where
  name := ⟨14, "max"⟩
  recursive := false
  x := ⟨12, "a"⟩
  rest := [⟨13, "b"⟩]
  body := (.ite (.binop .gt (.var ⟨12, "a"⟩) (.var ⟨13, "b"⟩)) (.var ⟨12, "a"⟩) (.var ⟨13, "b"⟩))
  ρ := [(⟨10, "twice"⟩, twice₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₁₂ : Int) (b₁₃ : Int), arg0 = .int a₁₂ ∧ arg1 = .int b₁₃ ∧ (isSInt32 a₁₂) ∧ (isSInt32 b₁₃) ∧ ((0 ≤ a₁₂) ∧ (a₁₂ ≤ 100)) ∧ ((0 ≤ b₁₃) ∧ (b₁₃ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₁₂ : Int) (b₁₃ : Int) («%result₁₅» : Int), arg0 = .int a₁₂ ∧ arg1 = .int b₁₃ ∧ res = .int «%result₁₅» ∧ (isSInt32 «%result₁₅») ∧ ((«%result₁₅» ≥ a₁₂) ∧ («%result₁₅» ≥ b₁₃)) ∧ («%result₁₅» ≤ 100)
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₁₄_body : max₁₄_fn.BodyOk .none [max₁₄_fn, twice₁₀_fn] := by
  intro va0 va1 μ ⟨a₁₂, b₁₃, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [max₁₄_fn, twice₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₁₄_correct : max₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₁₄_fn, twice₁₀_fn]) (.cons (.cons .nil twice₁₀_body) max₁₄_body) (by simp)

/-- `let rec sum n = ...`, with its contract. -/
def sum₁₆_fn : RecFun where
  name := ⟨16, "sum"⟩
  recursive := true
  x := ⟨17, "n"⟩
  body := (.ite (.binop .eq (.var ⟨17, "n"⟩) (.int 0)) (.int 0) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨17, "n"⟩) (.app (.var ⟨16, "sum"⟩) (.letin ⟨4, "%r"⟩ (.binop .sub (.var ⟨17, "n"⟩) (.int 1)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨14, "max"⟩, max₁₄_fn.clos), (⟨10, "twice"⟩, twice₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₇ : Int), arg0 = .int n₁₇ ∧ (isSInt32 n₁₇) ∧ ((0 ≤ n₁₇) ∧ (n₁₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₇ : Int) («%result₂₀» : Int), arg0 = .int n₁₇ ∧ res = .int «%result₂₀» ∧ (isSInt32 «%result₂₀») ∧ ((0 ≤ «%result₂₀») ∧ («%result₂₀» ≤ (1000 * n₁₇)))
      | _, _, _, _ => False }

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₁₆_body : sum₁₆_fn.BodyOk .none [sum₁₆_fn, max₁₄_fn, twice₁₀_fn] := by
  intro va μ ⟨n₁₇, hva, hpre⟩
  subst hva
  simp [sum₁₆_fn, max₁₄_fn, twice₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₁₆_correct : sum₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₁₆_fn, max₁₄_fn, twice₁₀_fn]) (.cons (.cons (.cons .nil twice₁₀_body) max₁₄_body) sum₁₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (sum 3)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum₁₆_fn, max₁₄_fn, twice₁₀_fn] (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨10, "twice"⟩) (.int 3)) (.app (.app (.var ⟨14, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨16, "sum"⟩) (.int 3))) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨16, "sum"⟩, sum₁₆_fn.clos), (⟨14, "max"⟩, max₁₄_fn.clos), (⟨10, "twice"⟩, twice₁₀_fn.clos)] μ := by
  simp [sum₁₆_fn, max₁₄_fn, twice₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (sum 3)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.app (.var ⟨10, "twice"⟩) (.int 3)) (.app (.app (.var ⟨14, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.app (.var ⟨16, "sum"⟩) (.int 3))) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨16, "sum"⟩, sum₁₆_fn.clos), (⟨14, "max"⟩, max₁₄_fn.clos), (⟨10, "twice"⟩, twice₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₁₆_fn, max₁₄_fn, twice₁₀_fn]) (.cons (.cons (.cons .nil twice₁₀_body) max₁₄_body) sum₁₆_body) (top1_wp μ)
