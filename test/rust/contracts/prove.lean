import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let twice x = ...`, with its contract. -/
def twice₂_fn : RecFun where
  name := ⟨2, "twice"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨0, "x"⟩) (.int 2)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) («%result₃» : Int), arg0 = .int x₀ ∧ res = .int «%result₃» ∧ (isSInt32 «%result₃») ∧ («%result₃» = (2 * x₀))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂_body : twice₂_fn.BodyOk .none [twice₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] (fun «%result₃» : Int => (isSInt32 «%result₃») ∧ («%result₃» = (2 * x₀)))
    (.allTmp (.eq (.tmp 0) (.mul (.var ⟨0, "x"⟩) (.lit 2))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.and .tt (.and .tt .tt))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) .tt))) (.not (.eq (.tmp 1) (.lit 0)))) .tt)) (.app 0 [(.tmp 0)]))))
    (by decide +kernel) rfl (fun r h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (∀ t0 : Int, (t0 = (x₀ * (2 : Int))) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → (((True ∧ (True ∧ True)) ∧ ((((True ∧ (True ∧ True)) ∧ ((((-2147483648 : Int) ≤ t0) → (True ∧ (True ∧ True))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → True))) ∧ (¬ (t1 = (0 : Int)))) ∧ True)) ∧ (isSInt32 t0) ∧ (t0 = (2 * x₀)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂_correct : twice₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₂_fn]) (.cons .nil twice₂_body) (by simp)

/-- `let max a b = ...`, with its contract. -/
def max₈_fn : RecFun where
  name := ⟨8, "max"⟩
  recursive := false
  x := ⟨4, "a"⟩
  rest := [⟨5, "b"⟩]
  body := (.ite (.binop .gt (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) (.var ⟨4, "a"⟩) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨6, "_"⟩ .unit (.var ⟨5, "b"⟩))))
  ρ := [(⟨2, "twice"⟩, twice₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₄ : Int) (b₅ : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ (isSInt32 a₄) ∧ (isSInt32 b₅) ∧ ((0 ≤ a₄) ∧ (a₄ ≤ 100)) ∧ ((0 ≤ b₅) ∧ (b₅ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₄ : Int) (b₅ : Int) («%result₉» : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ res = .int «%result₉» ∧ (isSInt32 «%result₉») ∧ ((«%result₉» ≥ a₄) ∧ («%result₉» ≥ b₅)) ∧ («%result₉» ≤ 100)
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₈_body : max₈_fn.BodyOk .none [max₈_fn, twice₂_fn] := by
  intro va0 va1 μ ⟨a₄, b₅, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [⟨4, "a"⟩, ⟨5, "b"⟩] (fun «%result₉» : Int => (isSInt32 «%result₉») ∧ ((«%result₉» ≥ a₄) ∧ («%result₉» ≥ b₅)) ∧ («%result₉» ≤ 100))
    (.allTmp (.and (.imp (.lt (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩)) (.eq (.tmp 0) (.var ⟨4, "a"⟩))) (.imp (.not (.lt (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩))) (.eq (.tmp 0) (.var ⟨5, "b"⟩)))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩)) .tt) (.imp (.not (.lt (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩))) (.and .tt (.and .tt .tt))))) (.app 0 [(.tmp 0)])))
    (by decide +kernel) rfl (fun r h => .intro a₄ (.intro b₅ (.intro r (⟨rfl, rfl, rfl, h⟩))))
  kernel_show (∀ t0 : Int, (((b₅ < a₄) → (t0 = a₄)) ∧ ((¬ (b₅ < a₄)) → (t0 = b₅))) → (((True ∧ (True ∧ True)) ∧ (((b₅ < a₄) → True) ∧ ((¬ (b₅ < a₄)) → (True ∧ (True ∧ True))))) ∧ (isSInt32 t0) ∧ ((t0 ≥ a₄) ∧ (t0 ≥ b₅)) ∧ (t0 ≤ 100)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₈_correct : max₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₈_fn, twice₂_fn]) (.cons (.cons .nil twice₂_body) max₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [max₈_fn, twice₂_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨2, "twice"⟩) (.int 3)) (.app (.app (.var ⟨8, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨8, "max"⟩, max₈_fn.clos), (⟨2, "twice"⟩, twice₂_fn.clos)] μ := by
  simp [max₈_fn, twice₂_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨2, "twice"⟩) (.int 3)) (.app (.app (.var ⟨8, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨8, "max"⟩, max₈_fn.clos), (⟨2, "twice"⟩, twice₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [max₈_fn, twice₂_fn]) (.cons (.cons .nil twice₂_body) max₈_body) (top1_wp μ)
