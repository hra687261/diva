import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `twice`. -/
def twice₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₀ : Int) («%result₃» : Int), μ <+: μ' ∧ arg0 = .int x₀ ∧ res = .int «%result₃» ∧ (isSInt32 «%result₃») ∧ («%result₃» = (2 * x₀))
      | _, _, _, _ => False }

/-- `let twice x = ...`, with its contract. -/
def twice₂_fn : RecFun where
  name := ⟨2, "twice"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨0, "x"⟩) (.int 2)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := twice₂_spec

/-- The result of `twice` is an integer. -/
theorem twice₂_gives : twice₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [twice₂_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂_body : twice₂_fn.BodyOk .none [twice₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨0, "x"⟩, .int)] []
    (fun («%result₃_v» : Value) (μ' : Store) => ∃ («%result₃» : Int), «%result₃_v» = .int «%result₃» ∧ μ <+: μ' ∧ (isSInt32 «%result₃») ∧ («%result₃» = (2 * x₀)))
    [(⟨2, "twice"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.mul (.var ⟨0, "x"⟩) (.lit 2))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.post .init [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₃», hres, hf0, h⟩ => .intro x₀ (.intro «%result₃» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ * (2 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ («%result₃» : Int), (Value.int t0) = .int «%result₃» ∧ μ <+: μ ∧ (isSInt32 «%result₃») ∧ («%result₃» = (2 * x₀))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂_correct : twice₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₂_fn]) (.cons .nil twice₂_body) (by simp)

/-- The contract of `max`. -/
def max₈_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₄ : Int) (b₅ : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ (isSInt32 a₄) ∧ (isSInt32 b₅) ∧ ((0 ≤ a₄) ∧ (a₄ ≤ 100)) ∧ ((0 ≤ b₅) ∧ (b₅ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0, arg1], μ, res, μ' => ∃ (a₄ : Int) (b₅ : Int) («%result₉» : Int), μ <+: μ' ∧ arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ res = .int «%result₉» ∧ (isSInt32 «%result₉») ∧ ((«%result₉» ≥ a₄) ∧ («%result₉» ≥ b₅)) ∧ («%result₉» ≤ 100)
      | _, _, _, _ => False }

/-- `let max a b = ...`, with its contract. -/
def max₈_fn : RecFun where
  name := ⟨8, "max"⟩
  recursive := false
  x := ⟨4, "a"⟩
  rest := [⟨5, "b"⟩]
  body := (.ite (.binop .gt (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) (.var ⟨4, "a"⟩) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨6, "_"⟩ .unit (.var ⟨5, "b"⟩))))
  ρ := [(⟨2, "twice"⟩, twice₂_fn.clos)]
  spec := max₈_spec

/-- The result of `max` is an integer. -/
theorem max₈_gives : max₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [max₈_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₈_body : max₈_fn.BodyOk .none [max₈_fn, twice₂_fn] := by
  intro va0 va1 μ ⟨a₄, b₅, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [(⟨4, "a"⟩, .int), (⟨5, "b"⟩, .int)] []
    (fun («%result₉_v» : Value) (μ' : Store) => ∃ («%result₉» : Int), «%result₉_v» = .int «%result₉» ∧ μ <+: μ' ∧ (isSInt32 «%result₉») ∧ ((«%result₉» ≥ a₄) ∧ («%result₉» ≥ b₅)) ∧ («%result₉» ≤ 100))
    [(⟨8, "max"⟩, none), (⟨2, "twice"⟩, none)] [] [] true
    (.forall_ .int (.and (.imp (.lt (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩)) (.eq (.tmp 0) (.var ⟨4, "a"⟩))) (.imp (.not (.lt (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩))) (.eq (.tmp 0) (.var ⟨5, "b"⟩)))) (.post .init [(.int (.tmp 0))]))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₉», hres, hf0, h⟩ => .intro a₄ (.intro b₅ (.intro «%result₉» (⟨hf0, rfl, rfl, hres, h⟩))))
  kernel_show ((∀ t0 : Int, (((b₅ < a₄) → (t0 = a₄)) ∧ ((¬ (b₅ < a₄)) → (t0 = b₅))) → (∃ («%result₉» : Int), (Value.int t0) = .int «%result₉» ∧ μ <+: μ ∧ (isSInt32 «%result₉») ∧ ((«%result₉» ≥ a₄) ∧ («%result₉» ≥ b₅)) ∧ («%result₉» ≤ 100))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₈_correct : max₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₈_fn, twice₂_fn]) (.cons (.cons .nil twice₂_body) max₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [max₈_fn, twice₂_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨2, "twice"⟩) (.int 3)) (.app (.app (.var ⟨8, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨8, "max"⟩, max₈_fn.clos), (⟨2, "twice"⟩, twice₂_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨8, "max"⟩, some ⟨2, [], .int⟩), (⟨2, "twice"⟩, some ⟨1, [], .int⟩)] [] []
    (.and (.pre ⟨2, "twice"⟩ [(.int (.lit 3))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨2, "twice"⟩ [(.int (.lit 3))] .init (.int (.tmp 0)) (.tmp 1)) (.and (.pre ⟨8, "max"⟩ [(.int (.lit 1)), (.int (.lit 2))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨8, "max"⟩ [(.int (.lit 1)), (.int (.lit 2))] (.tmp 1) (.int (.tmp 2)) (.tmp 3)) (.forall_ .int (.eq (.tmp 4) (.add (.tmp 0) (.tmp 2))) (.and (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647))) (.post (.tmp 3) [])))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, max₈_gives⟩, rfl, ⟨rfl, rfl, rfl, twice₂_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((twice₂_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (twice₂_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → ((max₈_spec.pre [(Value.int (1 : Int)), (Value.int (2 : Int))] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (max₈_spec.post [(Value.int (1 : Int)), (Value.int (2 : Int))] (t1) (Value.int t2) (t3)) → (∀ t4 : Int, (t4 = (t0 + t2)) → ((((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int))) ∧ True))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, max₈_spec, twice₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨2, "twice"⟩) (.int 3)) (.app (.app (.var ⟨8, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨8, "max"⟩, max₈_fn.clos), (⟨2, "twice"⟩, twice₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [max₈_fn, twice₂_fn]) (.cons (.cons .nil twice₂_body) max₈_body) (top1_wp μ)
