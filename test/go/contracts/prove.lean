import Diva.Verify.Vc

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
      | [arg0], _, res, _ => ∃ (x₀ : Int) («%result₃» : Int), arg0 = .int x₀ ∧ res = .int «%result₃» ∧ (isSInt32 «%result₃») ∧ («%result₃» = (2 * x₀))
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
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂_body : twice₂_fn.BodyOk .none [twice₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] [] []
    (fun («%result₃_v» : Value) (μ' : Store) => ∃ («%result₃» : Int), «%result₃_v» = .int «%result₃» ∧ (isSInt32 «%result₃») ∧ («%result₃» = (2 * x₀)))
    [(⟨2, "twice"⟩, none)] [.value] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.mul (.var ⟨0, "x"⟩) (.lit 2))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.post .init [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₃», hres, h⟩ => .intro x₀ (.intro «%result₃» (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ * (2 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ («%result₃» : Int), (Value.int t0) = .int «%result₃» ∧ (isSInt32 «%result₃») ∧ («%result₃» = (2 * x₀))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂_correct : twice₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₂_fn]) (.cons .nil twice₂_body) (by simp)

/-- The contract of `max`. -/
def max₆_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₄ : Int) (b₅ : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ (isSInt32 a₄) ∧ (isSInt32 b₅) ∧ ((0 ≤ a₄) ∧ (a₄ ≤ 100)) ∧ ((0 ≤ b₅) ∧ (b₅ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₄ : Int) (b₅ : Int) («%result₇» : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ res = .int «%result₇» ∧ (isSInt32 «%result₇») ∧ ((«%result₇» ≥ a₄) ∧ («%result₇» ≥ b₅)) ∧ («%result₇» ≤ 100)
      | _, _, _, _ => False }

/-- `let max a b = ...`, with its contract. -/
def max₆_fn : RecFun where
  name := ⟨6, "max"⟩
  recursive := false
  x := ⟨4, "a"⟩
  rest := [⟨5, "b"⟩]
  body := (.ite (.binop .gt (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩))
  ρ := [(⟨2, "twice"⟩, twice₂_fn.clos)]
  spec := max₆_spec

/-- The result of `max` is an integer. -/
theorem max₆_gives : max₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [max₆_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₆_body : max₆_fn.BodyOk .none [max₆_fn, twice₂_fn] := by
  intro va0 va1 μ ⟨a₄, b₅, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [⟨4, "a"⟩, ⟨5, "b"⟩] [] [] []
    (fun («%result₇_v» : Value) (μ' : Store) => ∃ («%result₇» : Int), «%result₇_v» = .int «%result₇» ∧ (isSInt32 «%result₇») ∧ ((«%result₇» ≥ a₄) ∧ («%result₇» ≥ b₅)) ∧ («%result₇» ≤ 100))
    [(⟨6, "max"⟩, none), (⟨2, "twice"⟩, none)] [.value, .value] [] [] true
    (.forall_ .int (.and (.imp (.lt (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩)) (.eq (.tmp 0) (.var ⟨4, "a"⟩))) (.imp (.not (.lt (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩))) (.eq (.tmp 0) (.var ⟨5, "b"⟩)))) (.post .init [(.int (.tmp 0))]))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₇», hres, h⟩ => .intro a₄ (.intro b₅ (.intro «%result₇» (⟨rfl, rfl, hres, h⟩))))
  kernel_show ((∀ t0 : Int, (((b₅ < a₄) → (t0 = a₄)) ∧ ((¬ (b₅ < a₄)) → (t0 = b₅))) → (∃ («%result₇» : Int), (Value.int t0) = .int «%result₇» ∧ (isSInt32 «%result₇») ∧ ((«%result₇» ≥ a₄) ∧ («%result₇» ≥ b₅)) ∧ («%result₇» ≤ 100))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₆_correct : max₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₆_fn, twice₂_fn]) (.cons (.cons .nil twice₂_body) max₆_body) (by simp)

/-- The contract of `sum`. -/
def sum₈_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (n₉ : Int), arg0 = .int n₉ ∧ (isSInt32 n₉) ∧ ((0 ≤ n₉) ∧ (n₉ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₉ : Int) («%result₁₂» : Int), arg0 = .int n₉ ∧ res = .int «%result₁₂» ∧ (isSInt32 «%result₁₂») ∧ ((0 ≤ «%result₁₂») ∧ («%result₁₂» ≤ (1000 * n₉)))
      | _, _, _, _ => False }

/-- `let rec sum n = ...`, with its contract. -/
def sum₈_fn : RecFun where
  name := ⟨8, "sum"⟩
  recursive := true
  x := ⟨9, "n"⟩
  body := (.ite (.binop .eq (.var ⟨9, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨9, "n"⟩) (.app (.var ⟨8, "sum"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨9, "n"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨6, "max"⟩, max₆_fn.clos), (⟨2, "twice"⟩, twice₂_fn.clos)]
  spec := sum₈_spec

/-- The result of `sum` is an integer. -/
theorem sum₈_gives : sum₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sum₈_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₈_body : sum₈_fn.BodyOk .none [sum₈_fn, max₆_fn, twice₂_fn] := by
  intro va μ ⟨n₉, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨9, "n"⟩] [] [] []
    (fun («%result₁₂_v» : Value) (μ' : Store) => ∃ («%result₁₂» : Int), «%result₁₂_v» = .int «%result₁₂» ∧ (isSInt32 «%result₁₂») ∧ ((0 ≤ «%result₁₂») ∧ («%result₁₂» ≤ (1000 * n₉))))
    [(⟨8, "sum"⟩, some 1), (⟨6, "max"⟩, none), (⟨2, "twice"⟩, none)] [.int, .value, .value] [] [] true
    (.forall_ .int (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨9, "n"⟩) (.lit 1)))) (.and (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647)))) (.and (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.pre 0 [(.int (.tmp 0))] .init)) (.forall_ .int .tt (.forall_ .store (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.postOf 0 [(.int (.tmp 0))] .init (.int (.tmp 1)) (.tmp 2))) (.forall_ .int (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.eq (.tmp 3) (.add (.var ⟨9, "n"⟩) (.tmp 1)))) (.and (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647)))) (.forall_ .int (.and (.imp (.eq (.var ⟨9, "n"⟩) (.lit 0)) (.eq (.tmp 4) (.lit 0))) (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.eq (.tmp 4) (.tmp 3)))) (.forall_ .store (.and (.imp (.eq (.var ⟨9, "n"⟩) (.lit 0)) (.seq (.tmp 5) .init)) (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.seq (.tmp 5) (.tmp 2)))) (.post (.tmp 5) [(.int (.tmp 4))]))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨sum₈_gives, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₁₂», hres, h⟩ => .intro n₉ (.intro «%result₁₂» (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₉ = (0 : Int))) → (t0 = (n₉ - (1 : Int)))) → (((¬ (n₉ = (0 : Int))) → (((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int)))) ∧ (((¬ (n₉ = (0 : Int))) → (sum₈_spec.pre [(Value.int t0)] (μ))) ∧ (∀ t1 : Int, True → (∀ t2 : Store, ((¬ (n₉ = (0 : Int))) → (sum₈_spec.post [(Value.int t0)] (μ) (Value.int t1) (t2))) → (∀ t3 : Int, ((¬ (n₉ = (0 : Int))) → (t3 = (n₉ + t1))) → (((¬ (n₉ = (0 : Int))) → (((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int)))) ∧ (∀ t4 : Int, (((n₉ = (0 : Int)) → (t4 = (0 : Int))) ∧ ((¬ (n₉ = (0 : Int))) → (t4 = t3))) → (∀ t5 : Store, (((n₉ = (0 : Int)) → (t5 = μ)) ∧ ((¬ (n₉ = (0 : Int))) → (t5 = t2))) → (∃ («%result₁₂» : Int), (Value.int t4) = .int «%result₁₂» ∧ (isSInt32 «%result₁₂») ∧ ((0 ≤ «%result₁₂») ∧ («%result₁₂» ≤ (1000 * n₉))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, sum₈_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₈_correct : sum₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₈_fn, max₆_fn, twice₂_fn]) (.cons (.cons (.cons .nil twice₂_body) max₆_body) sum₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (sum 3)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum₈_fn, max₆_fn, twice₂_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨2, "twice"⟩) (.int 3)) (.app (.app (.var ⟨6, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨8, "sum"⟩) (.int 3))) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨8, "sum"⟩, sum₈_fn.clos), (⟨6, "max"⟩, max₆_fn.clos), (⟨2, "twice"⟩, twice₂_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨8, "sum"⟩, some 1), (⟨6, "max"⟩, some 2), (⟨2, "twice"⟩, some 1)] [.int, .int, .int] [] []
    (.and (.pre 2 [(.int (.lit 3))] .init) (.forall_ .int .tt (.forall_ .store (.postOf 2 [(.int (.lit 3))] .init (.int (.tmp 0)) (.tmp 1)) (.and (.pre 1 [(.int (.lit 1)), (.int (.lit 2))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf 1 [(.int (.lit 1)), (.int (.lit 2))] (.tmp 1) (.int (.tmp 2)) (.tmp 3)) (.forall_ .int (.eq (.tmp 4) (.add (.tmp 0) (.tmp 2))) (.and (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647))) (.and (.pre 0 [(.int (.lit 3))] (.tmp 3)) (.forall_ .int .tt (.forall_ .store (.postOf 0 [(.int (.lit 3))] (.tmp 3) (.int (.tmp 5)) (.tmp 6)) (.forall_ .int (.eq (.tmp 7) (.add (.tmp 4) (.tmp 5))) (.and (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647))) (.post (.tmp 6) []))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨sum₈_gives, max₆_gives, twice₂_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((twice₂_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (twice₂_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → ((max₆_spec.pre [(Value.int (1 : Int)), (Value.int (2 : Int))] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (max₆_spec.post [(Value.int (1 : Int)), (Value.int (2 : Int))] (t1) (Value.int t2) (t3)) → (∀ t4 : Int, (t4 = (t0 + t2)) → ((((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int))) ∧ ((sum₈_spec.pre [(Value.int (3 : Int))] (t3)) ∧ (∀ t5 : Int, True → (∀ t6 : Store, (sum₈_spec.post [(Value.int (3 : Int))] (t3) (Value.int t5) (t6)) → (∀ t7 : Int, (t7 = (t4 + t5)) → ((((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int))) ∧ True)))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, sum₈_spec, max₆_spec, twice₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (sum 3)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨2, "twice"⟩) (.int 3)) (.app (.app (.var ⟨6, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨8, "sum"⟩) (.int 3))) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨8, "sum"⟩, sum₈_fn.clos), (⟨6, "max"⟩, max₆_fn.clos), (⟨2, "twice"⟩, twice₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₈_fn, max₆_fn, twice₂_fn]) (.cons (.cons (.cons .nil twice₂_body) max₆_body) sum₈_body) (top1_wp μ)
