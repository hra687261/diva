import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `abs`. -/
def abs₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result : Int), arg0 = .int x₀ ∧ res = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- `let abs x = ...`, without a contract: it gets the empty contract. Its proof
    says that `abs` doesn't fail on integers. -/
def abs₂_fn : RecFun where
  name := ⟨2, "abs"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨0, "x"⟩))
  ρ := []
  spec := abs₂_spec

/-- The result of `abs` is an integer. -/
theorem abs₂_gives : abs₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [abs₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `abs`. If the proof fails, write one by hand. -/
theorem abs₂_body : abs₂_fn.BodyOk .none [abs₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun (result_v : Value) (μ' : Store) => ∃ (result : Int), result_v = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903))
    [(⟨2, "abs"⟩, none)] [.value] [] [] true
    (.forallInt (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.eq (.tmp 0) (.sub (.lit 0) (.var ⟨0, "x"⟩)))) (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903)))) (.forallInt (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.eq (.tmp 1) (.tmp 0))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.eq (.tmp 1) (.var ⟨0, "x"⟩)))) (.appS 0 [.init] [(.int (.tmp 1))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result, hres, h⟩ => .intro x₀ (.intro result (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, ((x₀ < (0 : Int)) → (t0 = ((0 : Int) - x₀))) → (((x₀ < (0 : Int)) → (((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int)))) ∧ (∀ t1 : Int, (((x₀ < (0 : Int)) → (t1 = t0)) ∧ ((¬ (x₀ < (0 : Int))) → (t1 = x₀))) → (∃ (result : Int), (Value.int t1) = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `abs` meets its contract: every call of `abs` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem abs₂_correct : abs₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [abs₂_fn]) (.cons .nil abs₂_body) (by simp)

/-- The contract of `dist`. -/
def dist₆_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₃ : Int) (b₄ : Int), arg0 = .int a₃ ∧ arg1 = .int b₄ ∧ ((-4611686018427387904) ≤ a₃) ∧ (a₃ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₄) ∧ (b₄ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₃) ∧ ((a₃ ≤ 1000) ∧ (((0 - 1000) ≤ b₄) ∧ (b₄ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₃ : Int) (b₄ : Int) (r₇ : Int), arg0 = .int a₃ ∧ arg1 = .int b₄ ∧ res = .int r₇ ∧ ((-4611686018427387904) ≤ r₇) ∧ (r₇ ≤ 4611686018427387903) ∧ ((r₇ ≥ 0) ∧ ((r₇ = (a₃ - b₄)) ∨ (r₇ = (b₄ - a₃))))
      | _, _, _, _ => False }

/-- `let dist a b = ...`, with its contract. -/
def dist₆_fn : RecFun where
  name := ⟨6, "dist"⟩
  recursive := false
  x := ⟨3, "a"⟩
  rest := [⟨4, "b"⟩]
  body := (.app (.var ⟨2, "abs"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨3, "a"⟩) (.var ⟨4, "b"⟩)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨2, "abs"⟩, abs₂_fn.clos)]
  spec := dist₆_spec

/-- The result of `dist` is an integer. -/
theorem dist₆_gives : dist₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [dist₆_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `dist`. If the proof fails, write one by hand. -/
theorem dist₆_body : dist₆_fn.BodyOk .none [dist₆_fn, abs₂_fn] := by
  intro va0 va1 μ ⟨a₃, b₄, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body_st [⟨3, "a"⟩, ⟨4, "b"⟩] [] [] []
    (fun (r₇_v : Value) (μ' : Store) => ∃ (r₇ : Int), r₇_v = .int r₇ ∧ ((-4611686018427387904) ≤ r₇) ∧ (r₇ ≤ 4611686018427387903) ∧ ((r₇ ≥ 0) ∧ ((r₇ = (a₃ - b₄)) ∨ (r₇ = (b₄ - a₃)))))
    [(⟨6, "dist"⟩, none), (⟨2, "abs"⟩, some 1)] [.value, .int] [] [] true
    (.forallInt (.eq (.tmp 0) (.sub (.var ⟨3, "a"⟩) (.var ⟨4, "b"⟩))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.and (.appS 3 [.init] [(.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 2)] [(.int (.tmp 0)), (.int (.tmp 1))]) (.appS 0 [(.tmp 2)] [(.int (.tmp 1))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, abs₂_gives, trivial⟩) trivial
    (fun _ _ ⟨r₇, hres, h⟩ => .intro a₃ (.intro b₄ (.intro r₇ (⟨rfl, rfl, hres, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = (a₃ - b₄)) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ ((abs₂_spec.pre [(Value.int t0)] (μ)) ∧ (∀ t1 : Int, True → (∀ t2 : Store, (abs₂_spec.post [(Value.int t0)] (μ) (Value.int t1) (t2)) → (∃ (r₇ : Int), (Value.int t1) = .int r₇ ∧ ((-4611686018427387904) ≤ r₇) ∧ (r₇ ≤ 4611686018427387903) ∧ ((r₇ ≥ 0) ∧ ((r₇ = (a₃ - b₄)) ∨ (r₇ = (b₄ - a₃)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, abs₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist₆_correct : dist₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist₆_fn, abs₂_fn]) (.cons (.cons .nil abs₂_body) dist₆_body) (by simp)

/-- The contract of `close`. -/
def close₁₁_spec : FunSpec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (a₈ : Int) (b₉ : Int) (d₁₀ : Int), arg0 = .int a₈ ∧ arg1 = .int b₉ ∧ arg2 = .int d₁₀ ∧ (((0 - 1000) ≤ a₈) ∧ ((a₈ ≤ 1000) ∧ (((0 - 1000) ≤ b₉) ∧ (b₉ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (a₈ : Int) (b₉ : Int) (d₁₀ : Int) (r₁₂ : Bool), arg0 = .int a₈ ∧ arg1 = .int b₉ ∧ arg2 = .int d₁₀ ∧ res = .bool r₁₂ ∧ ((r₁₂ = true) ↔ (((a₈ - b₉) ≤ d₁₀) ∧ ((b₉ - a₈) ≤ d₁₀)))
      | _, _, _, _ => False }

/-- `let close a b d = ...`, with its contract. -/
def close₁₁_fn : RecFun where
  name := ⟨11, "close"⟩
  recursive := false
  x := ⟨8, "a"⟩
  rest := [⟨9, "b"⟩, ⟨10, "d"⟩]
  body := (.assert (.bool false))
  ρ := [(⟨6, "dist"⟩, dist₆_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)]
  spec := close₁₁_spec

/-- The result of `close` is a boolean. -/
theorem close₁₁_gives : close₁₁_spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [close₁₁_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `close`. If the proof fails, write one by hand. -/
theorem close₁₁_body : close₁₁_fn.BodyOk .none [close₁₁_fn, dist₆_fn, abs₂_fn] := by
  intro va0 va1 va2 μ ⟨a₈, b₉, d₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body_st [⟨8, "a"⟩, ⟨9, "b"⟩, ⟨10, "d"⟩] [] [] []
    (fun (r₁₂_v : Value) (μ' : Store) => ∃ (r₁₂ : Bool), r₁₂_v = .bool r₁₂ ∧ ((r₁₂ = true) ↔ (((a₈ - b₉) ≤ d₁₀) ∧ ((b₉ - a₈) ≤ d₁₀))))
    [(⟨11, "close"⟩, none), (⟨6, "dist"⟩, none), (⟨2, "abs"⟩, none)] [.value, .value, .value] [] [] false
    .ff
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₁₂, hres, h⟩ => .intro a₈ (.intro b₉ (.intro d₁₀ (.intro r₁₂ (⟨rfl, rfl, rfl, hres, h⟩)))))
  kernel_show (False)
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `close` meets its contract: every call of `close` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem close₁₁_correct : close₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [close₁₁_fn, dist₆_fn, abs₂_fn]) (.cons (.cons (.cons .nil abs₂_body) dist₆_body) close₁₁_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [close₁₁_fn, dist₆_fn, abs₂_fn] (.letin ⟨13, "_"⟩ (.ite (.app (.app (.app (.var ⟨11, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨11, "close"⟩, close₁₁_fn.clos), (⟨6, "dist"⟩, dist₆_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨11, "close"⟩, some 3), (⟨6, "dist"⟩, none), (⟨2, "abs"⟩, none)] [.bool, .value, .value] [] []
    (.and (.appS 1 [.init] [(.int (.lit 3)), (.int (.lit 5)), (.int (.lit 2))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 3)), (.int (.lit 5)), (.int (.lit 2)), (.bool (.tmp 0))]) (.forallInt (.and (.imp (.not (.eq (.tmp 0) (.lit 0))) (.eq (.tmp 2) (.lit 1))) (.imp (.not (.not (.eq (.tmp 0) (.lit 0)))) (.eq (.tmp 2) (.lit 0)))) (.forallInt (.eq (.tmp 3) (.tmp 2)) (.appS 0 [(.tmp 1)] []))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨close₁₁_gives, trivial, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((close₁₁_spec.pre [(Value.int (3 : Int)), (Value.int (5 : Int)), (Value.int (2 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (close₁₁_spec.post [(Value.int (3 : Int)), (Value.int (5 : Int)), (Value.int (2 : Int))] (μ) (Value.bool (decide (t0 ≠ 0))) (t1)) → (∀ t2 : Int, (((¬ (t0 = (0 : Int))) → (t2 = (1 : Int))) ∧ ((¬ (¬ (t0 = (0 : Int)))) → (t2 = (0 : Int)))) → (∀ t3 : Int, (t3 = t2) → True)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, close₁₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨13, "_"⟩ (.ite (.app (.app (.app (.var ⟨11, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨11, "close"⟩, close₁₁_fn.clos), (⟨6, "dist"⟩, dist₆_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [close₁₁_fn, dist₆_fn, abs₂_fn]) (.cons (.cons (.cons .nil abs₂_body) dist₆_body) close₁₁_body) (top1_wp μ)
