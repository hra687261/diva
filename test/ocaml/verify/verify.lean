import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `abs`. -/
def abs₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ (x₀ > (0 - 10000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₃ : Int), arg0 = .int x₀ ∧ res = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ ((r₃ ≥ 0) ∧ ((r₃ = x₀) ∨ (r₃ = (0 - x₀))))
      | _, _, _, _ => False }

/-- `let abs x = ...`, with its contract. -/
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
    (fun (r₃_v : Value) (μ' : Store) => ∃ (r₃ : Int), r₃_v = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ ((r₃ ≥ 0) ∧ ((r₃ = x₀) ∨ (r₃ = (0 - x₀)))))
    [(⟨2, "abs"⟩, none)] [.value] [] [] true
    (.forallInt (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.eq (.tmp 0) (.sub (.lit 0) (.var ⟨0, "x"⟩)))) (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903)))) (.forallInt (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.eq (.tmp 1) (.tmp 0))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.eq (.tmp 1) (.var ⟨0, "x"⟩)))) (.appS 0 [.init] [(.int (.tmp 1))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₃, hres, h⟩ => .intro x₀ (.intro r₃ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, ((x₀ < (0 : Int)) → (t0 = ((0 : Int) - x₀))) → (((x₀ < (0 : Int)) → (((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int)))) ∧ (∀ t1 : Int, (((x₀ < (0 : Int)) → (t1 = t0)) ∧ ((¬ (x₀ < (0 : Int))) → (t1 = x₀))) → (∃ (r₃ : Int), (Value.int t1) = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ ((r₃ ≥ 0) ∧ ((r₃ = x₀) ∨ (r₃ = (0 - x₀)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `abs` meets its contract: every call of `abs` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem abs₂_correct : abs₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [abs₂_fn]) (.cons .nil abs₂_body) (by simp)

/-- The contract of `dist`. -/
def dist₇_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₄ : Int) (b₅ : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ ((-4611686018427387904) ≤ a₄) ∧ (a₄ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₅) ∧ (b₅ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₄) ∧ ((a₄ ≤ 1000) ∧ (((0 - 1000) ≤ b₅) ∧ (b₅ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₄ : Int) (b₅ : Int) (r₈ : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ res = .int r₈ ∧ ((-4611686018427387904) ≤ r₈) ∧ (r₈ ≤ 4611686018427387903) ∧ ((r₈ ≥ 0) ∧ ((r₈ = (a₄ - b₅)) ∨ (r₈ = (b₅ - a₄))))
      | _, _, _, _ => False }

/-- `let dist a b = ...`, with its contract. -/
def dist₇_fn : RecFun where
  name := ⟨7, "dist"⟩
  recursive := false
  x := ⟨4, "a"⟩
  rest := [⟨5, "b"⟩]
  body := (.app (.var ⟨2, "abs"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨2, "abs"⟩, abs₂_fn.clos)]
  spec := dist₇_spec

/-- The result of `dist` is an integer. -/
theorem dist₇_gives : dist₇_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [dist₇_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `dist`. If the proof fails, write one by hand. -/
theorem dist₇_body : dist₇_fn.BodyOk .none [dist₇_fn, abs₂_fn] := by
  intro va0 va1 μ ⟨a₄, b₅, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body_st [⟨4, "a"⟩, ⟨5, "b"⟩] [] [] []
    (fun (r₈_v : Value) (μ' : Store) => ∃ (r₈ : Int), r₈_v = .int r₈ ∧ ((-4611686018427387904) ≤ r₈) ∧ (r₈ ≤ 4611686018427387903) ∧ ((r₈ ≥ 0) ∧ ((r₈ = (a₄ - b₅)) ∨ (r₈ = (b₅ - a₄)))))
    [(⟨7, "dist"⟩, none), (⟨2, "abs"⟩, some 1)] [.value, .int] [] [] true
    (.forallInt (.eq (.tmp 0) (.sub (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.and (.appS 3 [.init] [(.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 2)] [(.int (.tmp 0)), (.int (.tmp 1))]) (.appS 0 [(.tmp 2)] [(.int (.tmp 1))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, abs₂_gives, trivial⟩) trivial
    (fun _ _ ⟨r₈, hres, h⟩ => .intro a₄ (.intro b₅ (.intro r₈ (⟨rfl, rfl, hres, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = (a₄ - b₅)) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ ((abs₂_spec.pre [(Value.int t0)] (μ)) ∧ (∀ t1 : Int, True → (∀ t2 : Store, (abs₂_spec.post [(Value.int t0)] (μ) (Value.int t1) (t2)) → (∃ (r₈ : Int), (Value.int t1) = .int r₈ ∧ ((-4611686018427387904) ≤ r₈) ∧ (r₈ ≤ 4611686018427387903) ∧ ((r₈ ≥ 0) ∧ ((r₈ = (a₄ - b₅)) ∨ (r₈ = (b₅ - a₄)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, abs₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist₇_correct : dist₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist₇_fn, abs₂_fn]) (.cons (.cons .nil abs₂_body) dist₇_body) (by simp)

/-- The contract of `close`. -/
def close₁₂_spec : FunSpec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (a₉ : Int) (b₁₀ : Int) (d₁₁ : Int), arg0 = .int a₉ ∧ arg1 = .int b₁₀ ∧ arg2 = .int d₁₁ ∧ ((-4611686018427387904) ≤ a₉) ∧ (a₉ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₁₀) ∧ (b₁₀ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ d₁₁) ∧ (d₁₁ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₉) ∧ ((a₉ ≤ 1000) ∧ (((0 - 1000) ≤ b₁₀) ∧ (b₁₀ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (a₉ : Int) (b₁₀ : Int) (d₁₁ : Int) (r₁₃ : Bool), arg0 = .int a₉ ∧ arg1 = .int b₁₀ ∧ arg2 = .int d₁₁ ∧ res = .bool r₁₃ ∧ ((r₁₃ = true) ↔ (((a₉ - b₁₀) ≤ d₁₁) ∧ ((b₁₀ - a₉) ≤ d₁₁)))
      | _, _, _, _ => False }

/-- `let close a b d = ...`, with its contract. -/
def close₁₂_fn : RecFun where
  name := ⟨12, "close"⟩
  recursive := false
  x := ⟨9, "a"⟩
  rest := [⟨10, "b"⟩, ⟨11, "d"⟩]
  body := (.binop .le (.app (.app (.var ⟨7, "dist"⟩) (.var ⟨9, "a"⟩)) (.var ⟨10, "b"⟩)) (.var ⟨11, "d"⟩))
  ρ := [(⟨7, "dist"⟩, dist₇_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)]
  spec := close₁₂_spec

/-- The result of `close` is a boolean. -/
theorem close₁₂_gives : close₁₂_spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [close₁₂_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `close`. If the proof fails, write one by hand. -/
theorem close₁₂_body : close₁₂_fn.BodyOk .none [close₁₂_fn, dist₇_fn, abs₂_fn] := by
  intro va0 va1 va2 μ ⟨a₉, b₁₀, d₁₁, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body_st [⟨9, "a"⟩, ⟨10, "b"⟩, ⟨11, "d"⟩] [] [] []
    (fun (r₁₃_v : Value) (μ' : Store) => ∃ (r₁₃ : Bool), r₁₃_v = .bool r₁₃ ∧ ((r₁₃ = true) ↔ (((a₉ - b₁₀) ≤ d₁₁) ∧ ((b₁₀ - a₉) ≤ d₁₁))))
    [(⟨12, "close"⟩, none), (⟨7, "dist"⟩, some 2), (⟨2, "abs"⟩, none)] [.value, .int, .value] [] [] false
    (.and (.appS 3 [.init] [(.int (.var ⟨9, "a"⟩)), (.int (.var ⟨10, "b"⟩))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.var ⟨9, "a"⟩)), (.int (.var ⟨10, "b"⟩)), (.int (.tmp 0))]) (.and (.imp (.le (.tmp 0) (.var ⟨11, "d"⟩)) (.appS 0 [(.tmp 1)] [(.bool (.lit 1))])) (.imp (.not (.le (.tmp 0) (.var ⟨11, "d"⟩))) (.appS 0 [(.tmp 1)] [(.bool (.lit 0))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨trivial, dist₇_gives, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₁₃, hres, h⟩ => .intro a₉ (.intro b₁₀ (.intro d₁₁ (.intro r₁₃ (⟨rfl, rfl, rfl, hres, h⟩)))))
  kernel_show (((dist₇_spec.pre [(Value.int a₉), (Value.int b₁₀)] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (dist₇_spec.post [(Value.int a₉), (Value.int b₁₀)] (μ) (Value.int t0) (t1)) → (((t0 ≤ d₁₁) → (∃ (r₁₃ : Bool), (Value.bool (decide ((1 : Int) ≠ 0))) = .bool r₁₃ ∧ ((r₁₃ = true) ↔ (((a₉ - b₁₀) ≤ d₁₁) ∧ ((b₁₀ - a₉) ≤ d₁₁))))) ∧ ((¬ (t0 ≤ d₁₁)) → (∃ (r₁₃ : Bool), (Value.bool (decide ((0 : Int) ≠ 0))) = .bool r₁₃ ∧ ((r₁₃ = true) ↔ (((a₉ - b₁₀) ≤ d₁₁) ∧ ((b₁₀ - a₉) ≤ d₁₁))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, dist₇_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `close` meets its contract: every call of `close` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem close₁₂_correct : close₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [close₁₂_fn, dist₇_fn, abs₂_fn]) (.cons (.cons (.cons .nil abs₂_body) dist₇_body) close₁₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [close₁₂_fn, dist₇_fn, abs₂_fn] (.letin ⟨14, "_"⟩ (.ite (.app (.app (.app (.var ⟨12, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨12, "close"⟩, close₁₂_fn.clos), (⟨7, "dist"⟩, dist₇_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨12, "close"⟩, some 3), (⟨7, "dist"⟩, none), (⟨2, "abs"⟩, none)] [.bool, .value, .value] [] []
    (.and (.appS 1 [.init] [(.int (.lit 3)), (.int (.lit 5)), (.int (.lit 2))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 3)), (.int (.lit 5)), (.int (.lit 2)), (.bool (.tmp 0))]) (.forallInt (.and (.imp (.not (.eq (.tmp 0) (.lit 0))) (.eq (.tmp 2) (.lit 1))) (.imp (.not (.not (.eq (.tmp 0) (.lit 0)))) (.eq (.tmp 2) (.lit 0)))) (.forallInt (.eq (.tmp 3) (.tmp 2)) (.appS 0 [(.tmp 1)] []))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨close₁₂_gives, trivial, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((close₁₂_spec.pre [(Value.int (3 : Int)), (Value.int (5 : Int)), (Value.int (2 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (close₁₂_spec.post [(Value.int (3 : Int)), (Value.int (5 : Int)), (Value.int (2 : Int))] (μ) (Value.bool (decide (t0 ≠ 0))) (t1)) → (∀ t2 : Int, (((¬ (t0 = (0 : Int))) → (t2 = (1 : Int))) ∧ ((¬ (¬ (t0 = (0 : Int)))) → (t2 = (0 : Int)))) → (∀ t3 : Int, (t3 = t2) → True)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, close₁₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨14, "_"⟩ (.ite (.app (.app (.app (.var ⟨12, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨12, "close"⟩, close₁₂_fn.clos), (⟨7, "dist"⟩, dist₇_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [close₁₂_fn, dist₇_fn, abs₂_fn]) (.cons (.cons (.cons .nil abs₂_body) dist₇_body) close₁₂_body) (top1_wp μ)
