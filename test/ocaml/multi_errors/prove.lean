import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `Lib.twice`. -/
def Lib.twice₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ < 10))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₃ : Int), arg0 = .int x₀ ∧ res = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ ≥ 0) ∧ (r₃ < 18)
      | _, _, _, _ => False }

/-- `let Lib.twice x = ...`, with its contract. -/
def Lib.twice₂_fn : RecFun where
  name := ⟨2, "Lib.twice"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := Lib.twice₂_spec

/-- The result of `Lib.twice` is an integer. -/
theorem Lib.twice₂_gives : Lib.twice₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [Lib.twice₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `Lib.twice`. If the proof fails, write one by hand. -/
theorem Lib.twice₂_body : Lib.twice₂_fn.BodyOk .none [Lib.twice₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun (r₃_v : Value) (μ' : Store) => ∃ (r₃ : Int), r₃_v = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ ≥ 0) ∧ (r₃ < 18))
    [(⟨2, "Lib.twice"⟩, none)] [.value] [] [] true
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.appS 0 [.init] [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₃, hres, h⟩ => .intro x₀ (.intro r₃ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ + x₀)) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ (∃ (r₃ : Int), (Value.int t0) = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ ≥ 0) ∧ (r₃ < 18)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `Lib.twice` meets its contract: every call of `Lib.twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.twice₂_correct : Lib.twice₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.twice₂_fn]) (.cons .nil Lib.twice₂_body) (by simp)

/-- The contract of `Lib.ratio`. -/
def Lib.ratio₇_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (n₄ : Int) (d₅ : Int), arg0 = .int n₄ ∧ arg1 = .int d₅ ∧ ((-4611686018427387904) ≤ n₄) ∧ (n₄ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ d₅) ∧ (d₅ ≤ 4611686018427387903)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (n₄ : Int) (d₅ : Int) (result : Int), arg0 = .int n₄ ∧ arg1 = .int d₅ ∧ res = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- `let Lib.ratio n d = ...`, without a contract: it gets the empty contract. Its proof
    says that `Lib.ratio` doesn't fail on integers. -/
def Lib.ratio₇_fn : RecFun where
  name := ⟨7, "Lib.ratio"⟩
  recursive := false
  x := ⟨4, "n"⟩
  rest := [⟨5, "d"⟩]
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.var ⟨4, "n"⟩) (.var ⟨5, "d"⟩)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨2, "Lib.twice"⟩, Lib.twice₂_fn.clos)]
  spec := Lib.ratio₇_spec

/-- The result of `Lib.ratio` is an integer. -/
theorem Lib.ratio₇_gives : Lib.ratio₇_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [Lib.ratio₇_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `Lib.ratio`. If the proof fails, write one by hand. -/
theorem Lib.ratio₇_body : Lib.ratio₇_fn.BodyOk .none [Lib.ratio₇_fn, Lib.twice₂_fn] := by
  intro va0 va1 μ ⟨n₄, d₅, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body_st [⟨4, "n"⟩, ⟨5, "d"⟩] [] [] []
    (fun (result_v : Value) (μ' : Store) => ∃ (result : Int), result_v = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903))
    [(⟨7, "Lib.ratio"⟩, none), (⟨2, "Lib.twice"⟩, none)] [.value, .value] [] [] true
    (.and (.not (.eq (.var ⟨5, "d"⟩) (.lit 0))) (.forallInt (.eq (.tmp 0) (.div (.var ⟨4, "n"⟩) (.var ⟨5, "d"⟩))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.appS 0 [.init] [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result, hres, h⟩ => .intro n₄ (.intro d₅ (.intro result (⟨rfl, rfl, hres, h⟩))))
  kernel_show (((¬ (d₅ = (0 : Int))) ∧ (∀ t0 : Int, (t0 = (Int.tdiv n₄ d₅)) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ (∃ (result : Int), (Value.int t0) = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `Lib.ratio` meets its contract: every call of `Lib.ratio` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.ratio₇_correct : Lib.ratio₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.ratio₇_fn, Lib.twice₂_fn]) (.cons (.cons .nil Lib.twice₂_body) Lib.ratio₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (Lib.twice 12) in (let _ = ((Lib.ratio a) (let %r = (a - 24) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in ()))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Lib.ratio₇_fn, Lib.twice₂_fn] (.letin ⟨8, "a"⟩ (.app (.var ⟨2, "Lib.twice"⟩) (.int 12)) (.letin ⟨10, "_"⟩ (.app (.app (.var ⟨7, "Lib.ratio"⟩) (.var ⟨8, "a"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨8, "a"⟩) (.int 24)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit)) (fun _ _ => True) [(⟨7, "Lib.ratio"⟩, Lib.ratio₇_fn.clos), (⟨2, "Lib.twice"⟩, Lib.twice₂_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨7, "Lib.ratio"⟩, some 2), (⟨2, "Lib.twice"⟩, some 1)] [.int, .int] [] []
    (.and (.appS 3 [.init] [(.int (.lit 12))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.lit 12)), (.int (.tmp 0))]) (.forallInt (.eq (.tmp 2) (.tmp 0)) (.forallInt (.eq (.tmp 3) (.sub (.tmp 2) (.lit 24))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 3)) (.le (.tmp 3) (.lit 4611686018427387903))) (.and (.appS 1 [(.tmp 1)] [(.int (.tmp 2)), (.int (.tmp 3))]) (.forallInt .tt (.forallStore (.appS 2 [(.tmp 1), (.tmp 5)] [(.int (.tmp 2)), (.int (.tmp 3)), (.int (.tmp 4))]) (.forallInt (.eq (.tmp 6) (.tmp 4)) (.appS 0 [(.tmp 5)] [])))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨Lib.ratio₇_gives, Lib.twice₂_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((Lib.twice₂_spec.pre [(Value.int (12 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (Lib.twice₂_spec.post [(Value.int (12 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → (∀ t3 : Int, (t3 = (t2 - (24 : Int))) → ((((-4611686018427387904 : Int) ≤ t3) ∧ (t3 ≤ (4611686018427387903 : Int))) ∧ ((Lib.ratio₇_spec.pre [(Value.int t2), (Value.int t3)] (t1)) ∧ (∀ t4 : Int, True → (∀ t5 : Store, (Lib.ratio₇_spec.post [(Value.int t2), (Value.int t3)] (t1) (Value.int t4) (t5)) → (∀ t6 : Int, (t6 = t4) → True))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Lib.ratio₇_spec, Lib.twice₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let a = (Lib.twice 12) in (let _ = ((Lib.ratio a) (let %r = (a - 24) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in ()))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨8, "a"⟩ (.app (.var ⟨2, "Lib.twice"⟩) (.int 12)) (.letin ⟨10, "_"⟩ (.app (.app (.var ⟨7, "Lib.ratio"⟩) (.var ⟨8, "a"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨8, "a"⟩) (.int 24)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit)) (fun _ _ => True) [(⟨7, "Lib.ratio"⟩, Lib.ratio₇_fn.clos), (⟨2, "Lib.twice"⟩, Lib.twice₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [Lib.ratio₇_fn, Lib.twice₂_fn]) (.cons (.cons .nil Lib.twice₂_body) Lib.ratio₇_body) (top1_wp μ)
