import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `next`. -/
def next₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀) ∧ ((x₀ - 1) ≤ 1000)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result₃ : Int), arg0 = .int x₀ ∧ res = .int result₃ ∧ (isSInt32 result₃)
      | _, _, _, _ => False }

/-- `let next x = ...`, with its contract. -/
def next₂_fn : RecFun where
  name := ⟨2, "next"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := next₂_spec

/-- The result of `next` is an integer. -/
theorem next₂_gives : next₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [next₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₂_body : next₂_fn.BodyOk .none [next₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun (result₃_v : Value) (μ' : Store) => ∃ (result₃ : Int), result₃_v = .int result₃ ∧ (isSInt32 result₃))
    [(⟨2, "next"⟩, none)] [.value] [] [] true
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.appS 0 [.init] [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₃, hres, h⟩ => .intro x₀ (.intro result₃ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ + (1 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (result₃ : Int), (Value.int t0) = .int result₃ ∧ (isSInt32 result₃)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₂_correct : next₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₂_fn]) (.cons .nil next₂_body) (by simp)

/-- The contract of `ratio`. -/
def ratio₆_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (d₄ : Int), arg0 = .int d₄ ∧ (isSInt32 d₄) ∧ (((0 - 8) ≤ d₄) ∧ (d₄ ≤ (0 - 2)))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (d₄ : Int) (result₇ : Int), arg0 = .int d₄ ∧ res = .int result₇ ∧ (isSInt32 result₇)
      | _, _, _, _ => False }

/-- `let ratio d = ...`, with its contract. -/
def ratio₆_fn : RecFun where
  name := ⟨6, "ratio"⟩
  recursive := false
  x := ⟨4, "d"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.int 100) (.var ⟨4, "d"⟩)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨2, "next"⟩, next₂_fn.clos)]
  spec := ratio₆_spec

/-- The result of `ratio` is an integer. -/
theorem ratio₆_gives : ratio₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [ratio₆_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `ratio`. If the proof fails, write one by hand. -/
theorem ratio₆_body : ratio₆_fn.BodyOk .none [ratio₆_fn, next₂_fn] := by
  intro va μ ⟨d₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨4, "d"⟩] [] [] []
    (fun (result₇_v : Value) (μ' : Store) => ∃ (result₇ : Int), result₇_v = .int result₇ ∧ (isSInt32 result₇))
    [(⟨6, "ratio"⟩, none), (⟨2, "next"⟩, none)] [.value, .value] [] [] true
    (.and (.not (.eq (.var ⟨4, "d"⟩) (.lit 0))) (.forallInt (.eq (.tmp 0) (.div (.lit 100) (.var ⟨4, "d"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.appS 0 [.init] [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₇, hres, h⟩ => .intro d₄ (.intro result₇ (⟨rfl, hres, h⟩)))
  kernel_show (((¬ (d₄ = (0 : Int))) ∧ (∀ t0 : Int, (t0 = (Int.tdiv (100 : Int) d₄)) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (result₇ : Int), (Value.int t0) = .int result₇ ∧ (isSInt32 result₇))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `ratio` meets its contract: every call of `ratio` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem ratio₆_correct : ratio₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [ratio₆_fn, next₂_fn]) (.cons (.cons .nil next₂_body) ratio₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (next 3) in (let _ = (ratio (let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in 0))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [ratio₆_fn, next₂_fn] (.letin ⟨8, "_"⟩ (.app (.var ⟨2, "next"⟩) (.int 3)) (.letin ⟨10, "_"⟩ (.app (.var ⟨6, "ratio"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.int 0))) (fun _ _ => True) [(⟨6, "ratio"⟩, ratio₆_fn.clos), (⟨2, "next"⟩, next₂_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨6, "ratio"⟩, some 1), (⟨2, "next"⟩, some 1)] [.int, .int] [] []
    (.and (.appS 3 [.init] [(.int (.lit 3))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.lit 3)), (.int (.tmp 0))]) (.forallInt (.eq (.tmp 2) (.tmp 0)) (.forallInt (.eq (.tmp 3) (.lit (-3))) (.and (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647))) (.and (.appS 1 [(.tmp 1)] [(.int (.tmp 3))]) (.forallInt .tt (.forallStore (.appS 2 [(.tmp 1), (.tmp 5)] [(.int (.tmp 3)), (.int (.tmp 4))]) (.forallInt (.eq (.tmp 6) (.tmp 4)) (.appS 0 [(.tmp 5)] [])))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨ratio₆_gives, next₂_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((next₂_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (next₂_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → (∀ t3 : Int, (t3 = (-3 : Int)) → ((((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int))) ∧ ((ratio₆_spec.pre [(Value.int t3)] (t1)) ∧ (∀ t4 : Int, True → (∀ t5 : Store, (ratio₆_spec.post [(Value.int t3)] (t1) (Value.int t4) (t5)) → (∀ t6 : Int, (t6 = t4) → True))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ratio₆_spec, next₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (next 3) in (let _ = (ratio (let %r = (0 - 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) in 0))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨8, "_"⟩ (.app (.var ⟨2, "next"⟩) (.int 3)) (.letin ⟨10, "_"⟩ (.app (.var ⟨6, "ratio"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 3)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.int 0))) (fun _ _ => True) [(⟨6, "ratio"⟩, ratio₆_fn.clos), (⟨2, "next"⟩, next₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [ratio₆_fn, next₂_fn]) (.cons (.cons .nil next₂_body) ratio₆_body) (top1_wp μ)
