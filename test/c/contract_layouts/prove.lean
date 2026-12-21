import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `line_comments`. -/
def line_comments₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (y₀ : Int), arg0 = .int y₀ ∧ (isSInt32 y₀) ∧ (y₀ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (y₀ : Int) (result₃ : Int), arg0 = .int y₀ ∧ res = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (10 / y₀))
      | _, _, _, _ => False }

/-- `let line_comments y = ...`, with its contract. -/
def line_comments₂_fn : RecFun where
  name := ⟨2, "line_comments"⟩
  recursive := false
  x := ⟨0, "y"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.int 10) (.var ⟨0, "y"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := line_comments₂_spec

/-- The result of `line_comments` is an integer. -/
theorem line_comments₂_gives : line_comments₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [line_comments₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `line_comments`. If the proof fails, write one by hand. -/
theorem line_comments₂_body : line_comments₂_fn.BodyOk .none [line_comments₂_fn] := by
  intro va μ ⟨y₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "y"⟩] [] [] []
    (fun (result₃_v : Value) (μ' : Store) => ∃ (result₃ : Int), result₃_v = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (10 / y₀)))
    [(⟨2, "line_comments"⟩, none)] [.value] [] [] true
    (.and (.not (.eq (.var ⟨0, "y"⟩) (.lit 0))) (.forallInt (.eq (.tmp 0) (.div (.lit 10) (.var ⟨0, "y"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.appS 0 [.init] [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₃, hres, h⟩ => .intro y₀ (.intro result₃ (⟨rfl, hres, h⟩)))
  kernel_show (((¬ (y₀ = (0 : Int))) ∧ (∀ t0 : Int, (t0 = (Int.tdiv (10 : Int) y₀)) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (result₃ : Int), (Value.int t0) = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (10 / y₀)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `line_comments` meets its contract: every call of `line_comments` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem line_comments₂_correct : line_comments₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [line_comments₂_fn]) (.cons .nil line_comments₂_body) (by simp)

/-- The contract of `comment_after`. -/
def comment_after₆_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (z₄ : Int), arg0 = .int z₄ ∧ (isSInt32 z₄) ∧ (z₄ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (z₄ : Int) (result₇ : Int), arg0 = .int z₄ ∧ res = .int result₇ ∧ (isSInt32 result₇)
      | _, _, _, _ => False }

/-- `let comment_after z = ...`, with its contract. -/
def comment_after₆_fn : RecFun where
  name := ⟨6, "comment_after"⟩
  recursive := false
  x := ⟨4, "z"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.int 10) (.var ⟨4, "z"⟩)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨2, "line_comments"⟩, line_comments₂_fn.clos)]
  spec := comment_after₆_spec

/-- The result of `comment_after` is an integer. -/
theorem comment_after₆_gives : comment_after₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [comment_after₆_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `comment_after`. If the proof fails, write one by hand. -/
theorem comment_after₆_body : comment_after₆_fn.BodyOk .none [comment_after₆_fn, line_comments₂_fn] := by
  intro va μ ⟨z₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨4, "z"⟩] [] [] []
    (fun (result₇_v : Value) (μ' : Store) => ∃ (result₇ : Int), result₇_v = .int result₇ ∧ (isSInt32 result₇))
    [(⟨6, "comment_after"⟩, none), (⟨2, "line_comments"⟩, none)] [.value, .value] [] [] true
    (.and (.not (.eq (.var ⟨4, "z"⟩) (.lit 0))) (.forallInt (.eq (.tmp 0) (.div (.lit 10) (.var ⟨4, "z"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.appS 0 [.init] [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₇, hres, h⟩ => .intro z₄ (.intro result₇ (⟨rfl, hres, h⟩)))
  kernel_show (((¬ (z₄ = (0 : Int))) ∧ (∀ t0 : Int, (t0 = (Int.tdiv (10 : Int) z₄)) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (result₇ : Int), (Value.int t0) = .int result₇ ∧ (isSInt32 result₇))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `comment_after` meets its contract: every call of `comment_after` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem comment_after₆_correct : comment_after₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [comment_after₆_fn, line_comments₂_fn]) (.cons (.cons .nil line_comments₂_body) comment_after₆_body) (by simp)

/-- The contract of `on_prototype`. -/
def on_prototype₁₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (isSInt32 x₈) ∧ (x₈ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (result₁₁ : Int), arg0 = .int x₈ ∧ res = .int result₁₁ ∧ (isSInt32 result₁₁)
      | _, _, _, _ => False }

/-- `let on_prototype x = ...`, with its contract. -/
def on_prototype₁₀_fn : RecFun where
  name := ⟨10, "on_prototype"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.int 10) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨6, "comment_after"⟩, comment_after₆_fn.clos), (⟨2, "line_comments"⟩, line_comments₂_fn.clos)]
  spec := on_prototype₁₀_spec

/-- The result of `on_prototype` is an integer. -/
theorem on_prototype₁₀_gives : on_prototype₁₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [on_prototype₁₀_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `on_prototype`. If the proof fails, write one by hand. -/
theorem on_prototype₁₀_body : on_prototype₁₀_fn.BodyOk .none [on_prototype₁₀_fn, comment_after₆_fn, line_comments₂_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨8, "x"⟩] [] [] []
    (fun (result₁₁_v : Value) (μ' : Store) => ∃ (result₁₁ : Int), result₁₁_v = .int result₁₁ ∧ (isSInt32 result₁₁))
    [(⟨10, "on_prototype"⟩, none), (⟨6, "comment_after"⟩, none), (⟨2, "line_comments"⟩, none)] [.value, .value, .value] [] [] true
    (.and (.not (.eq (.var ⟨8, "x"⟩) (.lit 0))) (.forallInt (.eq (.tmp 0) (.div (.lit 10) (.var ⟨8, "x"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.appS 0 [.init] [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₁₁, hres, h⟩ => .intro x₈ (.intro result₁₁ (⟨rfl, hres, h⟩)))
  kernel_show (((¬ (x₈ = (0 : Int))) ∧ (∀ t0 : Int, (t0 = (Int.tdiv (10 : Int) x₈)) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (result₁₁ : Int), (Value.int t0) = .int result₁₁ ∧ (isSInt32 result₁₁))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `on_prototype` meets its contract: every call of `on_prototype` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem on_prototype₁₀_correct : on_prototype₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [on_prototype₁₀_fn, comment_after₆_fn, line_comments₂_fn]) (.cons (.cons (.cons .nil line_comments₂_body) comment_after₆_body) on_prototype₁₀_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((on_prototype 0) + (line_comments 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (comment_after 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [on_prototype₁₀_fn, comment_after₆_fn, line_comments₂_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨10, "on_prototype"⟩) (.int 0)) (.app (.var ⟨2, "line_comments"⟩) (.int 0))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨6, "comment_after"⟩) (.int 0))) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨10, "on_prototype"⟩, on_prototype₁₀_fn.clos), (⟨6, "comment_after"⟩, comment_after₆_fn.clos), (⟨2, "line_comments"⟩, line_comments₂_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨10, "on_prototype"⟩, some 1), (⟨6, "comment_after"⟩, some 1), (⟨2, "line_comments"⟩, some 1)] [.int, .int, .int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 0))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 0)), (.int (.tmp 0))]) (.and (.appS 5 [(.tmp 1)] [(.int (.lit 0))]) (.forallInt .tt (.forallStore (.appS 6 [(.tmp 1), (.tmp 3)] [(.int (.lit 0)), (.int (.tmp 2))]) (.forallInt (.eq (.tmp 4) (.add (.tmp 0) (.tmp 2))) (.and (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647))) (.and (.appS 3 [(.tmp 3)] [(.int (.lit 0))]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 3), (.tmp 6)] [(.int (.lit 0)), (.int (.tmp 5))]) (.forallInt (.eq (.tmp 7) (.add (.tmp 4) (.tmp 5))) (.and (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647))) (.appS 0 [(.tmp 6)] []))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨on_prototype₁₀_gives, comment_after₆_gives, line_comments₂_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((on_prototype₁₀_spec.pre [(Value.int (0 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (on_prototype₁₀_spec.post [(Value.int (0 : Int))] (μ) (Value.int t0) (t1)) → ((line_comments₂_spec.pre [(Value.int (0 : Int))] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (line_comments₂_spec.post [(Value.int (0 : Int))] (t1) (Value.int t2) (t3)) → (∀ t4 : Int, (t4 = (t0 + t2)) → ((((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int))) ∧ ((comment_after₆_spec.pre [(Value.int (0 : Int))] (t3)) ∧ (∀ t5 : Int, True → (∀ t6 : Store, (comment_after₆_spec.post [(Value.int (0 : Int))] (t3) (Value.int t5) (t6)) → (∀ t7 : Int, (t7 = (t4 + t5)) → ((((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int))) ∧ True)))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, on_prototype₁₀_spec, comment_after₆_spec, line_comments₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((on_prototype 0) + (line_comments 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (comment_after 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨10, "on_prototype"⟩) (.int 0)) (.app (.var ⟨2, "line_comments"⟩) (.int 0))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨6, "comment_after"⟩) (.int 0))) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨10, "on_prototype"⟩, on_prototype₁₀_fn.clos), (⟨6, "comment_after"⟩, comment_after₆_fn.clos), (⟨2, "line_comments"⟩, line_comments₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [on_prototype₁₀_fn, comment_after₆_fn, line_comments₂_fn]) (.cons (.cons (.cons .nil line_comments₂_body) comment_after₆_body) on_prototype₁₀_body) (top1_wp μ)
