import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `sum`. -/
def sum₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₀ : Int) (result₃ : Int), arg0 = .int a₀ ∧ res = .int result₃ ∧ (result₃ = (a₀ + 2))
      | _, _, _, _ => False }

/-- `let sum a = ...`, with its contract. -/
def sum₂_fn : RecFun where
  name := ⟨2, "sum"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.letin ⟨1, "p"⟩ (.record [(.var ⟨0, "a"⟩), (.int 2)]) (.binop .add (.field (.var ⟨1, "p"⟩) 0) (.field (.var ⟨1, "p"⟩) 1)))
  ρ := []
  spec := sum₂_spec

/-- The result of `sum` is an integer. -/
theorem sum₂_gives : sum₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [sum₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₂_body : sum₂_fn.BodyOk .none [sum₂_fn] := by
  intro va μ ⟨a₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "a"⟩] [] [] []
    (fun (result₃_v : Value) (μ' : Store) => ∃ (result₃ : Int), result₃_v = .int result₃ ∧ (result₃ = (a₀ + 2)))
    [(⟨2, "sum"⟩, none)] [.value] [] [] true
    (.forall_ .val (.vgives (.record (.cons (.int (.var ⟨0, "a"⟩)) (.cons (.int (.lit 2)) .nil))) (.tmp 0)) (.and (.vok (.field 0 (.tmp 0))) (.forall_ .val (.vgives (.field 0 (.tmp 0)) (.tmp 1)) (.and (.vok (.field 1 (.tmp 0))) (.forall_ .val (.vgives (.field 1 (.tmp 0)) (.tmp 2)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 3))) (.and (.isInt (.tmp 2)) (.forall_ .int (.veq (.tmp 2) (.int (.tmp 4))) (.post .init [(.int (.add (.tmp 3) (.tmp 4)))]))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₃, hres, h⟩ => .intro a₀ (.intro result₃ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int a₀) (Value.cons (Value.int (2 : Int)) Value.nil))))) = .ok t0) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t1 : Value, ((fieldV t0 0) = .ok t1) → ((Outcome.isOk (fieldV t0 1) = true) ∧ (∀ t2 : Value, ((fieldV t0 1) = .ok t2) → ((Value.isInt t1 = true) ∧ (∀ t3 : Int, (t1 = (Value.int t3)) → ((Value.isInt t2 = true) ∧ (∀ t4 : Int, (t2 = (Value.int t4)) → (∃ (result₃ : Int), (Value.int (t3 + t4)) = .int result₃ ∧ (result₃ = (a₀ + 2)))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₂_correct : sum₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₂_fn]) (.cons .nil sum₂_body) (by simp)

/-- The contract of `bump`. -/
def bump₇_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (a₄ : Int), arg0 = .int a₄ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₄ : Int) (result₈ : Int), arg0 = .int a₄ ∧ res = .int result₈ ∧ (result₈ = (a₄ + 1))
      | _, _, _, _ => False }

/-- `let bump a = ...`, with its contract. -/
def bump₇_fn : RecFun where
  name := ⟨7, "bump"⟩
  recursive := false
  x := ⟨4, "a"⟩
  body := (.letin ⟨5, "q"⟩ (.record [(.var ⟨4, "a"⟩), (.int 1)]) (.letin ⟨6, "q"⟩ (.setField (.var ⟨5, "q"⟩) 0 (.binop .add (.field (.var ⟨5, "q"⟩) 0) (.field (.var ⟨5, "q"⟩) 1))) (.field (.var ⟨6, "q"⟩) 0)))
  ρ := [(⟨2, "sum"⟩, sum₂_fn.clos)]
  spec := bump₇_spec

/-- The result of `bump` is an integer. -/
theorem bump₇_gives : bump₇_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [bump₇_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `bump`. If the proof fails, write one by hand. -/
theorem bump₇_body : bump₇_fn.BodyOk .none [bump₇_fn, sum₂_fn] := by
  intro va μ ⟨a₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨4, "a"⟩] [] [] []
    (fun (result₈_v : Value) (μ' : Store) => ∃ (result₈ : Int), result₈_v = .int result₈ ∧ (result₈ = (a₄ + 1)))
    [(⟨7, "bump"⟩, none), (⟨2, "sum"⟩, none)] [.value, .value] [] [] true
    (.forall_ .val (.vgives (.record (.cons (.int (.var ⟨4, "a"⟩)) (.cons (.int (.lit 1)) .nil))) (.tmp 0)) (.and (.vok (.field 0 (.tmp 0))) (.forall_ .val (.vgives (.field 0 (.tmp 0)) (.tmp 1)) (.and (.vok (.field 1 (.tmp 0))) (.forall_ .val (.vgives (.field 1 (.tmp 0)) (.tmp 2)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 3))) (.and (.isInt (.tmp 2)) (.forall_ .int (.veq (.tmp 2) (.int (.tmp 4))) (.and (.vok (.setField 0 (.tmp 0) (.int (.add (.tmp 3) (.tmp 4))))) (.forall_ .val (.vgives (.setField 0 (.tmp 0) (.int (.add (.tmp 3) (.tmp 4)))) (.tmp 5)) (.and (.vok (.field 0 (.tmp 5))) (.forall_ .val (.vgives (.field 0 (.tmp 5)) (.tmp 6)) (.and (.isInt (.tmp 6)) (.forall_ .int (.veq (.tmp 6) (.int (.tmp 7))) (.post .init [(.int (.tmp 7))]))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₈, hres, h⟩ => .intro a₄ (.intro result₈ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int a₄) (Value.cons (Value.int (1 : Int)) Value.nil))))) = .ok t0) → ((Outcome.isOk (fieldV t0 0) = true) ∧ (∀ t1 : Value, ((fieldV t0 0) = .ok t1) → ((Outcome.isOk (fieldV t0 1) = true) ∧ (∀ t2 : Value, ((fieldV t0 1) = .ok t2) → ((Value.isInt t1 = true) ∧ (∀ t3 : Int, (t1 = (Value.int t3)) → ((Value.isInt t2 = true) ∧ (∀ t4 : Int, (t2 = (Value.int t4)) → ((Outcome.isOk (setFieldV t0 0 (Value.int (t3 + t4))) = true) ∧ (∀ t5 : Value, ((setFieldV t0 0 (Value.int (t3 + t4))) = .ok t5) → ((Outcome.isOk (fieldV t5 0) = true) ∧ (∀ t6 : Value, ((fieldV t5 0) = .ok t6) → ((Value.isInt t6 = true) ∧ (∀ t7 : Int, (t6 = (Value.int t7)) → (∃ (result₈ : Int), (Value.int t7) = .int result₈ ∧ (result₈ = (a₄ + 1)))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `bump` meets its contract: every call of `bump` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem bump₇_correct : bump₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [bump₇_fn, sum₂_fn]) (.cons (.cons .nil sum₂_body) bump₇_body) (by simp)

/-- The contract of `wrong`. -/
def wrong₁₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (a₉ : Int), arg0 = .int a₉ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₉ : Int) (result₁₂ : Int), arg0 = .int a₉ ∧ res = .int result₁₂ ∧ (result₁₂ = a₉)
      | _, _, _, _ => False }

/-- `let wrong a = ...`, with its contract. -/
def wrong₁₁_fn : RecFun where
  name := ⟨11, "wrong"⟩
  recursive := false
  x := ⟨9, "a"⟩
  body := (.letin ⟨10, "p"⟩ (.record [(.var ⟨9, "a"⟩), (.var ⟨9, "a"⟩)]) (.field (.var ⟨10, "p"⟩) 2))
  ρ := [(⟨7, "bump"⟩, bump₇_fn.clos), (⟨2, "sum"⟩, sum₂_fn.clos)]
  spec := wrong₁₁_spec

/-- The result of `wrong` is an integer. -/
theorem wrong₁₁_gives : wrong₁₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [wrong₁₁_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `wrong`. If the proof fails, write one by hand. -/
theorem wrong₁₁_body : wrong₁₁_fn.BodyOk .none [wrong₁₁_fn, bump₇_fn, sum₂_fn] := by
  intro va μ ⟨a₉, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨9, "a"⟩] [] [] []
    (fun (result₁₂_v : Value) (μ' : Store) => ∃ (result₁₂ : Int), result₁₂_v = .int result₁₂ ∧ (result₁₂ = a₉))
    [(⟨11, "wrong"⟩, none), (⟨7, "bump"⟩, none), (⟨2, "sum"⟩, none)] [.value, .value, .value] [] [] true
    (.forall_ .val (.vgives (.record (.cons (.int (.var ⟨9, "a"⟩)) (.cons (.int (.var ⟨9, "a"⟩)) .nil))) (.tmp 0)) (.and (.vok (.field 2 (.tmp 0))) (.forall_ .val (.vgives (.field 2 (.tmp 0)) (.tmp 1)) (.and (.isInt (.tmp 1)) (.forall_ .int (.veq (.tmp 1) (.int (.tmp 2))) (.post .init [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₁₂, hres, h⟩ => .intro a₉ (.intro result₁₂ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int a₉) (Value.cons (Value.int a₉) Value.nil))))) = .ok t0) → ((Outcome.isOk (fieldV t0 2) = true) ∧ (∀ t1 : Value, ((fieldV t0 2) = .ok t1) → ((Value.isInt t1 = true) ∧ (∀ t2 : Int, (t1 = (Value.int t2)) → (∃ (result₁₂ : Int), (Value.int t2) = .int result₁₂ ∧ (result₁₂ = a₉))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `wrong` meets its contract: every call of `wrong` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem wrong₁₁_correct : wrong₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [wrong₁₁_fn, bump₇_fn, sum₂_fn]) (.cons (.cons (.cons .nil sum₂_body) bump₇_body) wrong₁₁_body) (by simp)

/-- The proof obligation of the top-level expression `((sum 1) + (bump 2))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [wrong₁₁_fn, bump₇_fn, sum₂_fn] (.binop .add (.app (.var ⟨2, "sum"⟩) (.int 1)) (.app (.var ⟨7, "bump"⟩) (.int 2))) (fun _ _ => True) [(⟨11, "wrong"⟩, wrong₁₁_fn.clos), (⟨7, "bump"⟩, bump₇_fn.clos), (⟨2, "sum"⟩, sum₂_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨11, "wrong"⟩, none), (⟨7, "bump"⟩, some 1), (⟨2, "sum"⟩, some 1)] [.value, .int, .int] [] []
    (.and (.pre 2 [(.int (.lit 1))] .init) (.forall_ .int .tt (.forall_ .store (.postOf 2 [(.int (.lit 1))] .init (.int (.tmp 0)) (.tmp 1)) (.and (.pre 1 [(.int (.lit 2))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf 1 [(.int (.lit 2))] (.tmp 1) (.int (.tmp 2)) (.tmp 3)) (.post (.tmp 3) [])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, bump₇_gives, sum₂_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((sum₂_spec.pre [(Value.int (1 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (sum₂_spec.post [(Value.int (1 : Int))] (μ) (Value.int t0) (t1)) → ((bump₇_spec.pre [(Value.int (2 : Int))] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (bump₇_spec.post [(Value.int (2 : Int))] (t1) (Value.int t2) (t3)) → True))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, bump₇_spec, sum₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `((sum 1) + (bump 2))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.binop .add (.app (.var ⟨2, "sum"⟩) (.int 1)) (.app (.var ⟨7, "bump"⟩) (.int 2))) (fun _ _ => True) [(⟨11, "wrong"⟩, wrong₁₁_fn.clos), (⟨7, "bump"⟩, bump₇_fn.clos), (⟨2, "sum"⟩, sum₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [wrong₁₁_fn, bump₇_fn, sum₂_fn]) (.cons (.cons (.cons .nil sum₂_body) bump₇_body) wrong₁₁_body) (top1_wp μ)
