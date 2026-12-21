import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `three`. -/
def three₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ (r₂ = 3)
      | _, _, _, _ => False }

/-- `let three x = ...`, with its contract. -/
def three₁_fn : RecFun where
  name := ⟨1, "three"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.listLen (.cons (.var ⟨0, "x"⟩) (.cons (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.cons (.int 0) .nil))))
  ρ := []
  spec := three₁_spec

/-- The result of `three` is an integer. -/
theorem three₁_gives : three₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [three₁_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `three`. If the proof fails, write one by hand. -/
theorem three₁_body : three₁_fn.BodyOk .none [three₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨0, "x"⟩] [] [] []
    (fun (r₂_v : Value) (μ' : Store) => ∃ (r₂ : Int), r₂_v = .int r₂ ∧ (r₂ = 3))
    [(⟨1, "three"⟩, none)] [.value] [] [] true
    (.appS 0 [.init] [(.int (.len (.cons (.int (.var ⟨0, "x"⟩)) (.cons (.int (.add (.var ⟨0, "x"⟩) (.lit 1))) (.cons (.int (.lit 0)) .nil)))))])
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₂, hres, h⟩ => .intro x₀ (.intro r₂ (⟨rfl, hres, h⟩)))
  kernel_show ((∃ (r₂ : Int), (Value.int (Value.length (Value.cons (Value.int x₀) (Value.cons (Value.int (x₀ + (1 : Int))) (Value.cons (Value.int (0 : Int)) Value.nil))))) = .int r₂ ∧ (r₂ = 3)))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `three` meets its contract: every call of `three` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem three₁_correct : three₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [three₁_fn]) (.cons .nil three₁_body) (by simp)

/-- The contract of `more`. -/
def more₅_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₃ : Int), arg0 = .int x₃ ∧ (0 ≤ x₃)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₃ : Int) (r₆ : Int), arg0 = .int x₃ ∧ res = .int r₆ ∧ (r₆ = (x₃ + 3))
      | _, _, _, _ => False }

/-- `let more x = ...`, with its contract. -/
def more₅_fn : RecFun where
  name := ⟨5, "more"⟩
  recursive := false
  x := ⟨3, "x"⟩
  body := (.letin ⟨4, "l"⟩ (.cons (.var ⟨3, "x"⟩) (.cons (.var ⟨3, "x"⟩) .nil)) (.binop .add (.listLen (.cons (.int 0) (.var ⟨4, "l"⟩))) (.var ⟨3, "x"⟩)))
  ρ := [(⟨1, "three"⟩, three₁_fn.clos)]
  spec := more₅_spec

/-- The result of `more` is an integer. -/
theorem more₅_gives : more₅_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [more₅_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `more`. If the proof fails, write one by hand. -/
theorem more₅_body : more₅_fn.BodyOk .none [more₅_fn, three₁_fn] := by
  intro va μ ⟨x₃, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨3, "x"⟩] [] [] []
    (fun (r₆_v : Value) (μ' : Store) => ∃ (r₆ : Int), r₆_v = .int r₆ ∧ (r₆ = (x₃ + 3)))
    [(⟨5, "more"⟩, none), (⟨1, "three"⟩, none)] [.value, .value] [] [] true
    (.appS 0 [.init] [(.int (.add (.len (.cons (.int (.lit 0)) (.cons (.int (.var ⟨3, "x"⟩)) (.cons (.int (.var ⟨3, "x"⟩)) .nil)))) (.var ⟨3, "x"⟩)))])
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₆, hres, h⟩ => .intro x₃ (.intro r₆ (⟨rfl, hres, h⟩)))
  kernel_show ((∃ (r₆ : Int), (Value.int ((Value.length (Value.cons (Value.int (0 : Int)) (Value.cons (Value.int x₃) (Value.cons (Value.int x₃) Value.nil)))) + x₃)) = .int r₆ ∧ (r₆ = (x₃ + 3))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `more` meets its contract: every call of `more` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem more₅_correct : more₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [more₅_fn, three₁_fn]) (.cons (.cons .nil three₁_body) more₅_body) (by simp)

/-- The proof obligation of the top-level expression `((three 5) + (more 2))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [more₅_fn, three₁_fn] (.binop .add (.app (.var ⟨1, "three"⟩) (.int 5)) (.app (.var ⟨5, "more"⟩) (.int 2))) (fun _ _ => True) [(⟨5, "more"⟩, more₅_fn.clos), (⟨1, "three"⟩, three₁_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨5, "more"⟩, some 1), (⟨1, "three"⟩, some 1)] [.int, .int] [] []
    (.and (.appS 3 [.init] [(.int (.lit 5))]) (.forallInt .tt (.forallStore (.appS 4 [.init, (.tmp 1)] [(.int (.lit 5)), (.int (.tmp 0))]) (.and (.appS 1 [(.tmp 1)] [(.int (.lit 2))]) (.forallInt .tt (.forallStore (.appS 2 [(.tmp 1), (.tmp 3)] [(.int (.lit 2)), (.int (.tmp 2))]) (.appS 0 [(.tmp 3)] [])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨more₅_gives, three₁_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((three₁_spec.pre [(Value.int (5 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (three₁_spec.post [(Value.int (5 : Int))] (μ) (Value.int t0) (t1)) → ((more₅_spec.pre [(Value.int (2 : Int))] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (more₅_spec.post [(Value.int (2 : Int))] (t1) (Value.int t2) (t3)) → True))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, more₅_spec, three₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `((three 5) + (more 2))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.binop .add (.app (.var ⟨1, "three"⟩) (.int 5)) (.app (.var ⟨5, "more"⟩) (.int 2))) (fun _ _ => True) [(⟨5, "more"⟩, more₅_fn.clos), (⟨1, "three"⟩, three₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [more₅_fn, three₁_fn]) (.cons (.cons .nil three₁_body) more₅_body) (top1_wp μ)
