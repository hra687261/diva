import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `tail_length`. -/
def tail_length₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₄ : Int), arg0 = .int x₀ ∧ res = .int r₄ ∧ (r₄ = 1)
      | _, _, _, _ => False }

/-- `let tail_length x = ...`, with its contract. -/
def tail_length₃_fn : RecFun where
  name := ⟨3, "tail_length"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.matchList (.cons (.var ⟨0, "x"⟩) (.cons (.int 2) .nil)) (.int 0) ⟨1, "_"⟩ ⟨2, "t"⟩ (.listLen (.var ⟨2, "t"⟩)))
  ρ := []
  spec := tail_length₃_spec

/-- The result of `tail_length` is an integer. -/
theorem tail_length₃_gives : tail_length₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [tail_length₃_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `tail_length`. If the proof fails, write one by hand. -/
theorem tail_length₃_body : tail_length₃_fn.BodyOk .none [tail_length₃_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] [] []
    (fun (r₄_v : Value) (μ' : Store) => ∃ (r₄ : Int), r₄_v = .int r₄ ∧ (r₄ = 1))
    [(⟨3, "tail_length"⟩, none)] [.value] [] [] true
    (.forall_ .val .tt (.forall_ .val (.and (.veq (.int (.var ⟨0, "x"⟩)) (.tmp 0)) (.veq (.cons (.int (.lit 2)) .nil) (.tmp 1))) (.and (.isList (.tmp 1)) (.forall_ .int (.eq (.tmp 2) (.len (.tmp 1))) (.post .init [(.int (.tmp 2))])))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₄, hres, h⟩ => .intro x₀ (.intro r₄ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Value, True → (∀ t1 : Value, (((Value.int x₀) = t0) ∧ ((Value.cons (Value.int (2 : Int)) Value.nil) = t1)) → ((Value.isProperList t1 = true) ∧ (∀ t2 : Int, (t2 = (Value.length t1)) → (∃ (r₄ : Int), (Value.int t2) = .int r₄ ∧ (r₄ = 1)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `tail_length` meets its contract: every call of `tail_length` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tail_length₃_correct : tail_length₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [tail_length₃_fn]) (.cons .nil tail_length₃_body) (by simp)

/-- The contract of `count2`. -/
def count2₁₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₅ : Int), arg0 = .int x₅ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₅ : Int) (r₁₂ : Int), arg0 = .int x₅ ∧ res = .int r₁₂ ∧ (r₁₂ = 2)
      | _, _, _, _ => False }

/-- `let count2 x = ...`, with its contract. -/
def count2₁₁_fn : RecFun where
  name := ⟨11, "count2"⟩
  recursive := false
  x := ⟨5, "x"⟩
  body := (.letin ⟨6, "l"⟩ (.cons (.var ⟨5, "x"⟩) (.cons (.var ⟨5, "x"⟩) .nil)) (.matchList (.var ⟨6, "l"⟩) (.int 0) ⟨7, "_"⟩ ⟨8, "t"⟩ (.matchList (.var ⟨8, "t"⟩) (.int 1) ⟨9, "_"⟩ ⟨10, "_"⟩ (.int 2))))
  ρ := [(⟨3, "tail_length"⟩, tail_length₃_fn.clos)]
  spec := count2₁₁_spec

/-- The result of `count2` is an integer. -/
theorem count2₁₁_gives : count2₁₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [count2₁₁_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `count2`. If the proof fails, write one by hand. -/
theorem count2₁₁_body : count2₁₁_fn.BodyOk .none [count2₁₁_fn, tail_length₃_fn] := by
  intro va μ ⟨x₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨5, "x"⟩] [] [] []
    (fun (r₁₂_v : Value) (μ' : Store) => ∃ (r₁₂ : Int), r₁₂_v = .int r₁₂ ∧ (r₁₂ = 2))
    [(⟨11, "count2"⟩, none), (⟨3, "tail_length"⟩, none)] [.value, .value] [] [] true
    (.forall_ .val .tt (.forall_ .val (.and (.veq (.int (.var ⟨5, "x"⟩)) (.tmp 0)) (.veq (.cons (.int (.var ⟨5, "x"⟩)) .nil) (.tmp 1))) (.and (.isList (.tmp 1)) (.forall_ .val .tt (.forall_ .val (.imp (.not (.veq (.tmp 1) .nil)) (.veq (.tmp 1) (.cons (.tmp 2) (.tmp 3)))) (.forall_ .int (.and (.imp (.veq (.tmp 1) .nil) (.eq (.tmp 4) (.lit 1))) (.imp (.not (.veq (.tmp 1) .nil)) (.eq (.tmp 4) (.lit 2)))) (.forall_ .int (.eq (.tmp 5) (.tmp 4)) (.post .init [(.int (.tmp 5))]))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₁₂, hres, h⟩ => .intro x₅ (.intro r₁₂ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Value, True → (∀ t1 : Value, (((Value.int x₅) = t0) ∧ ((Value.cons (Value.int x₅) Value.nil) = t1)) → ((Value.isProperList t1 = true) ∧ (∀ t2 : Value, True → (∀ t3 : Value, ((¬ (t1 = Value.nil)) → (t1 = (Value.cons t2 t3))) → (∀ t4 : Int, (((t1 = Value.nil) → (t4 = (1 : Int))) ∧ ((¬ (t1 = Value.nil)) → (t4 = (2 : Int)))) → (∀ t5 : Int, (t5 = t4) → (∃ (r₁₂ : Int), (Value.int t5) = .int r₁₂ ∧ (r₁₂ = 2))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `count2` meets its contract: every call of `count2` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count2₁₁_correct : count2₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [count2₁₁_fn, tail_length₃_fn]) (.cons (.cons .nil tail_length₃_body) count2₁₁_body) (by simp)

/-- The contract of `empty`. -/
def empty₁₆_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₃ : Int), arg0 = .int x₁₃ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₃ : Int) (r₁₇ : Int), arg0 = .int x₁₃ ∧ res = .int r₁₇ ∧ (r₁₇ = x₁₃)
      | _, _, _, _ => False }

/-- `let empty x = ...`, with its contract. -/
def empty₁₆_fn : RecFun where
  name := ⟨16, "empty"⟩
  recursive := false
  x := ⟨13, "x"⟩
  body := (.matchList .nil (.var ⟨13, "x"⟩) ⟨14, "_"⟩ ⟨15, "_"⟩ (.int 0))
  ρ := [(⟨11, "count2"⟩, count2₁₁_fn.clos), (⟨3, "tail_length"⟩, tail_length₃_fn.clos)]
  spec := empty₁₆_spec

/-- The result of `empty` is an integer. -/
theorem empty₁₆_gives : empty₁₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [empty₁₆_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `empty`. If the proof fails, write one by hand. -/
theorem empty₁₆_body : empty₁₆_fn.BodyOk .none [empty₁₆_fn, count2₁₁_fn, tail_length₃_fn] := by
  intro va μ ⟨x₁₃, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨13, "x"⟩] [] [] []
    (fun (r₁₇_v : Value) (μ' : Store) => ∃ (r₁₇ : Int), r₁₇_v = .int r₁₇ ∧ (r₁₇ = x₁₃))
    [(⟨16, "empty"⟩, none), (⟨11, "count2"⟩, none), (⟨3, "tail_length"⟩, none)] [.value, .value, .value] [] [] true
    (.forall_ .val .tt (.forall_ .val .tt (.forall_ .int (.eq (.tmp 2) (.var ⟨13, "x"⟩)) (.post .init [(.int (.tmp 2))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₁₇, hres, h⟩ => .intro x₁₃ (.intro r₁₇ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Value, True → (∀ t1 : Value, True → (∀ t2 : Int, (t2 = x₁₃) → (∃ (r₁₇ : Int), (Value.int t2) = .int r₁₇ ∧ (r₁₇ = x₁₃))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `empty` meets its contract: every call of `empty` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem empty₁₆_correct : empty₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [empty₁₆_fn, count2₁₁_fn, tail_length₃_fn]) (.cons (.cons (.cons .nil tail_length₃_body) count2₁₁_body) empty₁₆_body) (by simp)

/-- The proof obligation of the top-level expression `(((tail_length 1) + (count2 2)) + (empty 3))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [empty₁₆_fn, count2₁₁_fn, tail_length₃_fn] (.binop .add (.binop .add (.app (.var ⟨3, "tail_length"⟩) (.int 1)) (.app (.var ⟨11, "count2"⟩) (.int 2))) (.app (.var ⟨16, "empty"⟩) (.int 3))) (fun _ _ => True) [(⟨16, "empty"⟩, empty₁₆_fn.clos), (⟨11, "count2"⟩, count2₁₁_fn.clos), (⟨3, "tail_length"⟩, tail_length₃_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨16, "empty"⟩, some 1), (⟨11, "count2"⟩, some 1), (⟨3, "tail_length"⟩, some 1)] [.int, .int, .int] [] []
    (.and (.pre 2 [(.int (.lit 1))] .init) (.forall_ .int .tt (.forall_ .store (.postOf 2 [(.int (.lit 1))] .init (.int (.tmp 0)) (.tmp 1)) (.and (.pre 1 [(.int (.lit 2))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf 1 [(.int (.lit 2))] (.tmp 1) (.int (.tmp 2)) (.tmp 3)) (.and (.pre 0 [(.int (.lit 3))] (.tmp 3)) (.forall_ .int .tt (.forall_ .store (.postOf 0 [(.int (.lit 3))] (.tmp 3) (.int (.tmp 4)) (.tmp 5)) (.post (.tmp 5) []))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨empty₁₆_gives, count2₁₁_gives, tail_length₃_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((tail_length₃_spec.pre [(Value.int (1 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (tail_length₃_spec.post [(Value.int (1 : Int))] (μ) (Value.int t0) (t1)) → ((count2₁₁_spec.pre [(Value.int (2 : Int))] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (count2₁₁_spec.post [(Value.int (2 : Int))] (t1) (Value.int t2) (t3)) → ((empty₁₆_spec.pre [(Value.int (3 : Int))] (t3)) ∧ (∀ t4 : Int, True → (∀ t5 : Store, (empty₁₆_spec.post [(Value.int (3 : Int))] (t3) (Value.int t4) (t5)) → True)))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, empty₁₆_spec, count2₁₁_spec, tail_length₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(((tail_length 1) + (count2 2)) + (empty 3))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.binop .add (.binop .add (.app (.var ⟨3, "tail_length"⟩) (.int 1)) (.app (.var ⟨11, "count2"⟩) (.int 2))) (.app (.var ⟨16, "empty"⟩) (.int 3))) (fun _ _ => True) [(⟨16, "empty"⟩, empty₁₆_fn.clos), (⟨11, "count2"⟩, count2₁₁_fn.clos), (⟨3, "tail_length"⟩, tail_length₃_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [empty₁₆_fn, count2₁₁_fn, tail_length₃_fn]) (.cons (.cons (.cons .nil tail_length₃_body) count2₁₁_body) empty₁₆_body) (top1_wp μ)
