import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let tail_length x = ...`, with its contract. -/
def tail_length₃_fn : RecFun where
  name := ⟨3, "tail_length"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.matchList (.cons (.var ⟨0, "x"⟩) (.cons (.int 2) .nil)) (.int 0) ⟨1, "_"⟩ ⟨2, "t"⟩ (.listLen (.var ⟨2, "t"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₄ : Int), arg0 = .int x₀ ∧ res = .int r₄ ∧ (r₄ = 1)
      | _, _, _, _ => False }

/-- The proof obligation of `tail_length`. If the proof fails, write one by hand. -/
theorem tail_length₃_body : tail_length₃_fn.BodyOk .none [tail_length₃_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun r₄ : Int => (r₄ = 1))
    [(⟨3, "tail_length"⟩, none)] [none] [] []
    (.forallVal .tt (.forallVal (.and (.veq (.int (.var ⟨0, "x"⟩)) (.tmp 0)) (.veq (.cons (.int (.lit 2)) .nil) (.tmp 1))) (.and (.isList (.tmp 1)) (.forallInt (.eq (.tmp 2) (.len (.tmp 1))) (.app 0 [(.int (.tmp 2))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Value, True → (∀ t1 : Value, (((Value.int x₀) = t0) ∧ ((Value.cons (Value.int (2 : Int)) Value.nil) = t1)) → ((Value.isProperList t1 = true) ∧ (∀ t2 : Int, (t2 = (Value.length t1)) → ((t2 = 1)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `tail_length` meets its contract: every call of `tail_length` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tail_length₃_correct : tail_length₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [tail_length₃_fn]) (.cons .nil tail_length₃_body) (by simp)

/-- `let count2 x = ...`, with its contract. -/
def count2₁₁_fn : RecFun where
  name := ⟨11, "count2"⟩
  recursive := false
  x := ⟨5, "x"⟩
  body := (.letin ⟨6, "l"⟩ (.cons (.var ⟨5, "x"⟩) (.cons (.var ⟨5, "x"⟩) .nil)) (.matchList (.var ⟨6, "l"⟩) (.int 0) ⟨7, "_"⟩ ⟨8, "t"⟩ (.matchList (.var ⟨8, "t"⟩) (.int 1) ⟨9, "_"⟩ ⟨10, "_"⟩ (.int 2))))
  ρ := [(⟨3, "tail_length"⟩, tail_length₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₅ : Int), arg0 = .int x₅ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₅ : Int) (r₁₂ : Int), arg0 = .int x₅ ∧ res = .int r₁₂ ∧ (r₁₂ = 2)
      | _, _, _, _ => False }

/-- The proof obligation of `count2`. If the proof fails, write one by hand. -/
theorem count2₁₁_body : count2₁₁_fn.BodyOk .none [count2₁₁_fn, tail_length₃_fn] := by
  intro va μ ⟨x₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨5, "x"⟩] [] []
    (fun r₁₂ : Int => (r₁₂ = 2))
    [(⟨11, "count2"⟩, none), (⟨3, "tail_length"⟩, none)] [none, none] [] []
    (.forallVal .tt (.forallVal (.and (.veq (.int (.var ⟨5, "x"⟩)) (.tmp 0)) (.veq (.cons (.int (.var ⟨5, "x"⟩)) .nil) (.tmp 1))) (.and (.isList (.tmp 1)) (.forallVal .tt (.forallVal (.imp (.not (.veq (.tmp 1) .nil)) (.veq (.tmp 1) (.cons (.tmp 2) (.tmp 3)))) (.forallInt (.and (.imp (.veq (.tmp 1) .nil) (.eq (.tmp 4) (.lit 1))) (.imp (.not (.veq (.tmp 1) .nil)) (.eq (.tmp 4) (.lit 2)))) (.forallInt (.eq (.tmp 5) (.tmp 4)) (.app 0 [(.int (.tmp 5))]))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₅ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Value, True → (∀ t1 : Value, (((Value.int x₅) = t0) ∧ ((Value.cons (Value.int x₅) Value.nil) = t1)) → ((Value.isProperList t1 = true) ∧ (∀ t2 : Value, True → (∀ t3 : Value, ((¬ (t1 = Value.nil)) → (t1 = (Value.cons t2 t3))) → (∀ t4 : Int, (((t1 = Value.nil) → (t4 = (1 : Int))) ∧ ((¬ (t1 = Value.nil)) → (t4 = (2 : Int)))) → (∀ t5 : Int, (t5 = t4) → ((t5 = 2))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `count2` meets its contract: every call of `count2` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count2₁₁_correct : count2₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [count2₁₁_fn, tail_length₃_fn]) (.cons (.cons .nil tail_length₃_body) count2₁₁_body) (by simp)

/-- `let empty x = ...`, with its contract. -/
def empty₁₆_fn : RecFun where
  name := ⟨16, "empty"⟩
  recursive := false
  x := ⟨13, "x"⟩
  body := (.matchList .nil (.var ⟨13, "x"⟩) ⟨14, "_"⟩ ⟨15, "_"⟩ (.int 0))
  ρ := [(⟨11, "count2"⟩, count2₁₁_fn.clos), (⟨3, "tail_length"⟩, tail_length₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₃ : Int), arg0 = .int x₁₃ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₃ : Int) (r₁₇ : Int), arg0 = .int x₁₃ ∧ res = .int r₁₇ ∧ (r₁₇ = x₁₃)
      | _, _, _, _ => False }

/-- The proof obligation of `empty`. If the proof fails, write one by hand. -/
theorem empty₁₆_body : empty₁₆_fn.BodyOk .none [empty₁₆_fn, count2₁₁_fn, tail_length₃_fn] := by
  intro va μ ⟨x₁₃, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨13, "x"⟩] [] []
    (fun r₁₇ : Int => (r₁₇ = x₁₃))
    [(⟨16, "empty"⟩, none), (⟨11, "count2"⟩, none), (⟨3, "tail_length"⟩, none)] [none, none, none] [] []
    (.forallVal .tt (.forallVal .tt (.forallInt (.eq (.tmp 2) (.var ⟨13, "x"⟩)) (.app 0 [(.int (.tmp 2))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₁₃ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Value, True → (∀ t1 : Value, True → (∀ t2 : Int, (t2 = x₁₃) → ((t2 = x₁₃))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `empty` meets its contract: every call of `empty` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem empty₁₆_correct : empty₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [empty₁₆_fn, count2₁₁_fn, tail_length₃_fn]) (.cons (.cons (.cons .nil tail_length₃_body) count2₁₁_body) empty₁₆_body) (by simp)

/-- The contract of `empty` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def empty₁₆_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₁₃] => True
    | _ => False
  post := fun
    | [.int x₁₃, .int r₁₇] => (r₁₇ = x₁₃)
    | _ => False

/-- `empty₁₆_ispec` says what the contract of `empty` says. -/
theorem empty₁₆_link : empty₁₆_ispec.Link empty₁₆_fn.spec := by
  constructor
  · intro vs _ h
    simp only [empty₁₆_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [empty₁₆_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `count2` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def count2₁₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₅] => True
    | _ => False
  post := fun
    | [.int x₅, .int r₁₂] => (r₁₂ = 2)
    | _ => False

/-- `count2₁₁_ispec` says what the contract of `count2` says. -/
theorem count2₁₁_link : count2₁₁_ispec.Link count2₁₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [count2₁₁_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [count2₁₁_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `tail_length` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def tail_length₃_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => True
    | _ => False
  post := fun
    | [.int x₀, .int r₄] => (r₄ = 1)
    | _ => False

/-- `tail_length₃_ispec` says what the contract of `tail_length` says. -/
theorem tail_length₃_link : tail_length₃_ispec.Link tail_length₃_fn.spec := by
  constructor
  · intro vs _ h
    simp only [tail_length₃_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [tail_length₃_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(((tail_length 1) + (count2 2)) + (empty 3))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [empty₁₆_fn, count2₁₁_fn, tail_length₃_fn] (.binop .add (.binop .add (.app (.var ⟨3, "tail_length"⟩) (.int 1)) (.app (.var ⟨11, "count2"⟩) (.int 2))) (.app (.var ⟨16, "empty"⟩) (.int 3))) (fun _ _ => True) [(⟨16, "empty"⟩, empty₁₆_fn.clos), (⟨11, "count2"⟩, count2₁₁_fn.clos), (⟨3, "tail_length"⟩, tail_length₃_fn.clos)] μ := by
  apply Vc.vc_top [(⟨16, "empty"⟩, some 1), (⟨11, "count2"⟩, some 1), (⟨3, "tail_length"⟩, some 1)] [some empty₁₆_ispec, some count2₁₁_ispec, some tail_length₃_ispec]
    (.and (.app 5 [(.int (.lit 1))]) (.forallInt (.app 6 [(.int (.lit 1)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.lit 2))]) (.forallInt (.app 4 [(.int (.lit 2)), (.int (.tmp 1))]) (.app 1 [(.int (.lit 3))])))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨empty₁₆_link, count2₁₁_link, tail_length₃_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((True) ∧ (∀ t0 : Int, ((t0 = 1)) → ((True) ∧ (∀ t1 : Int, ((t1 = 2)) → (True)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(((tail_length 1) + (count2 2)) + (empty 3))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.binop .add (.binop .add (.app (.var ⟨3, "tail_length"⟩) (.int 1)) (.app (.var ⟨11, "count2"⟩) (.int 2))) (.app (.var ⟨16, "empty"⟩) (.int 3))) (fun _ _ => True) [(⟨16, "empty"⟩, empty₁₆_fn.clos), (⟨11, "count2"⟩, count2₁₁_fn.clos), (⟨3, "tail_length"⟩, tail_length₃_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [empty₁₆_fn, count2₁₁_fn, tail_length₃_fn]) (.cons (.cons (.cons .nil tail_length₃_body) count2₁₁_body) empty₁₆_body) (top1_wp μ)
