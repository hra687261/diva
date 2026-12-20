import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let both a b = ...`, with its contract. -/
def both₂_fn : RecFun where
  name := ⟨2, "both"⟩
  recursive := false
  x := ⟨0, "a"⟩
  rest := [⟨1, "b"⟩]
  body := (.ite (.var ⟨0, "a"⟩) (.var ⟨1, "b"⟩) (.bool false))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₀ : Bool) (b₁ : Bool), arg0 = .bool a₀ ∧ arg1 = .bool b₁ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₀ : Bool) (b₁ : Bool) (r₃ : Bool), arg0 = .bool a₀ ∧ arg1 = .bool b₁ ∧ res = .bool r₃ ∧ ((r₃ = true) ↔ ((a₀ = true) ∧ (b₁ = true)))
      | _, _, _, _ => False }

/-- The proof obligation of `both`. If the proof fails, write one by hand. -/
theorem both₂_body : both₂_fn.BodyOk .none [both₂_fn] := by
  intro va0 va1 μ ⟨a₀_b, b₁_b, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body_bool [] [] [⟨0, "a"⟩, ⟨1, "b"⟩]
    (fun r₃ : Bool => ((r₃ = true) ↔ ((a₀_b = true) ∧ (b₁_b = true))))
    [(⟨2, "both"⟩, none)] [none] [] []
    (.and (.imp (.and (.not (.eq (.var ⟨0, "a"⟩) (.lit 0))) (.not (.eq (.var ⟨1, "b"⟩) (.lit 0)))) (.app 0 [(.int (.lit 1))])) (.imp (.not (.and (.not (.eq (.var ⟨0, "a"⟩) (.lit 0))) (.not (.eq (.var ⟨1, "b"⟩) (.lit 0))))) (.app 0 [(.int (.lit 0))])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro a₀_b (.intro b₁_b (.intro r (⟨rfl, rfl, rfl, h⟩))))
  kernel_show (let a₀ : Int := (if a₀_b then 1 else 0); let b₁ : Int := (if b₁_b then 1 else 0); ((((¬ (a₀ = (0 : Int))) ∧ (¬ (b₁ = (0 : Int)))) → ((((decide ((1 : Int) ≠ 0)) = true) ↔ ((a₀_b = true) ∧ (b₁_b = true))))) ∧ ((¬ ((¬ (a₀ = (0 : Int))) ∧ (¬ (b₁ = (0 : Int))))) → ((((decide ((0 : Int) ≠ 0)) = true) ↔ ((a₀_b = true) ∧ (b₁_b = true)))))))
  all_goals cases a₀_b
  all_goals cases b₁_b
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hpre ⊢
  all_goals split_omega

/-- `both` meets its contract: every call of `both` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem both₂_correct : both₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [both₂_fn]) (.cons .nil both₂_body) (by simp)

/-- `let rec length l = ...`, with its contract. -/
def length₄_fn : RecFun where
  name := ⟨4, "length"⟩
  recursive := true
  x := ⟨5, "l"⟩
  body := (.matchList (.var ⟨5, "l"⟩) (.int 0) ⟨6, "_"⟩ ⟨7, "t"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨4, "length"⟩) (.var ⟨7, "t"⟩))) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨2, "both"⟩, both₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₅ : Diva.Value), arg0 = l₅ ∧ l₅.isProperList = true ∧ ((Diva.Value.length l₅) ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₅ : Diva.Value) (r₉ : Int), arg0 = l₅ ∧ l₅.isProperList = true ∧ res = .int r₉ ∧ ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ = (Diva.Value.length l₅))
      | _, _, _, _ => False }

/-- The contract of `length` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def length₄_ispec : Vc.IntSpec where
  pre := fun
    | [l₅] => (l₅.isProperList = true) ∧ ((Diva.Value.length l₅) ≤ 100)
    | _ => False
  post := fun
    | [l₅, .int r₉] => ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ = (Diva.Value.length l₅))
    | _ => False

/-- `length₄_ispec` says what the contract of `length` says. -/
theorem length₄_link : length₄_ispec.Link length₄_fn.spec := by
  constructor
  · intro vs _ h
    simp only [length₄_ispec] at h
    split at h
    · obtain ⟨hl0, h⟩ := h
      exact ⟨_, rfl, hl0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [length₄_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, _, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `length`. If the proof fails, write one by hand. -/
theorem length₄_body : length₄_fn.BodyOk .none [length₄_fn, both₂_fn] := by
  intro va μ ⟨l₅, hva, hl, hpre⟩
  subst va
  apply Vc.vc_body [] [⟨5, "l"⟩] []
    (fun r₉ : Int => ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ = (Diva.Value.length l₅)))
    [(⟨4, "length"⟩, some 1), (⟨2, "both"⟩, none)] [some length₄_ispec, none] [] []
    (.and (.isList (.var ⟨5, "l"⟩)) (.forallVal .tt (.forallVal (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.veq (.var ⟨5, "l"⟩) (.cons (.tmp 0) (.tmp 1)))) (.and (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.app 1 [(.tmp 1)])) (.forallInt (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.app 2 [(.tmp 1), (.int (.tmp 2))])) (.forallInt (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.eq (.tmp 3) (.add (.lit 1) (.tmp 2)))) (.and (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.and (.le (.lit (-4611686018427387904)) (.tmp 3)) (.le (.tmp 3) (.lit 4611686018427387903)))) (.forallInt (.and (.imp (.veq (.var ⟨5, "l"⟩) .nil) (.eq (.tmp 4) (.lit 0))) (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.eq (.tmp 4) (.tmp 3)))) (.app 0 [(.int (.tmp 4))])))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨length₄_link, trivial, trivial⟩) trivial
    (fun r _ h => .intro l₅ (.intro r (⟨rfl, hl, rfl, h⟩)))
  kernel_show (((Value.isProperList l₅ = true) ∧ (∀ t0 : Value, True → (∀ t1 : Value, ((¬ (l₅ = Value.nil)) → (l₅ = (Value.cons t0 t1))) → (((¬ (l₅ = Value.nil)) → ((t1.isProperList = true) ∧ ((Diva.Value.length t1) ≤ 100))) ∧ (∀ t2 : Int, ((¬ (l₅ = Value.nil)) → (((-4611686018427387904) ≤ t2) ∧ (t2 ≤ 4611686018427387903) ∧ (t2 = (Diva.Value.length t1)))) → (∀ t3 : Int, ((¬ (l₅ = Value.nil)) → (t3 = ((1 : Int) + t2))) → (((¬ (l₅ = Value.nil)) → (((-4611686018427387904 : Int) ≤ t3) ∧ (t3 ≤ (4611686018427387903 : Int)))) ∧ (∀ t4 : Int, (((l₅ = Value.nil) → (t4 = (0 : Int))) ∧ ((¬ (l₅ = Value.nil)) → (t4 = t3))) → (((-4611686018427387904) ≤ t4) ∧ (t4 ≤ 4611686018427387903) ∧ (t4 = (Diva.Value.length l₅))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `length` meets its contract: every call of `length` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem length₄_correct : length₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [length₄_fn, both₂_fn]) (.cons (.cons .nil both₂_body) length₄_body) (by simp)

/-- `let has_two l = ...`, with its contract. -/
def has_two₁₅_fn : RecFun where
  name := ⟨15, "has_two"⟩
  recursive := false
  x := ⟨10, "l"⟩
  body := (.matchList (.var ⟨10, "l"⟩) (.bool false) ⟨11, "_"⟩ ⟨12, "%t1"⟩ (.matchList (.var ⟨12, "%t1"⟩) (.bool false) ⟨13, "_"⟩ ⟨14, "_"⟩ (.bool true)))
  ρ := [(⟨4, "length"⟩, length₄_fn.clos), (⟨2, "both"⟩, both₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₀ : Diva.Value), arg0 = l₁₀ ∧ l₁₀.isProperList = true ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₀ : Diva.Value) (r₁₆ : Bool), arg0 = l₁₀ ∧ l₁₀.isProperList = true ∧ res = .bool r₁₆ ∧ ((r₁₆ = true) ↔ ((Diva.Value.length l₁₀) ≥ 2))
      | _, _, _, _ => False }

/-- The proof obligation of `has_two`. If the proof fails, write one by hand. -/
theorem has_two₁₅_body : has_two₁₅_fn.BodyOk .none [has_two₁₅_fn, length₄_fn, both₂_fn] := by
  intro va μ ⟨l₁₀, hva, hl, hpre⟩
  subst va
  apply Vc.vc_body_bool [] [⟨10, "l"⟩] []
    (fun r₁₆ : Bool => ((r₁₆ = true) ↔ ((Diva.Value.length l₁₀) ≥ 2)))
    [(⟨15, "has_two"⟩, none), (⟨4, "length"⟩, none), (⟨2, "both"⟩, none)] [none, none, none] [] []
    (.and (.isList (.var ⟨10, "l"⟩)) (.forallVal .tt (.forallVal (.imp (.not (.veq (.var ⟨10, "l"⟩) .nil)) (.veq (.var ⟨10, "l"⟩) (.cons (.tmp 0) (.tmp 1)))) (.and (.imp (.not (.veq (.var ⟨10, "l"⟩) .nil)) (.isList (.tmp 1))) (.forallVal .tt (.forallVal (.imp (.not (.veq (.var ⟨10, "l"⟩) .nil)) (.imp (.not (.veq (.tmp 1) .nil)) (.veq (.tmp 1) (.cons (.tmp 2) (.tmp 3))))) (.and (.imp (.and (.not (.veq (.var ⟨10, "l"⟩) .nil)) (.not (.veq (.tmp 1) .nil))) (.app 0 [(.int (.lit 1))])) (.imp (.not (.and (.not (.veq (.var ⟨10, "l"⟩) .nil)) (.not (.veq (.tmp 1) .nil)))) (.app 0 [(.int (.lit 0))])))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro l₁₀ (.intro r (⟨rfl, hl, rfl, h⟩)))
  kernel_show (((Value.isProperList l₁₀ = true) ∧ (∀ t0 : Value, True → (∀ t1 : Value, ((¬ (l₁₀ = Value.nil)) → (l₁₀ = (Value.cons t0 t1))) → (((¬ (l₁₀ = Value.nil)) → (Value.isProperList t1 = true)) ∧ (∀ t2 : Value, True → (∀ t3 : Value, ((¬ (l₁₀ = Value.nil)) → ((¬ (t1 = Value.nil)) → (t1 = (Value.cons t2 t3)))) → ((((¬ (l₁₀ = Value.nil)) ∧ (¬ (t1 = Value.nil))) → ((((decide ((1 : Int) ≠ 0)) = true) ↔ ((Diva.Value.length l₁₀) ≥ 2)))) ∧ ((¬ ((¬ (l₁₀ = Value.nil)) ∧ (¬ (t1 = Value.nil)))) → ((((decide ((0 : Int) ≠ 0)) = true) ↔ ((Diva.Value.length l₁₀) ≥ 2))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hpre ⊢
  all_goals split_omega

/-- `has_two` meets its contract: every call of `has_two` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem has_two₁₅_correct : has_two₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [has_two₁₅_fn, length₄_fn, both₂_fn]) (.cons (.cons (.cons .nil both₂_body) length₄_body) has_two₁₅_body) (by simp)

/-- `let size l = ...`, with its contract. -/
def size₁₈_fn : RecFun where
  name := ⟨18, "size"⟩
  recursive := false
  x := ⟨17, "l"⟩
  body := (.app (.var ⟨4, "length"⟩) (.var ⟨17, "l"⟩))
  ρ := [(⟨15, "has_two"⟩, has_two₁₅_fn.clos), (⟨4, "length"⟩, length₄_fn.clos), (⟨2, "both"⟩, both₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₇ : Diva.Value), arg0 = l₁₇ ∧ (l₁₇.isProperList = true ∧ l₁₇.allInts = true) ∧ ((Diva.Value.length l₁₇) ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₇ : Diva.Value) (r₁₉ : Int), arg0 = l₁₇ ∧ (l₁₇.isProperList = true ∧ l₁₇.allInts = true) ∧ res = .int r₁₉ ∧ ((-4611686018427387904) ≤ r₁₉) ∧ (r₁₉ ≤ 4611686018427387903) ∧ (r₁₉ = (Diva.Value.length l₁₇))
      | _, _, _, _ => False }

/-- The proof obligation of `size`. If the proof fails, write one by hand. -/
theorem size₁₈_body : size₁₈_fn.BodyOk .none [size₁₈_fn, has_two₁₅_fn, length₄_fn, both₂_fn] := by
  intro va μ ⟨l₁₇, hva, hl, hpre⟩
  subst va
  apply Vc.vc_body [] [⟨17, "l"⟩] []
    (fun r₁₉ : Int => ((-4611686018427387904) ≤ r₁₉) ∧ (r₁₉ ≤ 4611686018427387903) ∧ (r₁₉ = (Diva.Value.length l₁₇)))
    [(⟨18, "size"⟩, none), (⟨15, "has_two"⟩, none), (⟨4, "length"⟩, some 1), (⟨2, "both"⟩, none)] [none, none, some length₄_ispec, none] [] []
    (.and (.app 5 [(.var ⟨17, "l"⟩)]) (.forallInt (.app 6 [(.var ⟨17, "l"⟩), (.int (.tmp 0))]) (.app 0 [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, length₄_link, trivial, trivial⟩) trivial
    (fun r _ h => .intro l₁₇ (.intro r (⟨rfl, hl, rfl, h⟩)))
  kernel_show ((((l₁₇.isProperList = true) ∧ ((Diva.Value.length l₁₇) ≤ 100)) ∧ (∀ t0 : Int, (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (Diva.Value.length l₁₇))) → (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (Diva.Value.length l₁₇))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `size` meets its contract: every call of `size` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem size₁₈_correct : size₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [size₁₈_fn, has_two₁₅_fn, length₄_fn, both₂_fn]) (.cons (.cons (.cons (.cons .nil both₂_body) length₄_body) has_two₁₅_body) size₁₈_body) (by simp)

/-- `let rec count_pos l = ...`, with its contract. -/
def count_pos₂₀_fn : RecFun where
  name := ⟨20, "count_pos"⟩
  recursive := true
  x := ⟨21, "l"⟩
  body := (.matchList (.var ⟨21, "l"⟩) (.int 0) ⟨22, "x"⟩ ⟨23, "t"⟩ (.letin ⟨24, "%t3"⟩ (.app (.var ⟨20, "count_pos"⟩) (.var ⟨23, "t"⟩)) (.letin ⟨25, "%t2"⟩ (.ite (.binop .gt (.var ⟨22, "x"⟩) (.int 0)) (.int 1) (.int 0)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨25, "%t2"⟩) (.var ⟨24, "%t3"⟩)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))))
  ρ := [(⟨18, "size"⟩, size₁₈_fn.clos), (⟨15, "has_two"⟩, has_two₁₅_fn.clos), (⟨4, "length"⟩, length₄_fn.clos), (⟨2, "both"⟩, both₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (l₂₁ : Diva.Value), arg0 = l₂₁ ∧ (l₂₁.isProperList = true ∧ l₂₁.allInts = true) ∧ ((Diva.Value.length l₂₁) ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₂₁ : Diva.Value) (r₂₇ : Int), arg0 = l₂₁ ∧ (l₂₁.isProperList = true ∧ l₂₁.allInts = true) ∧ res = .int r₂₇ ∧ ((-4611686018427387904) ≤ r₂₇) ∧ (r₂₇ ≤ 4611686018427387903) ∧ ((0 ≤ r₂₇) ∧ (r₂₇ ≤ (Diva.Value.length l₂₁)))
      | _, _, _, _ => False }

/-- The contract of `count_pos` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def count_pos₂₀_ispec : Vc.IntSpec where
  pre := fun
    | [l₂₁] => ((l₂₁.isProperList = true ∧ l₂₁.allInts = true)) ∧ ((Diva.Value.length l₂₁) ≤ 100)
    | _ => False
  post := fun
    | [l₂₁, .int r₂₇] => ((-4611686018427387904) ≤ r₂₇) ∧ (r₂₇ ≤ 4611686018427387903) ∧ ((0 ≤ r₂₇) ∧ (r₂₇ ≤ (Diva.Value.length l₂₁)))
    | _ => False

/-- `count_pos₂₀_ispec` says what the contract of `count_pos` says. -/
theorem count_pos₂₀_link : count_pos₂₀_ispec.Link count_pos₂₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [count_pos₂₀_ispec] at h
    split at h
    · obtain ⟨hl0, h⟩ := h
      exact ⟨_, rfl, hl0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [count_pos₂₀_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, _, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `count_pos`. If the proof fails, write one by hand. -/
theorem count_pos₂₀_body : count_pos₂₀_fn.BodyOk .none [count_pos₂₀_fn, size₁₈_fn, has_two₁₅_fn, length₄_fn, both₂_fn] := by
  intro va μ ⟨l₂₁, hva, hl, hpre⟩
  subst va
  apply Vc.vc_body [] [⟨21, "l"⟩] []
    (fun r₂₇ : Int => ((-4611686018427387904) ≤ r₂₇) ∧ (r₂₇ ≤ 4611686018427387903) ∧ ((0 ≤ r₂₇) ∧ (r₂₇ ≤ (Diva.Value.length l₂₁))))
    [(⟨20, "count_pos"⟩, some 1), (⟨18, "size"⟩, none), (⟨15, "has_two"⟩, none), (⟨4, "length"⟩, none), (⟨2, "both"⟩, none)] [some count_pos₂₀_ispec, none, none, none, none] [] []
    (.and (.isList (.var ⟨21, "l"⟩)) (.forallVal .tt (.forallVal (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.veq (.var ⟨21, "l"⟩) (.cons (.tmp 0) (.tmp 1)))) (.and (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.app 1 [(.tmp 1)])) (.forallInt (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.app 2 [(.tmp 1), (.int (.tmp 2))])) (.forallInt (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.eq (.tmp 3) (.tmp 2))) (.and (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.isInt (.tmp 0))) (.forallInt (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.veq (.tmp 0) (.int (.tmp 4)))) (.forallInt (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.and (.imp (.lt (.lit 0) (.tmp 4)) (.eq (.tmp 5) (.lit 1))) (.imp (.not (.lt (.lit 0) (.tmp 4))) (.eq (.tmp 5) (.lit 0))))) (.forallInt (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.eq (.tmp 6) (.tmp 5))) (.forallInt (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.eq (.tmp 7) (.add (.tmp 6) (.tmp 3)))) (.and (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.and (.le (.lit (-4611686018427387904)) (.tmp 7)) (.le (.tmp 7) (.lit 4611686018427387903)))) (.forallInt (.and (.imp (.veq (.var ⟨21, "l"⟩) .nil) (.eq (.tmp 8) (.lit 0))) (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.eq (.tmp 8) (.tmp 7)))) (.app 0 [(.int (.tmp 8))]))))))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨count_pos₂₀_link, trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro l₂₁ (.intro r (⟨rfl, hl, rfl, h⟩)))
  kernel_show (((Value.isProperList l₂₁ = true) ∧ (∀ t0 : Value, True → (∀ t1 : Value, ((¬ (l₂₁ = Value.nil)) → (l₂₁ = (Value.cons t0 t1))) → (((¬ (l₂₁ = Value.nil)) → (((t1.isProperList = true ∧ t1.allInts = true)) ∧ ((Diva.Value.length t1) ≤ 100))) ∧ (∀ t2 : Int, ((¬ (l₂₁ = Value.nil)) → (((-4611686018427387904) ≤ t2) ∧ (t2 ≤ 4611686018427387903) ∧ ((0 ≤ t2) ∧ (t2 ≤ (Diva.Value.length t1))))) → (∀ t3 : Int, ((¬ (l₂₁ = Value.nil)) → (t3 = t2)) → (((¬ (l₂₁ = Value.nil)) → (Value.isInt t0 = true)) ∧ (∀ t4 : Int, ((¬ (l₂₁ = Value.nil)) → (t0 = (Value.int t4))) → (∀ t5 : Int, ((¬ (l₂₁ = Value.nil)) → ((((0 : Int) < t4) → (t5 = (1 : Int))) ∧ ((¬ ((0 : Int) < t4)) → (t5 = (0 : Int))))) → (∀ t6 : Int, ((¬ (l₂₁ = Value.nil)) → (t6 = t5)) → (∀ t7 : Int, ((¬ (l₂₁ = Value.nil)) → (t7 = (t6 + t3))) → (((¬ (l₂₁ = Value.nil)) → (((-4611686018427387904 : Int) ≤ t7) ∧ (t7 ≤ (4611686018427387903 : Int)))) ∧ (∀ t8 : Int, (((l₂₁ = Value.nil) → (t8 = (0 : Int))) ∧ ((¬ (l₂₁ = Value.nil)) → (t8 = t7))) → (((-4611686018427387904) ≤ t8) ∧ (t8 ≤ 4611686018427387903) ∧ ((0 ≤ t8) ∧ (t8 ≤ (Diva.Value.length l₂₁))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `count_pos` meets its contract: every call of `count_pos` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count_pos₂₀_correct : count_pos₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [count_pos₂₀_fn, size₁₈_fn, has_two₁₅_fn, length₄_fn, both₂_fn]) (.cons (.cons (.cons (.cons (.cons .nil both₂_body) length₄_body) has_two₁₅_body) size₁₈_body) count_pos₂₀_body) (by simp)

/-- The contract of `has_two` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def has_two₁₅_ispec : Vc.IntSpec where
  pre := fun
    | [l₁₀] => (l₁₀.isProperList = true) ∧ True
    | _ => False
  post := fun
    | [l₁₀, .bool r₁₆] => ((r₁₆ = true) ↔ ((Diva.Value.length l₁₀) ≥ 2))
    | _ => False
  res := .bool

/-- `has_two₁₅_ispec` says what the contract of `has_two` says. -/
theorem has_two₁₅_link : has_two₁₅_ispec.Link has_two₁₅_fn.spec := by
  constructor
  · intro vs _ h
    simp only [has_two₁₅_ispec] at h
    split at h
    · obtain ⟨hl0, h⟩ := h
      exact ⟨_, rfl, hl0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [has_two₁₅_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, _, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `both` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def both₂_ispec : Vc.IntSpec where
  pre := fun
    | [.bool a₀, .bool b₁] => True
    | _ => False
  post := fun
    | [.bool a₀, .bool b₁, .bool r₃] => ((r₃ = true) ↔ ((a₀ = true) ∧ (b₁ = true)))
    | _ => False
  res := .bool

/-- `both₂_ispec` says what the contract of `both` says. -/
theorem both₂_link : both₂_ispec.Link both₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [both₂_ispec] at h
    split at h
    · exact ⟨_, _, rfl, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [both₂_ispec] at hp
    split at hp
    · obtain ⟨_, _, r, h0, h1, hv, h⟩ := h
      cases h0
      cases h1
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(if ((both true) (has_two (3 :: (4 :: [])))) then (let _ = (length (1 :: (2 :: []))) in ()) else ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [count_pos₂₀_fn, size₁₈_fn, has_two₁₅_fn, length₄_fn, both₂_fn] (.ite (.app (.app (.var ⟨2, "both"⟩) (.bool true)) (.app (.var ⟨15, "has_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.letin ⟨28, "_"⟩ (.app (.var ⟨4, "length"⟩) (.cons (.int 1) (.cons (.int 2) .nil))) .unit) .unit) (fun _ _ => True) [(⟨20, "count_pos"⟩, count_pos₂₀_fn.clos), (⟨18, "size"⟩, size₁₈_fn.clos), (⟨15, "has_two"⟩, has_two₁₅_fn.clos), (⟨4, "length"⟩, length₄_fn.clos), (⟨2, "both"⟩, both₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨20, "count_pos"⟩, none), (⟨18, "size"⟩, none), (⟨15, "has_two"⟩, some 1), (⟨4, "length"⟩, some 1), (⟨2, "both"⟩, some 2)] [none, none, some has_two₁₅_ispec, some length₄_ispec, some both₂_ispec]
    (.and (.app 5 [(.cons (.int (.lit 3)) (.cons (.int (.lit 4)) .nil))]) (.forallInt (.app 6 [(.cons (.int (.lit 3)) (.cons (.int (.lit 4)) .nil)), (.bool (.tmp 0))]) (.and (.app 9 [(.bool (.lit 1)), (.bool (.tmp 0))]) (.forallInt (.app 10 [(.bool (.lit 1)), (.bool (.tmp 0)), (.bool (.tmp 1))]) (.imp (.not (.eq (.tmp 1) (.lit 0))) (.app 7 [(.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))]))))))
    (by decide +kernel) (by exact ⟨rfl, trivial, rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, trivial, has_two₁₅_link, length₄_link, both₂_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((((Value.cons (Value.int (3 : Int)) (Value.cons (Value.int (4 : Int)) Value.nil)).isProperList = true) ∧ True) ∧ (∀ t0 : Int, ((((decide (t0 ≠ 0)) = true) ↔ ((Diva.Value.length (Value.cons (Value.int (3 : Int)) (Value.cons (Value.int (4 : Int)) Value.nil))) ≥ 2))) → ((True) ∧ (∀ t1 : Int, ((((decide (t1 ≠ 0)) = true) ↔ (((decide ((1 : Int) ≠ 0)) = true) ∧ ((decide (t0 ≠ 0)) = true)))) → ((¬ (t1 = (0 : Int))) → (((Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil)).isProperList = true) ∧ ((Diva.Value.length (Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil))) ≤ 100)))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, decide_eq_true_eq, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(if ((both true) (has_two (3 :: (4 :: [])))) then (let _ = (length (1 :: (2 :: []))) in ()) else ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.ite (.app (.app (.var ⟨2, "both"⟩) (.bool true)) (.app (.var ⟨15, "has_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.letin ⟨28, "_"⟩ (.app (.var ⟨4, "length"⟩) (.cons (.int 1) (.cons (.int 2) .nil))) .unit) .unit) (fun _ _ => True) [(⟨20, "count_pos"⟩, count_pos₂₀_fn.clos), (⟨18, "size"⟩, size₁₈_fn.clos), (⟨15, "has_two"⟩, has_two₁₅_fn.clos), (⟨4, "length"⟩, length₄_fn.clos), (⟨2, "both"⟩, both₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [count_pos₂₀_fn, size₁₈_fn, has_two₁₅_fn, length₄_fn, both₂_fn]) (.cons (.cons (.cons (.cons (.cons .nil both₂_body) length₄_body) has_two₁₅_body) size₁₈_body) count_pos₂₀_body) (top1_wp μ)
