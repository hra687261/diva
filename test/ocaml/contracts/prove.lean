import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `both`. -/
def both₂_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₀ : Bool) (b₁ : Bool), arg0 = .bool a₀ ∧ arg1 = .bool b₁ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₀ : Bool) (b₁ : Bool) (r₃ : Bool), arg0 = .bool a₀ ∧ arg1 = .bool b₁ ∧ res = .bool r₃ ∧ ((r₃ = true) ↔ ((a₀ = true) ∧ (b₁ = true)))
      | _, _, _, _ => False }

/-- `let both a b = ...`, with its contract. -/
def both₂_fn : RecFun where
  name := ⟨2, "both"⟩
  recursive := false
  x := ⟨0, "a"⟩
  rest := [⟨1, "b"⟩]
  body := (.ite (.var ⟨0, "a"⟩) (.var ⟨1, "b"⟩) (.bool false))
  ρ := []
  spec := both₂_spec

/-- The result of `both` is a boolean. -/
theorem both₂_gives : both₂_spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [both₂_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `both`. If the proof fails, write one by hand. -/
theorem both₂_body : both₂_fn.BodyOk .none [both₂_fn] := by
  intro va0 va1 μ ⟨a₀_b, b₁_b, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [] [] [⟨0, "a"⟩, ⟨1, "b"⟩] []
    (fun (r₃_v : Value) (μ' : Store) => ∃ (r₃ : Bool), r₃_v = .bool r₃ ∧ ((r₃ = true) ↔ ((a₀_b = true) ∧ (b₁_b = true))))
    [(⟨2, "both"⟩, none)] [.value] [] [] false
    (.and (.imp (.and (.not (.eq (.var ⟨0, "a"⟩) (.lit 0))) (.not (.eq (.var ⟨1, "b"⟩) (.lit 0)))) (.post .init [(.bool (.lit 1))])) (.imp (.not (.and (.not (.eq (.var ⟨0, "a"⟩) (.lit 0))) (.not (.eq (.var ⟨1, "b"⟩) (.lit 0))))) (.post .init [(.bool (.lit 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₃, hres, h⟩ => .intro a₀_b (.intro b₁_b (.intro r₃ (⟨rfl, rfl, hres, h⟩))))
  kernel_show (let a₀ : Int := (if a₀_b then 1 else 0); let b₁ : Int := (if b₁_b then 1 else 0); ((((¬ (a₀ = (0 : Int))) ∧ (¬ (b₁ = (0 : Int)))) → (∃ (r₃ : Bool), (Value.bool (decide ((1 : Int) ≠ 0))) = .bool r₃ ∧ ((r₃ = true) ↔ ((a₀_b = true) ∧ (b₁_b = true))))) ∧ ((¬ ((¬ (a₀ = (0 : Int))) ∧ (¬ (b₁ = (0 : Int))))) → (∃ (r₃ : Bool), (Value.bool (decide ((0 : Int) ≠ 0))) = .bool r₃ ∧ ((r₃ = true) ↔ ((a₀_b = true) ∧ (b₁_b = true)))))))
  all_goals cases a₀_b
  all_goals cases b₁_b
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hpre ⊢
  all_goals split_omega

/-- `both` meets its contract: every call of `both` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem both₂_correct : both₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [both₂_fn]) (.cons .nil both₂_body) (by simp)

/-- The contract of `length`. -/
def length₄_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (l₅ : Diva.Value), arg0 = l₅ ∧ l₅.isProperList = true ∧ ((Diva.Value.length l₅) ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₅ : Diva.Value) (r₉ : Int), arg0 = l₅ ∧ l₅.isProperList = true ∧ res = .int r₉ ∧ ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ = (Diva.Value.length l₅))
      | _, _, _, _ => False }

/-- `let rec length l = ...`, with its contract. -/
def length₄_fn : RecFun where
  name := ⟨4, "length"⟩
  recursive := true
  x := ⟨5, "l"⟩
  body := (.matchList (.var ⟨5, "l"⟩) (.int 0) ⟨6, "_"⟩ ⟨7, "t"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨4, "length"⟩) (.var ⟨7, "t"⟩))) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨2, "both"⟩, both₂_fn.clos)]
  spec := length₄_spec

/-- The result of `length` is an integer. -/
theorem length₄_gives : length₄_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [length₄_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `length`. If the proof fails, write one by hand. -/
theorem length₄_body : length₄_fn.BodyOk .none [length₄_fn, both₂_fn] := by
  intro va μ ⟨l₅, hva, hl, hpre⟩
  subst va
  apply Vc.vc_body [] [⟨5, "l"⟩] [] []
    (fun (r₉_v : Value) (μ' : Store) => ∃ (r₉ : Int), r₉_v = .int r₉ ∧ ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ = (Diva.Value.length l₅)))
    [(⟨4, "length"⟩, some 1), (⟨2, "both"⟩, none)] [.int, .value] [] [] true
    (.and (.isList (.var ⟨5, "l"⟩)) (.forall_ .val .tt (.forall_ .val (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.veq (.var ⟨5, "l"⟩) (.cons (.tmp 0) (.tmp 1)))) (.and (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.pre 0 [(.tmp 1)] .init)) (.forall_ .int .tt (.forall_ .store (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.postOf 0 [(.tmp 1)] .init (.int (.tmp 2)) (.tmp 3))) (.forall_ .int (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.eq (.tmp 4) (.add (.lit 1) (.tmp 2)))) (.and (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.and (.le (.lit (-4611686018427387904)) (.tmp 4)) (.le (.tmp 4) (.lit 4611686018427387903)))) (.forall_ .int (.and (.imp (.veq (.var ⟨5, "l"⟩) .nil) (.eq (.tmp 5) (.lit 0))) (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.eq (.tmp 5) (.tmp 4)))) (.forall_ .store (.and (.imp (.veq (.var ⟨5, "l"⟩) .nil) (.seq (.tmp 6) .init)) (.imp (.not (.veq (.var ⟨5, "l"⟩) .nil)) (.seq (.tmp 6) (.tmp 3)))) (.post (.tmp 6) [(.int (.tmp 5))])))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨length₄_gives, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₉, hres, h⟩ => .intro l₅ (.intro r₉ (⟨rfl, hl, hres, h⟩)))
  kernel_show (((Value.isProperList l₅ = true) ∧ (∀ t0 : Value, True → (∀ t1 : Value, ((¬ (l₅ = Value.nil)) → (l₅ = (Value.cons t0 t1))) → (((¬ (l₅ = Value.nil)) → (length₄_spec.pre [t1] (μ))) ∧ (∀ t2 : Int, True → (∀ t3 : Store, ((¬ (l₅ = Value.nil)) → (length₄_spec.post [t1] (μ) (Value.int t2) (t3))) → (∀ t4 : Int, ((¬ (l₅ = Value.nil)) → (t4 = ((1 : Int) + t2))) → (((¬ (l₅ = Value.nil)) → (((-4611686018427387904 : Int) ≤ t4) ∧ (t4 ≤ (4611686018427387903 : Int)))) ∧ (∀ t5 : Int, (((l₅ = Value.nil) → (t5 = (0 : Int))) ∧ ((¬ (l₅ = Value.nil)) → (t5 = t4))) → (∀ t6 : Store, (((l₅ = Value.nil) → (t6 = μ)) ∧ ((¬ (l₅ = Value.nil)) → (t6 = t3))) → (∃ (r₉ : Int), (Value.int t5) = .int r₉ ∧ ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ = (Diva.Value.length l₅))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, length₄_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `length` meets its contract: every call of `length` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem length₄_correct : length₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [length₄_fn, both₂_fn]) (.cons (.cons .nil both₂_body) length₄_body) (by simp)

/-- The contract of `has_two`. -/
def has_two₁₅_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₀ : Diva.Value), arg0 = l₁₀ ∧ l₁₀.isProperList = true ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₀ : Diva.Value) (r₁₆ : Bool), arg0 = l₁₀ ∧ l₁₀.isProperList = true ∧ res = .bool r₁₆ ∧ ((r₁₆ = true) ↔ ((Diva.Value.length l₁₀) ≥ 2))
      | _, _, _, _ => False }

/-- `let has_two l = ...`, with its contract. -/
def has_two₁₅_fn : RecFun where
  name := ⟨15, "has_two"⟩
  recursive := false
  x := ⟨10, "l"⟩
  body := (.matchList (.var ⟨10, "l"⟩) (.bool false) ⟨11, "_"⟩ ⟨12, "%t1"⟩ (.matchList (.var ⟨12, "%t1"⟩) (.bool false) ⟨13, "_"⟩ ⟨14, "_"⟩ (.bool true)))
  ρ := [(⟨4, "length"⟩, length₄_fn.clos), (⟨2, "both"⟩, both₂_fn.clos)]
  spec := has_two₁₅_spec

/-- The result of `has_two` is a boolean. -/
theorem has_two₁₅_gives : has_two₁₅_spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [has_two₁₅_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `has_two`. If the proof fails, write one by hand. -/
theorem has_two₁₅_body : has_two₁₅_fn.BodyOk .none [has_two₁₅_fn, length₄_fn, both₂_fn] := by
  intro va μ ⟨l₁₀, hva, hl, hpre⟩
  subst va
  apply Vc.vc_body [] [⟨10, "l"⟩] [] []
    (fun (r₁₆_v : Value) (μ' : Store) => ∃ (r₁₆ : Bool), r₁₆_v = .bool r₁₆ ∧ ((r₁₆ = true) ↔ ((Diva.Value.length l₁₀) ≥ 2)))
    [(⟨15, "has_two"⟩, none), (⟨4, "length"⟩, none), (⟨2, "both"⟩, none)] [.value, .value, .value] [] [] false
    (.and (.isList (.var ⟨10, "l"⟩)) (.forall_ .val .tt (.forall_ .val (.imp (.not (.veq (.var ⟨10, "l"⟩) .nil)) (.veq (.var ⟨10, "l"⟩) (.cons (.tmp 0) (.tmp 1)))) (.and (.imp (.not (.veq (.var ⟨10, "l"⟩) .nil)) (.isList (.tmp 1))) (.forall_ .val .tt (.forall_ .val (.imp (.not (.veq (.var ⟨10, "l"⟩) .nil)) (.imp (.not (.veq (.tmp 1) .nil)) (.veq (.tmp 1) (.cons (.tmp 2) (.tmp 3))))) (.and (.imp (.and (.not (.veq (.var ⟨10, "l"⟩) .nil)) (.not (.veq (.tmp 1) .nil))) (.post .init [(.bool (.lit 1))])) (.imp (.not (.and (.not (.veq (.var ⟨10, "l"⟩) .nil)) (.not (.veq (.tmp 1) .nil)))) (.post .init [(.bool (.lit 0))])))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₁₆, hres, h⟩ => .intro l₁₀ (.intro r₁₆ (⟨rfl, hl, hres, h⟩)))
  kernel_show (((Value.isProperList l₁₀ = true) ∧ (∀ t0 : Value, True → (∀ t1 : Value, ((¬ (l₁₀ = Value.nil)) → (l₁₀ = (Value.cons t0 t1))) → (((¬ (l₁₀ = Value.nil)) → (Value.isProperList t1 = true)) ∧ (∀ t2 : Value, True → (∀ t3 : Value, ((¬ (l₁₀ = Value.nil)) → ((¬ (t1 = Value.nil)) → (t1 = (Value.cons t2 t3)))) → ((((¬ (l₁₀ = Value.nil)) ∧ (¬ (t1 = Value.nil))) → (∃ (r₁₆ : Bool), (Value.bool (decide ((1 : Int) ≠ 0))) = .bool r₁₆ ∧ ((r₁₆ = true) ↔ ((Diva.Value.length l₁₀) ≥ 2)))) ∧ ((¬ ((¬ (l₁₀ = Value.nil)) ∧ (¬ (t1 = Value.nil)))) → (∃ (r₁₆ : Bool), (Value.bool (decide ((0 : Int) ≠ 0))) = .bool r₁₆ ∧ ((r₁₆ = true) ↔ ((Diva.Value.length l₁₀) ≥ 2))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hpre ⊢
  all_goals split_omega

/-- `has_two` meets its contract: every call of `has_two` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem has_two₁₅_correct : has_two₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [has_two₁₅_fn, length₄_fn, both₂_fn]) (.cons (.cons (.cons .nil both₂_body) length₄_body) has_two₁₅_body) (by simp)

/-- The contract of `size`. -/
def size₁₈_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₇ : Diva.Value), arg0 = l₁₇ ∧ (l₁₇.isProperList = true ∧ l₁₇.allInts = true) ∧ ((Diva.Value.length l₁₇) ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₇ : Diva.Value) (r₁₉ : Int), arg0 = l₁₇ ∧ (l₁₇.isProperList = true ∧ l₁₇.allInts = true) ∧ res = .int r₁₉ ∧ ((-4611686018427387904) ≤ r₁₉) ∧ (r₁₉ ≤ 4611686018427387903) ∧ (r₁₉ = (Diva.Value.length l₁₇))
      | _, _, _, _ => False }

/-- `let size l = ...`, with its contract. -/
def size₁₈_fn : RecFun where
  name := ⟨18, "size"⟩
  recursive := false
  x := ⟨17, "l"⟩
  body := (.app (.var ⟨4, "length"⟩) (.var ⟨17, "l"⟩))
  ρ := [(⟨15, "has_two"⟩, has_two₁₅_fn.clos), (⟨4, "length"⟩, length₄_fn.clos), (⟨2, "both"⟩, both₂_fn.clos)]
  spec := size₁₈_spec

/-- The result of `size` is an integer. -/
theorem size₁₈_gives : size₁₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [size₁₈_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `size`. If the proof fails, write one by hand. -/
theorem size₁₈_body : size₁₈_fn.BodyOk .none [size₁₈_fn, has_two₁₅_fn, length₄_fn, both₂_fn] := by
  intro va μ ⟨l₁₇, hva, hl, hpre⟩
  subst va
  apply Vc.vc_body [] [⟨17, "l"⟩] [] []
    (fun (r₁₉_v : Value) (μ' : Store) => ∃ (r₁₉ : Int), r₁₉_v = .int r₁₉ ∧ ((-4611686018427387904) ≤ r₁₉) ∧ (r₁₉ ≤ 4611686018427387903) ∧ (r₁₉ = (Diva.Value.length l₁₇)))
    [(⟨18, "size"⟩, none), (⟨15, "has_two"⟩, none), (⟨4, "length"⟩, some 1), (⟨2, "both"⟩, none)] [.value, .value, .int, .value] [] [] true
    (.and (.pre 2 [(.var ⟨17, "l"⟩)] .init) (.forall_ .int .tt (.forall_ .store (.postOf 2 [(.var ⟨17, "l"⟩)] .init (.int (.tmp 0)) (.tmp 1)) (.post (.tmp 1) [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, length₄_gives, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₁₉, hres, h⟩ => .intro l₁₇ (.intro r₁₉ (⟨rfl, hl, hres, h⟩)))
  kernel_show (((length₄_spec.pre [l₁₇] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (length₄_spec.post [l₁₇] (μ) (Value.int t0) (t1)) → (∃ (r₁₉ : Int), (Value.int t0) = .int r₁₉ ∧ ((-4611686018427387904) ≤ r₁₉) ∧ (r₁₉ ≤ 4611686018427387903) ∧ (r₁₉ = (Diva.Value.length l₁₇)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, length₄_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `size` meets its contract: every call of `size` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem size₁₈_correct : size₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [size₁₈_fn, has_two₁₅_fn, length₄_fn, both₂_fn]) (.cons (.cons (.cons (.cons .nil both₂_body) length₄_body) has_two₁₅_body) size₁₈_body) (by simp)

/-- The contract of `count_pos`. -/
def count_pos₂₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (l₂₁ : Diva.Value), arg0 = l₂₁ ∧ (l₂₁.isProperList = true ∧ l₂₁.allInts = true) ∧ ((Diva.Value.length l₂₁) ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₂₁ : Diva.Value) (r₂₇ : Int), arg0 = l₂₁ ∧ (l₂₁.isProperList = true ∧ l₂₁.allInts = true) ∧ res = .int r₂₇ ∧ ((-4611686018427387904) ≤ r₂₇) ∧ (r₂₇ ≤ 4611686018427387903) ∧ ((0 ≤ r₂₇) ∧ (r₂₇ ≤ (Diva.Value.length l₂₁)))
      | _, _, _, _ => False }

/-- `let rec count_pos l = ...`, with its contract. -/
def count_pos₂₀_fn : RecFun where
  name := ⟨20, "count_pos"⟩
  recursive := true
  x := ⟨21, "l"⟩
  body := (.matchList (.var ⟨21, "l"⟩) (.int 0) ⟨22, "x"⟩ ⟨23, "t"⟩ (.letin ⟨24, "%t3"⟩ (.app (.var ⟨20, "count_pos"⟩) (.var ⟨23, "t"⟩)) (.letin ⟨25, "%t2"⟩ (.ite (.binop .gt (.var ⟨22, "x"⟩) (.int 0)) (.int 1) (.int 0)) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨25, "%t2"⟩) (.var ⟨24, "%t3"⟩)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))))
  ρ := [(⟨18, "size"⟩, size₁₈_fn.clos), (⟨15, "has_two"⟩, has_two₁₅_fn.clos), (⟨4, "length"⟩, length₄_fn.clos), (⟨2, "both"⟩, both₂_fn.clos)]
  spec := count_pos₂₀_spec

/-- The result of `count_pos` is an integer. -/
theorem count_pos₂₀_gives : count_pos₂₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [count_pos₂₀_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `count_pos`. If the proof fails, write one by hand. -/
theorem count_pos₂₀_body : count_pos₂₀_fn.BodyOk .none [count_pos₂₀_fn, size₁₈_fn, has_two₁₅_fn, length₄_fn, both₂_fn] := by
  intro va μ ⟨l₂₁, hva, hl, hpre⟩
  subst va
  apply Vc.vc_body [] [⟨21, "l"⟩] [] []
    (fun (r₂₇_v : Value) (μ' : Store) => ∃ (r₂₇ : Int), r₂₇_v = .int r₂₇ ∧ ((-4611686018427387904) ≤ r₂₇) ∧ (r₂₇ ≤ 4611686018427387903) ∧ ((0 ≤ r₂₇) ∧ (r₂₇ ≤ (Diva.Value.length l₂₁))))
    [(⟨20, "count_pos"⟩, some 1), (⟨18, "size"⟩, none), (⟨15, "has_two"⟩, none), (⟨4, "length"⟩, none), (⟨2, "both"⟩, none)] [.int, .value, .value, .value, .value] [] [] true
    (.and (.isList (.var ⟨21, "l"⟩)) (.forall_ .val .tt (.forall_ .val (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.veq (.var ⟨21, "l"⟩) (.cons (.tmp 0) (.tmp 1)))) (.and (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.pre 0 [(.tmp 1)] .init)) (.forall_ .int .tt (.forall_ .store (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.postOf 0 [(.tmp 1)] .init (.int (.tmp 2)) (.tmp 3))) (.forall_ .int (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.eq (.tmp 4) (.tmp 2))) (.and (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.isInt (.tmp 0))) (.forall_ .int (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.veq (.tmp 0) (.int (.tmp 5)))) (.forall_ .int (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.and (.imp (.lt (.lit 0) (.tmp 5)) (.eq (.tmp 6) (.lit 1))) (.imp (.not (.lt (.lit 0) (.tmp 5))) (.eq (.tmp 6) (.lit 0))))) (.forall_ .int (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.eq (.tmp 7) (.tmp 6))) (.forall_ .int (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.eq (.tmp 8) (.add (.tmp 7) (.tmp 4)))) (.and (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.and (.le (.lit (-4611686018427387904)) (.tmp 8)) (.le (.tmp 8) (.lit 4611686018427387903)))) (.forall_ .int (.and (.imp (.veq (.var ⟨21, "l"⟩) .nil) (.eq (.tmp 9) (.lit 0))) (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.eq (.tmp 9) (.tmp 8)))) (.forall_ .store (.and (.imp (.veq (.var ⟨21, "l"⟩) .nil) (.seq (.tmp 10) .init)) (.imp (.not (.veq (.var ⟨21, "l"⟩) .nil)) (.seq (.tmp 10) (.tmp 3)))) (.post (.tmp 10) [(.int (.tmp 9))]))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨count_pos₂₀_gives, trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₂₇, hres, h⟩ => .intro l₂₁ (.intro r₂₇ (⟨rfl, hl, hres, h⟩)))
  kernel_show (((Value.isProperList l₂₁ = true) ∧ (∀ t0 : Value, True → (∀ t1 : Value, ((¬ (l₂₁ = Value.nil)) → (l₂₁ = (Value.cons t0 t1))) → (((¬ (l₂₁ = Value.nil)) → (count_pos₂₀_spec.pre [t1] (μ))) ∧ (∀ t2 : Int, True → (∀ t3 : Store, ((¬ (l₂₁ = Value.nil)) → (count_pos₂₀_spec.post [t1] (μ) (Value.int t2) (t3))) → (∀ t4 : Int, ((¬ (l₂₁ = Value.nil)) → (t4 = t2)) → (((¬ (l₂₁ = Value.nil)) → (Value.isInt t0 = true)) ∧ (∀ t5 : Int, ((¬ (l₂₁ = Value.nil)) → (t0 = (Value.int t5))) → (∀ t6 : Int, ((¬ (l₂₁ = Value.nil)) → ((((0 : Int) < t5) → (t6 = (1 : Int))) ∧ ((¬ ((0 : Int) < t5)) → (t6 = (0 : Int))))) → (∀ t7 : Int, ((¬ (l₂₁ = Value.nil)) → (t7 = t6)) → (∀ t8 : Int, ((¬ (l₂₁ = Value.nil)) → (t8 = (t7 + t4))) → (((¬ (l₂₁ = Value.nil)) → (((-4611686018427387904 : Int) ≤ t8) ∧ (t8 ≤ (4611686018427387903 : Int)))) ∧ (∀ t9 : Int, (((l₂₁ = Value.nil) → (t9 = (0 : Int))) ∧ ((¬ (l₂₁ = Value.nil)) → (t9 = t8))) → (∀ t10 : Store, (((l₂₁ = Value.nil) → (t10 = μ)) ∧ ((¬ (l₂₁ = Value.nil)) → (t10 = t3))) → (∃ (r₂₇ : Int), (Value.int t9) = .int r₂₇ ∧ ((-4611686018427387904) ≤ r₂₇) ∧ (r₂₇ ≤ 4611686018427387903) ∧ ((0 ≤ r₂₇) ∧ (r₂₇ ≤ (Diva.Value.length l₂₁))))))))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, count_pos₂₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `count_pos` meets its contract: every call of `count_pos` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count_pos₂₀_correct : count_pos₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [count_pos₂₀_fn, size₁₈_fn, has_two₁₅_fn, length₄_fn, both₂_fn]) (.cons (.cons (.cons (.cons (.cons .nil both₂_body) length₄_body) has_two₁₅_body) size₁₈_body) count_pos₂₀_body) (by simp)

/-- The proof obligation of the top-level expression `(if ((both true) (has_two (3 :: (4 :: [])))) then (let _ = (length (1 :: (2 :: []))) in ()) else ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [count_pos₂₀_fn, size₁₈_fn, has_two₁₅_fn, length₄_fn, both₂_fn] (.ite (.app (.app (.var ⟨2, "both"⟩) (.bool true)) (.app (.var ⟨15, "has_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.letin ⟨28, "_"⟩ (.app (.var ⟨4, "length"⟩) (.cons (.int 1) (.cons (.int 2) .nil))) .unit) .unit) (fun _ _ => True) [(⟨20, "count_pos"⟩, count_pos₂₀_fn.clos), (⟨18, "size"⟩, size₁₈_fn.clos), (⟨15, "has_two"⟩, has_two₁₅_fn.clos), (⟨4, "length"⟩, length₄_fn.clos), (⟨2, "both"⟩, both₂_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨20, "count_pos"⟩, none), (⟨18, "size"⟩, none), (⟨15, "has_two"⟩, some 1), (⟨4, "length"⟩, some 1), (⟨2, "both"⟩, some 2)] [.value, .value, .bool, .int, .bool] [] []
    (.and (.pre 2 [(.cons (.int (.lit 3)) (.cons (.int (.lit 4)) .nil))] .init) (.forall_ .int .tt (.forall_ .store (.postOf 2 [(.cons (.int (.lit 3)) (.cons (.int (.lit 4)) .nil))] .init (.bool (.tmp 0)) (.tmp 1)) (.and (.pre 4 [(.bool (.lit 1)), (.bool (.tmp 0))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf 4 [(.bool (.lit 1)), (.bool (.tmp 0))] (.tmp 1) (.bool (.tmp 2)) (.tmp 3)) (.and (.imp (.not (.eq (.tmp 2) (.lit 0))) (.pre 3 [(.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))] (.tmp 3))) (.forall_ .int .tt (.forall_ .store (.imp (.not (.eq (.tmp 2) (.lit 0))) (.postOf 3 [(.cons (.int (.lit 1)) (.cons (.int (.lit 2)) .nil))] (.tmp 3) (.int (.tmp 4)) (.tmp 5))) (.forall_ .int (.imp (.not (.eq (.tmp 2) (.lit 0))) (.eq (.tmp 6) (.tmp 4))) (.forall_ .store (.and (.imp (.not (.eq (.tmp 2) (.lit 0))) (.seq (.tmp 7) (.tmp 5))) (.imp (.not (.not (.eq (.tmp 2) (.lit 0)))) (.seq (.tmp 7) (.tmp 3)))) (.post (.tmp 7) []))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, trivial, has_two₁₅_gives, length₄_gives, both₂_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((has_two₁₅_spec.pre [(Value.cons (Value.int (3 : Int)) (Value.cons (Value.int (4 : Int)) Value.nil))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (has_two₁₅_spec.post [(Value.cons (Value.int (3 : Int)) (Value.cons (Value.int (4 : Int)) Value.nil))] (μ) (Value.bool (decide (t0 ≠ 0))) (t1)) → ((both₂_spec.pre [(Value.bool (decide ((1 : Int) ≠ 0))), (Value.bool (decide (t0 ≠ 0)))] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (both₂_spec.post [(Value.bool (decide ((1 : Int) ≠ 0))), (Value.bool (decide (t0 ≠ 0)))] (t1) (Value.bool (decide (t2 ≠ 0))) (t3)) → (((¬ (t2 = (0 : Int))) → (length₄_spec.pre [(Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil))] (t3))) ∧ (∀ t4 : Int, True → (∀ t5 : Store, ((¬ (t2 = (0 : Int))) → (length₄_spec.post [(Value.cons (Value.int (1 : Int)) (Value.cons (Value.int (2 : Int)) Value.nil))] (t3) (Value.int t4) (t5))) → (∀ t6 : Int, ((¬ (t2 = (0 : Int))) → (t6 = t4)) → (∀ t7 : Store, (((¬ (t2 = (0 : Int))) → (t7 = t5)) ∧ ((¬ (¬ (t2 = (0 : Int)))) → (t7 = t3))) → True)))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, has_two₁₅_spec, length₄_spec, both₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(if ((both true) (has_two (3 :: (4 :: [])))) then (let _ = (length (1 :: (2 :: []))) in ()) else ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.ite (.app (.app (.var ⟨2, "both"⟩) (.bool true)) (.app (.var ⟨15, "has_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.letin ⟨28, "_"⟩ (.app (.var ⟨4, "length"⟩) (.cons (.int 1) (.cons (.int 2) .nil))) .unit) .unit) (fun _ _ => True) [(⟨20, "count_pos"⟩, count_pos₂₀_fn.clos), (⟨18, "size"⟩, size₁₈_fn.clos), (⟨15, "has_two"⟩, has_two₁₅_fn.clos), (⟨4, "length"⟩, length₄_fn.clos), (⟨2, "both"⟩, both₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [count_pos₂₀_fn, size₁₈_fn, has_two₁₅_fn, length₄_fn, both₂_fn]) (.cons (.cons (.cons (.cons (.cons .nil both₂_body) length₄_body) has_two₁₅_body) size₁₈_body) count_pos₂₀_body) (top1_wp μ)
