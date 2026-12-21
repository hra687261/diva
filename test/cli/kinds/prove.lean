import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `pick`. -/
def pick₃_spec : FunSpec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (b₀ : Bool) (x₁ : Int) (y₂ : Int), arg0 = .bool b₀ ∧ arg1 = .int x₁ ∧ arg2 = .int y₂ ∧ ((b₀ = true) ∨ (x₁ = y₂))
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (b₀ : Bool) (x₁ : Int) (y₂ : Int) (r₄ : Int), arg0 = .bool b₀ ∧ arg1 = .int x₁ ∧ arg2 = .int y₂ ∧ res = .int r₄ ∧ (r₄ = x₁)
      | _, _, _, _ => False }

/-- `let pick b x y = ...`, with its contract. -/
def pick₃_fn : RecFun where
  name := ⟨3, "pick"⟩
  recursive := false
  x := ⟨0, "b"⟩
  rest := [⟨1, "x"⟩, ⟨2, "y"⟩]
  body := (.ite (.var ⟨0, "b"⟩) (.var ⟨1, "x"⟩) (.var ⟨2, "y"⟩))
  ρ := []
  spec := pick₃_spec

/-- The result of `pick` is an integer. -/
theorem pick₃_gives : pick₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [pick₃_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `pick`. If the proof fails, write one by hand. -/
theorem pick₃_body : pick₃_fn.BodyOk .none [pick₃_fn] := by
  intro va0 va1 va2 μ ⟨b₀_b, x₁, y₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body_st [⟨1, "x"⟩, ⟨2, "y"⟩] [] [⟨0, "b"⟩] []
    (fun (r₄_v : Value) (μ' : Store) => ∃ (r₄ : Int), r₄_v = .int r₄ ∧ (r₄ = x₁))
    [(⟨3, "pick"⟩, none)] [.value] [] [] true
    (.forallInt (.and (.imp (.not (.eq (.var ⟨0, "b"⟩) (.lit 0))) (.eq (.tmp 0) (.var ⟨1, "x"⟩))) (.imp (.not (.not (.eq (.var ⟨0, "b"⟩) (.lit 0)))) (.eq (.tmp 0) (.var ⟨2, "y"⟩)))) (.appS 0 [.init] [(.int (.tmp 0))]))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₄, hres, h⟩ => .intro b₀_b (.intro x₁ (.intro y₂ (.intro r₄ (⟨rfl, rfl, rfl, hres, h⟩)))))
  kernel_show (let b₀ : Int := (if b₀_b then 1 else 0); (∀ t0 : Int, (((¬ (b₀ = (0 : Int))) → (t0 = x₁)) ∧ ((¬ (¬ (b₀ = (0 : Int)))) → (t0 = y₂))) → (∃ (r₄ : Int), (Value.int t0) = .int r₄ ∧ (r₄ = x₁))))
  all_goals cases b₀_b
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `pick` meets its contract: every call of `pick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pick₃_correct : pick₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [pick₃_fn]) (.cons .nil pick₃_body) (by simp)

/-- The contract of `negate`. -/
def negate₆_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (b₅ : Bool), arg0 = .bool b₅ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (b₅ : Bool) (r₇ : Bool), arg0 = .bool b₅ ∧ res = .bool r₇ ∧ ((r₇ = true) ↔ (¬ (b₅ = true)))
      | _, _, _, _ => False }

/-- `let negate b = ...`, with its contract. -/
def negate₆_fn : RecFun where
  name := ⟨6, "negate"⟩
  recursive := false
  x := ⟨5, "b"⟩
  body := (.ite (.var ⟨5, "b"⟩) (.bool false) (.bool true))
  ρ := [(⟨3, "pick"⟩, pick₃_fn.clos)]
  spec := negate₆_spec

/-- The result of `negate` is a boolean. -/
theorem negate₆_gives : negate₆_spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [negate₆_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `negate`. If the proof fails, write one by hand. -/
theorem negate₆_body : negate₆_fn.BodyOk .none [negate₆_fn, pick₃_fn] := by
  intro va μ ⟨b₅_b, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [] [] [⟨5, "b"⟩] []
    (fun (r₇_v : Value) (μ' : Store) => ∃ (r₇ : Bool), r₇_v = .bool r₇ ∧ ((r₇ = true) ↔ (¬ (b₅_b = true))))
    [(⟨6, "negate"⟩, none), (⟨3, "pick"⟩, none)] [.value, .value] [] [] false
    (.and (.imp (.not (.not (.eq (.var ⟨5, "b"⟩) (.lit 0)))) (.appS 0 [.init] [(.bool (.lit 1))])) (.imp (.not (.not (.not (.eq (.var ⟨5, "b"⟩) (.lit 0))))) (.appS 0 [.init] [(.bool (.lit 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₇, hres, h⟩ => .intro b₅_b (.intro r₇ (⟨rfl, hres, h⟩)))
  kernel_show (let b₅ : Int := (if b₅_b then 1 else 0); (((¬ (¬ (b₅ = (0 : Int)))) → (∃ (r₇ : Bool), (Value.bool (decide ((1 : Int) ≠ 0))) = .bool r₇ ∧ ((r₇ = true) ↔ (¬ (b₅_b = true))))) ∧ ((¬ (¬ (¬ (b₅ = (0 : Int))))) → (∃ (r₇ : Bool), (Value.bool (decide ((0 : Int) ≠ 0))) = .bool r₇ ∧ ((r₇ = true) ↔ (¬ (b₅_b = true)))))))
  all_goals cases b₅_b
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `negate` meets its contract: every call of `negate` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem negate₆_correct : negate₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [negate₆_fn, pick₃_fn]) (.cons (.cons .nil pick₃_body) negate₆_body) (by simp)

/-- The contract of `is_empty`. -/
def is_empty₁₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (l₈ : Diva.Value), arg0 = l₈ ∧ l₈.isProperList = true ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₈ : Diva.Value) (r₁₂ : Bool), arg0 = l₈ ∧ l₈.isProperList = true ∧ res = .bool r₁₂ ∧ ((r₁₂ = true) ↔ ((Diva.Value.length l₈) = 0))
      | _, _, _, _ => False }

/-- `let is_empty l = ...`, with its contract. -/
def is_empty₁₁_fn : RecFun where
  name := ⟨11, "is_empty"⟩
  recursive := false
  x := ⟨8, "l"⟩
  body := (.matchList (.var ⟨8, "l"⟩) (.bool true) ⟨9, "_"⟩ ⟨10, "_"⟩ (.bool false))
  ρ := [(⟨6, "negate"⟩, negate₆_fn.clos), (⟨3, "pick"⟩, pick₃_fn.clos)]
  spec := is_empty₁₁_spec

/-- The result of `is_empty` is a boolean. -/
theorem is_empty₁₁_gives : is_empty₁₁_spec.Gives .bool := by
  intro vs μ v μ' h
  simp only [is_empty₁₁_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `is_empty`. If the proof fails, write one by hand. -/
theorem is_empty₁₁_body : is_empty₁₁_fn.BodyOk .none [is_empty₁₁_fn, negate₆_fn, pick₃_fn] := by
  intro va μ ⟨l₈, hva, hl, hpre⟩
  subst va
  apply Vc.vc_body_st [] [⟨8, "l"⟩] [] []
    (fun (r₁₂_v : Value) (μ' : Store) => ∃ (r₁₂ : Bool), r₁₂_v = .bool r₁₂ ∧ ((r₁₂ = true) ↔ ((Diva.Value.length l₈) = 0)))
    [(⟨11, "is_empty"⟩, none), (⟨6, "negate"⟩, none), (⟨3, "pick"⟩, none)] [.value, .value, .value] [] [] false
    (.and (.isList (.var ⟨8, "l"⟩)) (.forallVal .tt (.forallVal (.imp (.not (.veq (.var ⟨8, "l"⟩) .nil)) (.veq (.var ⟨8, "l"⟩) (.cons (.tmp 0) (.tmp 1)))) (.and (.imp (.veq (.var ⟨8, "l"⟩) .nil) (.appS 0 [.init] [(.bool (.lit 1))])) (.imp (.not (.veq (.var ⟨8, "l"⟩) .nil)) (.appS 0 [.init] [(.bool (.lit 0))]))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₁₂, hres, h⟩ => .intro l₈ (.intro r₁₂ (⟨rfl, hl, hres, h⟩)))
  kernel_show (((Value.isProperList l₈ = true) ∧ (∀ t0 : Value, True → (∀ t1 : Value, ((¬ (l₈ = Value.nil)) → (l₈ = (Value.cons t0 t1))) → (((l₈ = Value.nil) → (∃ (r₁₂ : Bool), (Value.bool (decide ((1 : Int) ≠ 0))) = .bool r₁₂ ∧ ((r₁₂ = true) ↔ ((Diva.Value.length l₈) = 0)))) ∧ ((¬ (l₈ = Value.nil)) → (∃ (r₁₂ : Bool), (Value.bool (decide ((0 : Int) ≠ 0))) = .bool r₁₂ ∧ ((r₁₂ = true) ↔ ((Diva.Value.length l₈) = 0)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `is_empty` meets its contract: every call of `is_empty` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem is_empty₁₁_correct : is_empty₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [is_empty₁₁_fn, negate₆_fn, pick₃_fn]) (.cons (.cons (.cons .nil pick₃_body) negate₆_body) is_empty₁₁_body) (by simp)

/-- The contract of `at_least_two`. -/
def at_least_two₁₈_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (l₁₃ : Diva.Value), arg0 = l₁₃ ∧ l₁₃.isProperList = true ∧ ((Diva.Value.length l₁₃) ≥ 2)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (l₁₃ : Diva.Value) (r₁₉ : Int), arg0 = l₁₃ ∧ l₁₃.isProperList = true ∧ res = .int r₁₉ ∧ (r₁₉ = 2)
      | _, _, _, _ => False }

/-- `let at_least_two l = ...`, with its contract. -/
def at_least_two₁₈_fn : RecFun where
  name := ⟨18, "at_least_two"⟩
  recursive := false
  x := ⟨13, "l"⟩
  body := (.matchList (.var ⟨13, "l"⟩) (.int 0) ⟨14, "_"⟩ ⟨15, "t"⟩ (.matchList (.var ⟨15, "t"⟩) (.int 1) ⟨16, "_"⟩ ⟨17, "_"⟩ (.int 2)))
  ρ := [(⟨11, "is_empty"⟩, is_empty₁₁_fn.clos), (⟨6, "negate"⟩, negate₆_fn.clos), (⟨3, "pick"⟩, pick₃_fn.clos)]
  spec := at_least_two₁₈_spec

/-- The result of `at_least_two` is an integer. -/
theorem at_least_two₁₈_gives : at_least_two₁₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [at_least_two₁₈_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `at_least_two`. If the proof fails, write one by hand. -/
theorem at_least_two₁₈_body : at_least_two₁₈_fn.BodyOk .none [at_least_two₁₈_fn, is_empty₁₁_fn, negate₆_fn, pick₃_fn] := by
  intro va μ ⟨l₁₃, hva, hl, hpre⟩
  subst va
  apply Vc.vc_body_st [] [⟨13, "l"⟩] [] []
    (fun (r₁₉_v : Value) (μ' : Store) => ∃ (r₁₉ : Int), r₁₉_v = .int r₁₉ ∧ (r₁₉ = 2))
    [(⟨18, "at_least_two"⟩, none), (⟨11, "is_empty"⟩, none), (⟨6, "negate"⟩, none), (⟨3, "pick"⟩, none)] [.value, .value, .value, .value] [] [] true
    (.and (.isList (.var ⟨13, "l"⟩)) (.forallVal .tt (.forallVal (.imp (.not (.veq (.var ⟨13, "l"⟩) .nil)) (.veq (.var ⟨13, "l"⟩) (.cons (.tmp 0) (.tmp 1)))) (.and (.imp (.not (.veq (.var ⟨13, "l"⟩) .nil)) (.isList (.tmp 1))) (.forallVal .tt (.forallVal (.imp (.not (.veq (.var ⟨13, "l"⟩) .nil)) (.imp (.not (.veq (.tmp 1) .nil)) (.veq (.tmp 1) (.cons (.tmp 2) (.tmp 3))))) (.forallInt (.imp (.not (.veq (.var ⟨13, "l"⟩) .nil)) (.and (.imp (.veq (.tmp 1) .nil) (.eq (.tmp 4) (.lit 1))) (.imp (.not (.veq (.tmp 1) .nil)) (.eq (.tmp 4) (.lit 2))))) (.forallInt (.and (.imp (.veq (.var ⟨13, "l"⟩) .nil) (.eq (.tmp 5) (.lit 0))) (.imp (.not (.veq (.var ⟨13, "l"⟩) .nil)) (.eq (.tmp 5) (.tmp 4)))) (.appS 0 [.init] [(.int (.tmp 5))])))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₁₉, hres, h⟩ => .intro l₁₃ (.intro r₁₉ (⟨rfl, hl, hres, h⟩)))
  kernel_show (((Value.isProperList l₁₃ = true) ∧ (∀ t0 : Value, True → (∀ t1 : Value, ((¬ (l₁₃ = Value.nil)) → (l₁₃ = (Value.cons t0 t1))) → (((¬ (l₁₃ = Value.nil)) → (Value.isProperList t1 = true)) ∧ (∀ t2 : Value, True → (∀ t3 : Value, ((¬ (l₁₃ = Value.nil)) → ((¬ (t1 = Value.nil)) → (t1 = (Value.cons t2 t3)))) → (∀ t4 : Int, ((¬ (l₁₃ = Value.nil)) → (((t1 = Value.nil) → (t4 = (1 : Int))) ∧ ((¬ (t1 = Value.nil)) → (t4 = (2 : Int))))) → (∀ t5 : Int, (((l₁₃ = Value.nil) → (t5 = (0 : Int))) ∧ ((¬ (l₁₃ = Value.nil)) → (t5 = t4))) → (∃ (r₁₉ : Int), (Value.int t5) = .int r₁₉ ∧ (r₁₉ = 2)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `at_least_two` meets its contract: every call of `at_least_two` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem at_least_two₁₈_correct : at_least_two₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [at_least_two₁₈_fn, is_empty₁₁_fn, negate₆_fn, pick₃_fn]) (.cons (.cons (.cons (.cons .nil pick₃_body) negate₆_body) is_empty₁₁_body) at_least_two₁₈_body) (by simp)

/-- The proof obligation of the top-level expression `(((((pick (negate false)) 1) 2) + (at_least_two (3 :: (4 :: [])))) + (if (is_empty []) then 1 else 0))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [at_least_two₁₈_fn, is_empty₁₁_fn, negate₆_fn, pick₃_fn] (.binop .add (.binop .add (.app (.app (.app (.var ⟨3, "pick"⟩) (.app (.var ⟨6, "negate"⟩) (.bool false))) (.int 1)) (.int 2)) (.app (.var ⟨18, "at_least_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.ite (.app (.var ⟨11, "is_empty"⟩) .nil) (.int 1) (.int 0))) (fun _ _ => True) [(⟨18, "at_least_two"⟩, at_least_two₁₈_fn.clos), (⟨11, "is_empty"⟩, is_empty₁₁_fn.clos), (⟨6, "negate"⟩, negate₆_fn.clos), (⟨3, "pick"⟩, pick₃_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨18, "at_least_two"⟩, some 1), (⟨11, "is_empty"⟩, some 1), (⟨6, "negate"⟩, some 1), (⟨3, "pick"⟩, some 3)] [.int, .bool, .bool, .int] [] []
    (.and (.appS 5 [.init] [(.bool (.lit 0))]) (.forallInt .tt (.forallStore (.appS 6 [.init, (.tmp 1)] [(.bool (.lit 0)), (.bool (.tmp 0))]) (.and (.appS 7 [(.tmp 1)] [(.bool (.tmp 0)), (.int (.lit 1)), (.int (.lit 2))]) (.forallInt .tt (.forallStore (.appS 8 [(.tmp 1), (.tmp 3)] [(.bool (.tmp 0)), (.int (.lit 1)), (.int (.lit 2)), (.int (.tmp 2))]) (.and (.appS 1 [(.tmp 3)] [(.cons (.int (.lit 3)) (.cons (.int (.lit 4)) .nil))]) (.forallInt .tt (.forallStore (.appS 2 [(.tmp 3), (.tmp 5)] [(.cons (.int (.lit 3)) (.cons (.int (.lit 4)) .nil)), (.int (.tmp 4))]) (.and (.appS 3 [(.tmp 5)] [.nil]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 5), (.tmp 7)] [.nil, (.bool (.tmp 6))]) (.forallInt (.and (.imp (.not (.eq (.tmp 6) (.lit 0))) (.eq (.tmp 8) (.lit 1))) (.imp (.not (.not (.eq (.tmp 6) (.lit 0)))) (.eq (.tmp 8) (.lit 0)))) (.appS 0 [(.tmp 7)] []))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨at_least_two₁₈_gives, is_empty₁₁_gives, negate₆_gives, pick₃_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((negate₆_spec.pre [(Value.bool (decide ((0 : Int) ≠ 0)))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (negate₆_spec.post [(Value.bool (decide ((0 : Int) ≠ 0)))] (μ) (Value.bool (decide (t0 ≠ 0))) (t1)) → ((pick₃_spec.pre [(Value.bool (decide (t0 ≠ 0))), (Value.int (1 : Int)), (Value.int (2 : Int))] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (pick₃_spec.post [(Value.bool (decide (t0 ≠ 0))), (Value.int (1 : Int)), (Value.int (2 : Int))] (t1) (Value.int t2) (t3)) → ((at_least_two₁₈_spec.pre [(Value.cons (Value.int (3 : Int)) (Value.cons (Value.int (4 : Int)) Value.nil))] (t3)) ∧ (∀ t4 : Int, True → (∀ t5 : Store, (at_least_two₁₈_spec.post [(Value.cons (Value.int (3 : Int)) (Value.cons (Value.int (4 : Int)) Value.nil))] (t3) (Value.int t4) (t5)) → ((is_empty₁₁_spec.pre [Value.nil] (t5)) ∧ (∀ t6 : Int, True → (∀ t7 : Store, (is_empty₁₁_spec.post [Value.nil] (t5) (Value.bool (decide (t6 ≠ 0))) (t7)) → (∀ t8 : Int, (((¬ (t6 = (0 : Int))) → (t8 = (1 : Int))) ∧ ((¬ (¬ (t6 = (0 : Int)))) → (t8 = (0 : Int)))) → True)))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, at_least_two₁₈_spec, is_empty₁₁_spec, negate₆_spec, pick₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(((((pick (negate false)) 1) 2) + (at_least_two (3 :: (4 :: [])))) + (if (is_empty []) then 1 else 0))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.binop .add (.binop .add (.app (.app (.app (.var ⟨3, "pick"⟩) (.app (.var ⟨6, "negate"⟩) (.bool false))) (.int 1)) (.int 2)) (.app (.var ⟨18, "at_least_two"⟩) (.cons (.int 3) (.cons (.int 4) .nil)))) (.ite (.app (.var ⟨11, "is_empty"⟩) .nil) (.int 1) (.int 0))) (fun _ _ => True) [(⟨18, "at_least_two"⟩, at_least_two₁₈_fn.clos), (⟨11, "is_empty"⟩, is_empty₁₁_fn.clos), (⟨6, "negate"⟩, negate₆_fn.clos), (⟨3, "pick"⟩, pick₃_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [at_least_two₁₈_fn, is_empty₁₁_fn, negate₆_fn, pick₃_fn]) (.cons (.cons (.cons (.cons .nil pick₃_body) negate₆_body) is_empty₁₁_body) at_least_two₁₈_body) (top1_wp μ)
