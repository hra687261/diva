import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `next`. -/
def next₃_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (x₁ : Int) (count₀ : Int), μ[0]? = some [.int count₀] ∧ arg0 = .int x₁ ∧ (isSInt32 count₀) ∧ (isSInt32 x₁) ∧ ((0 ≤ x₁) ∧ (x₁ < 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁ : Int) (result₄ : Int) (count₀ : Int), μ'[0]? = some [.int count₀] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁ ∧ res = .int result₄ ∧ (isSInt32 count₀) ∧ (isSInt32 result₄) ∧ (result₄ = (x₁ + 1))
      | _, _, _, _ => False }

/-- `let next x = ...`, with its contract. -/
def next₃_fn : RecFun where
  name := ⟨3, "next"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "x"⟩) (.int 1)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "count"⟩, (.ref 0))]
  spec := next₃_spec

/-- The result of `next` is an integer. -/
theorem next₃_gives : next₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [next₃_spec] at h
  split at h
  · obtain ⟨_, r, _, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₃_body : next₃_fn.BodyOk .none [next₃_fn] := by
  intro va μ ⟨x₁, count₀, hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨1, "x"⟩] [] [] [(⟨0, "count"⟩, 0)]
    (fun (result₄_v : Value) (μ' : Store) => ∃ (result₄ : Int), result₄_v = .int result₄ ∧ ∃ (count₀ : Int), μ'[0]? = some [.int count₀] ∧ μ'[0]? = μ[0]? ∧ (isSInt32 count₀) ∧ (isSInt32 result₄) ∧ (result₄ = (x₁ + 1)))
    [(⟨3, "next"⟩, none)] [.value] [] [] true
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨1, "x"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.appS 0 [.init] [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₄, hres, w0, hc0, hf0, h⟩ => .intro x₁ (.intro result₄ (.intro w0 (⟨hc0, hf0, rfl, hres, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = (x₁ + (1 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (result₄ : Int), (Value.int t0) = .int result₄ ∧ ∃ (count₀ : Int), μ[0]? = some [.int count₀] ∧ μ[0]? = μ[0]? ∧ (isSInt32 count₀) ∧ (isSInt32 result₄) ∧ (result₄ = (x₁ + 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₃_correct : next₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₃_fn]) (.cons .nil next₃_body) (by simp)

/-- The contract of `tick`. -/
def tick₈_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int), μ[0]? = some [.int count₀] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ ((0 ≤ count₀) ∧ (count₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, _, μ' => ∃ (count₀ : Int), μ'[0]? = some [.int count₀] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ ((1 ≤ count₀) ∧ (count₀ ≤ 100))
      | _, _, _, _ => False }

/-- `let tick _ = ...`, with its contract. -/
def tick₈_fn : RecFun where
  name := ⟨8, "tick"⟩
  recursive := false
  x := ⟨5, "_"⟩
  body := (.letin ⟨7, "_"⟩ (.assign (.var ⟨0, "count"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "count"⟩)) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit)
  ρ := [(⟨3, "next"⟩, next₃_fn.clos), (⟨0, "count"⟩, (.ref 0))]
  spec := tick₈_spec

/-- The proof obligation of `tick`. If the proof fails, write one by hand. -/
theorem tick₈_body : tick₈_fn.BodyOk .none [tick₈_fn, next₃_fn] := by
  intro va μ ⟨count₀, hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "count"⟩, 0)]
    (fun μ' : Store => ∃ (count₀ : Int), μ'[0]? = some [.int count₀] ∧ (isSInt32 count₀) ∧ ((1 ≤ count₀) ∧ (count₀ ≤ 100)))
    [(⟨8, "tick"⟩, none), (⟨3, "next"⟩, none)] [.value, .value] [] []
    (.and (.ok .init (.deref (.ref 0))) (.forallVal (.gives .init (.deref (.ref 0)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.forallInt (.eq (.tmp 2) (.add (.tmp 1) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.and (.ok .init (.assign (.ref 0) (.int (.tmp 2)))) (.appS 0 [(.after .init (.assign (.ref 0) (.int (.tmp 2))))] []))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨w0, hc0, h⟩ => .intro w0 (⟨hc0, rfl, h⟩))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 0)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 0)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 + (1 : Int))) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (assignV μ (Value.ref 0) (Value.int t2)).1 = true) ∧ (∃ (count₀ : Int), (assignV μ (Value.ref 0) (Value.int t2)).2[0]? = some [.int count₀] ∧ (isSInt32 count₀) ∧ ((1 ≤ count₀) ∧ (count₀ ≤ 100)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `tick` meets its contract: every call of `tick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tick₈_correct : tick₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [tick₈_fn, next₃_fn]) (.cons (.cons .nil next₃_body) tick₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (tick ()) in (next !count))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [tick₈_fn, next₃_fn] (.letin ⟨10, "_"⟩ (.app (.var ⟨8, "tick"⟩) .unit) (.app (.var ⟨3, "next"⟩) (.deref (.var ⟨0, "count"⟩)))) (fun _ _ => True) [(⟨8, "tick"⟩, tick₈_fn.clos), (⟨3, "next"⟩, next₃_fn.clos), (⟨0, "count"⟩, (.ref 0))] [[(.int 10)]] := by
  generalize hμ : ([[(.int 10)]] : Store) = μ
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "count"⟩, 0)] (fun _ => True) [(⟨8, "tick"⟩, some 1), (⟨3, "next"⟩, some 1)] [.value, .int] [] []
    (.and (.appS 1 [.init] [.unit]) (.forallVal .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [.unit, (.tmp 0)]) (.and (.ok (.tmp 1) (.deref (.ref 0))) (.forallVal (.gives (.tmp 1) (.deref (.ref 0)) (.tmp 2)) (.and (.appS 3 [(.tmp 1)] [(.tmp 2)]) (.forallInt .tt (.forallStore (.appS 4 [(.tmp 1), (.tmp 4)] [(.tmp 2), (.int (.tmp 3))]) (.appS 0 [(.tmp 4)] [])))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, next₃_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((tick₈_spec.pre [Value.unit] (μ)) ∧ (∀ t0 : Value, True → (∀ t1 : Store, (tick₈_spec.post [Value.unit] (μ) t0 (t1)) → ((Outcome.isOk (derefV t1 (Value.ref 0)) = true) ∧ (∀ t2 : Value, ((derefV t1 (Value.ref 0)) = .ok t2) → ((next₃_spec.pre [t2] (t1)) ∧ (∀ t3 : Int, True → (∀ t4 : Store, (next₃_spec.post [t2] (t1) (Value.int t3) (t4)) → True))))))))
  subst hμ
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, tick₈_spec, next₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (tick ()) in (next !count))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨10, "_"⟩ (.app (.var ⟨8, "tick"⟩) .unit) (.app (.var ⟨3, "next"⟩) (.deref (.var ⟨0, "count"⟩)))) (fun _ _ => True) [(⟨8, "tick"⟩, tick₈_fn.clos), (⟨3, "next"⟩, next₃_fn.clos), (⟨0, "count"⟩, (.ref 0))] [[(.int 10)]] :=
  Holds.of_wp (S := .none) (Γ := [tick₈_fn, next₃_fn]) (.cons (.cons .nil next₃_body) tick₈_body) top1_wp
