import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `tick`. -/
def tick₄_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int), μ[0]? = some [.int count₀] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ ((0 ≤ count₀) ∧ (count₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₀ : Int) (count_old₀ : Int), μ'[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (count₀ = (count_old₀ + 1))
      | _, _, _, _ => False }

/-- `let tick _ = ...`, with its contract. -/
def tick₄_fn : RecFun where
  name := ⟨4, "tick"⟩
  recursive := false
  x := ⟨1, "_"⟩
  body := (.letin ⟨3, "_"⟩ (.assign (.var ⟨0, "count"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "count"⟩)) (.int 1)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit)
  ρ := [(⟨0, "count"⟩, (.ref 0))]
  spec := tick₄_spec

/-- The proof obligation of `tick`. If the proof fails, write one by hand. -/
theorem tick₄_body : tick₄_fn.BodyOk .none [tick₄_fn] := by
  intro va μ ⟨count₀, hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [] [(⟨0, "count"⟩, 0)]
    (fun μ' : Store => ∃ (count₀ : Int) (count_old₀ : Int), μ'[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ (isSInt32 count₀) ∧ (count₀ = (count_old₀ + 1)))
    [(⟨4, "tick"⟩, none)] [] []
    (.and (.ok .init (.deref (.ref 0))) (.forall_ .val (.gives .init (.deref (.ref 0)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forall_ .int (.veq (.tmp 0) (.int (.tmp 1))) (.forall_ .int (.eq (.tmp 2) (.add (.tmp 1) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.and (.ok .init (.assign (.ref 0) (.int (.tmp 2)))) (.post (.after .init (.assign (.ref 0) (.int (.tmp 2)))) []))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨w0, o0, hc0, ho0, h⟩ => .intro w0 (.intro o0 (⟨hc0, ho0, rfl, h⟩)))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 0)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 0)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 + (1 : Int))) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (assignV μ (Value.ref 0) (Value.int t2)).1 = true) ∧ (∃ (count₀ : Int) (count_old₀ : Int), (assignV μ (Value.ref 0) (Value.int t2)).2[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ (isSInt32 count₀) ∧ (count₀ = (count_old₀ + 1)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `tick` meets its contract: every call of `tick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tick₄_correct : tick₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [tick₄_fn]) (.cons .nil tick₄_body) (by simp)

/-- The contract of `twice`. -/
def twice₉_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int), μ[0]? = some [.int count₀] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ ((0 ≤ count₀) ∧ (count₀ < 50))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₀ : Int) (count_old₀ : Int), μ'[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (count₀ = (count_old₀ + 2))
      | _, _, _, _ => False }

/-- `let twice _ = ...`, with its contract. -/
def twice₉_fn : RecFun where
  name := ⟨9, "twice"⟩
  recursive := false
  x := ⟨6, "_"⟩
  body := (.letin ⟨7, "_"⟩ (.app (.var ⟨4, "tick"⟩) .unit) (.letin ⟨8, "_"⟩ (.app (.var ⟨4, "tick"⟩) .unit) .unit))
  ρ := [(⟨4, "tick"⟩, tick₄_fn.clos), (⟨0, "count"⟩, (.ref 0))]
  spec := twice₉_spec

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₉_body : twice₉_fn.BodyOk .none [twice₉_fn, tick₄_fn] := by
  intro va μ ⟨count₀, hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [] [(⟨0, "count"⟩, 0)]
    (fun μ' : Store => ∃ (count₀ : Int) (count_old₀ : Int), μ'[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ (isSInt32 count₀) ∧ (count₀ = (count_old₀ + 2)))
    [(⟨9, "twice"⟩, none), (⟨4, "tick"⟩, some ⟨1, [], .val⟩)] [] []
    (.and (.pre ⟨4, "tick"⟩ [.unit] .init) (.forall_ .val .tt (.forall_ .store (.postOf ⟨4, "tick"⟩ [.unit] .init (.tmp 0) (.tmp 1)) (.and (.pre ⟨4, "tick"⟩ [.unit] (.tmp 1)) (.forall_ .val .tt (.forall_ .store (.postOf ⟨4, "tick"⟩ [.unit] (.tmp 1) (.tmp 2) (.tmp 3)) (.post (.tmp 3) [])))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl, rfl, trivial⟩, trivial⟩) trivial
    (fun _ _ ⟨w0, o0, hc0, ho0, h⟩ => .intro w0 (.intro o0 (⟨hc0, ho0, rfl, h⟩)))
  kernel_show (((tick₄_spec.pre [Value.unit] (μ)) ∧ (∀ t0 : Value, True → (∀ t1 : Store, (tick₄_spec.post [Value.unit] (μ) t0 (t1)) → ((tick₄_spec.pre [Value.unit] (t1)) ∧ (∀ t2 : Value, True → (∀ t3 : Store, (tick₄_spec.post [Value.unit] (t1) t2 (t3)) → (∃ (count₀ : Int) (count_old₀ : Int), t3[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ (isSInt32 count₀) ∧ (count₀ = (count_old₀ + 2))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, tick₄_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₉_correct : twice₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₉_fn, tick₄_fn]) (.cons (.cons .nil tick₄_body) twice₉_body) (by simp)

/-- The contract of `wrong`. -/
def wrong₁₄_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (count₀ : Int), μ[0]? = some [.int count₀] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ ((0 ≤ count₀) ∧ (count₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, _, μ' => ∃ (count₀ : Int) (count_old₀ : Int), μ'[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ arg0 = .unit ∧ (isSInt32 count₀) ∧ (count₀ = (count_old₀ + 2))
      | _, _, _, _ => False }

/-- `let wrong _ = ...`, with its contract. -/
def wrong₁₄_fn : RecFun where
  name := ⟨14, "wrong"⟩
  recursive := false
  x := ⟨11, "_"⟩
  body := (.letin ⟨13, "_"⟩ (.assign (.var ⟨0, "count"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "count"⟩)) (.int 1)) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit)
  ρ := [(⟨9, "twice"⟩, twice₉_fn.clos), (⟨4, "tick"⟩, tick₄_fn.clos), (⟨0, "count"⟩, (.ref 0))]
  spec := wrong₁₄_spec

/-- The proof obligation of `wrong`. If the proof fails, write one by hand. -/
theorem wrong₁₄_body : wrong₁₄_fn.BodyOk .none [wrong₁₄_fn, twice₉_fn, tick₄_fn] := by
  intro va μ ⟨count₀, hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body_unit [] [(⟨0, "count"⟩, 0)]
    (fun μ' : Store => ∃ (count₀ : Int) (count_old₀ : Int), μ'[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ (isSInt32 count₀) ∧ (count₀ = (count_old₀ + 2)))
    [(⟨14, "wrong"⟩, none), (⟨9, "twice"⟩, none), (⟨4, "tick"⟩, none)] [] []
    (.and (.ok .init (.deref (.ref 0))) (.forall_ .val (.gives .init (.deref (.ref 0)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forall_ .int (.veq (.tmp 0) (.int (.tmp 1))) (.forall_ .int (.eq (.tmp 2) (.add (.tmp 1) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.and (.ok .init (.assign (.ref 0) (.int (.tmp 2)))) (.post (.after .init (.assign (.ref 0) (.int (.tmp 2)))) []))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨w0, o0, hc0, ho0, h⟩ => .intro w0 (.intro o0 (⟨hc0, ho0, rfl, h⟩)))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 0)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 0)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 + (1 : Int))) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (assignV μ (Value.ref 0) (Value.int t2)).1 = true) ∧ (∃ (count₀ : Int) (count_old₀ : Int), (assignV μ (Value.ref 0) (Value.int t2)).2[0]? = some [.int count₀] ∧ μ[0]? = some [.int count_old₀] ∧ (isSInt32 count₀) ∧ (count₀ = (count_old₀ + 2)))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `wrong` meets its contract: every call of `wrong` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem wrong₁₄_correct : wrong₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [wrong₁₄_fn, twice₉_fn, tick₄_fn]) (.cons (.cons (.cons .nil tick₄_body) twice₉_body) wrong₁₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (twice ()) in !count)`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [wrong₁₄_fn, twice₉_fn, tick₄_fn] (.letin ⟨16, "_"⟩ (.app (.var ⟨9, "twice"⟩) .unit) (.deref (.var ⟨0, "count"⟩))) (fun _ _ => True) [(⟨14, "wrong"⟩, wrong₁₄_fn.clos), (⟨9, "twice"⟩, twice₉_fn.clos), (⟨4, "tick"⟩, tick₄_fn.clos), (⟨0, "count"⟩, (.ref 0))] [[(.int 0)]] := by
  generalize hμ : ([[(.int 0)]] : Store) = μ
  apply Vc.vc_body_unit [] [(⟨0, "count"⟩, 0)] (fun _ => True) [(⟨14, "wrong"⟩, none), (⟨9, "twice"⟩, some ⟨1, [], .val⟩), (⟨4, "tick"⟩, none)] [] []
    (.and (.pre ⟨9, "twice"⟩ [.unit] .init) (.forall_ .val .tt (.forall_ .store (.postOf ⟨9, "twice"⟩ [.unit] .init (.tmp 0) (.tmp 1)) (.and (.ok (.tmp 1) (.deref (.ref 0))) (.forall_ .val (.gives (.tmp 1) (.deref (.ref 0)) (.tmp 2)) (.post (.tmp 1) []))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl, rfl, trivial⟩, rfl, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((twice₉_spec.pre [Value.unit] (μ)) ∧ (∀ t0 : Value, True → (∀ t1 : Store, (twice₉_spec.post [Value.unit] (μ) t0 (t1)) → ((Outcome.isOk (derefV t1 (Value.ref 0)) = true) ∧ (∀ t2 : Value, ((derefV t1 (Value.ref 0)) = .ok t2) → True)))))
  subst hμ
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, twice₉_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (twice ()) in !count)` runs without error. -/
theorem top1_safe : Holds (.letin ⟨16, "_"⟩ (.app (.var ⟨9, "twice"⟩) .unit) (.deref (.var ⟨0, "count"⟩))) (fun _ _ => True) [(⟨14, "wrong"⟩, wrong₁₄_fn.clos), (⟨9, "twice"⟩, twice₉_fn.clos), (⟨4, "tick"⟩, tick₄_fn.clos), (⟨0, "count"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := .none) (Γ := [wrong₁₄_fn, twice₉_fn, tick₄_fn]) (.cons (.cons (.cons .nil tick₄_body) twice₉_body) wrong₁₄_body) top1_wp
