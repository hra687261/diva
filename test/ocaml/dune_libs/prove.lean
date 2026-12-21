import Diva.Verify.Vc
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `Mylib.Util.next`. -/
def Mylib.Util.next₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₁ : Int), arg0 = .int x₁ ∧ ((-4611686018427387904) ≤ x₁) ∧ (x₁ ≤ 4611686018427387903) ∧ ((0 ≤ x₁) ∧ (x₁ < 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁ : Int) (r₄ : Int), arg0 = .int x₁ ∧ res = .int r₄ ∧ ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ (r₄ = (x₁ + 1))
      | _, _, _, _ => False }

/-- `let Mylib.Util.next x = ...`, with its contract. -/
def Mylib.Util.next₃_fn : RecFun where
  name := ⟨3, "Mylib.Util.next"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "x"⟩) (.var ⟨0, "Base.Consts.one"⟩)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "Base.Consts.one"⟩, (.int 1))]
  spec := Mylib.Util.next₃_spec

/-- The result of `Mylib.Util.next` is an integer. -/
theorem Mylib.Util.next₃_gives : Mylib.Util.next₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [Mylib.Util.next₃_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `Mylib.Util.next`. If the proof fails, write one by hand. -/
theorem Mylib.Util.next₃_body : Mylib.Util.next₃_fn.BodyOk .none [Mylib.Util.next₃_fn] := by
  intro va μ ⟨x₁, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨1, "x"⟩, ⟨0, "Base.Consts.one"⟩] [] [] []
    (fun (r₄_v : Value) (μ' : Store) => ∃ (r₄ : Int), r₄_v = .int r₄ ∧ ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ (r₄ = (x₁ + 1)))
    [(⟨3, "Mylib.Util.next"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.add (.var ⟨1, "x"⟩) (.var ⟨0, "Base.Consts.one"⟩))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.post .init [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨r₄, hres, h⟩ => .intro x₁ (.intro r₄ (⟨rfl, hres, h⟩)))
  kernel_show (let «Base.Consts.one₀» : Int := (1); (∀ t0 : Int, (t0 = (x₁ + «Base.Consts.one₀»)) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ (∃ (r₄ : Int), (Value.int t0) = .int r₄ ∧ ((-4611686018427387904) ≤ r₄) ∧ (r₄ ≤ 4611686018427387903) ∧ (r₄ = (x₁ + 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `Mylib.Util.next` meets its contract: every call of `Mylib.Util.next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Mylib.Util.next₃_correct : Mylib.Util.next₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Mylib.Util.next₃_fn]) (.cons .nil Mylib.Util.next₃_body) (by simp)

/-- The contract of `Mylib.Calc.twice`. -/
def Mylib.Calc.twice₆_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₅ : Int), arg0 = .int x₅ ∧ ((-4611686018427387904) ≤ x₅) ∧ (x₅ ≤ 4611686018427387903) ∧ ((0 ≤ x₅) ∧ (x₅ < 50))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₅ : Int) (r₇ : Int), arg0 = .int x₅ ∧ res = .int r₇ ∧ ((-4611686018427387904) ≤ r₇) ∧ (r₇ ≤ 4611686018427387903) ∧ (r₇ = (x₅ + 2))
      | _, _, _, _ => False }

/-- `let Mylib.Calc.twice x = ...`, with its contract. -/
def Mylib.Calc.twice₆_fn : RecFun where
  name := ⟨6, "Mylib.Calc.twice"⟩
  recursive := false
  x := ⟨5, "x"⟩
  body := (.app (.var ⟨3, "Mylib.Util.next"⟩) (.app (.var ⟨3, "Mylib.Util.next"⟩) (.var ⟨5, "x"⟩)))
  ρ := [(⟨3, "Mylib.Util.next"⟩, Mylib.Util.next₃_fn.clos), (⟨0, "Base.Consts.one"⟩, (.int 1))]
  spec := Mylib.Calc.twice₆_spec

/-- The result of `Mylib.Calc.twice` is an integer. -/
theorem Mylib.Calc.twice₆_gives : Mylib.Calc.twice₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [Mylib.Calc.twice₆_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `Mylib.Calc.twice`. If the proof fails, write one by hand. -/
theorem Mylib.Calc.twice₆_body : Mylib.Calc.twice₆_fn.BodyOk .none [Mylib.Calc.twice₆_fn, Mylib.Util.next₃_fn] := by
  intro va μ ⟨x₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨5, "x"⟩] [] [] []
    (fun (r₇_v : Value) (μ' : Store) => ∃ (r₇ : Int), r₇_v = .int r₇ ∧ ((-4611686018427387904) ≤ r₇) ∧ (r₇ ≤ 4611686018427387903) ∧ (r₇ = (x₅ + 2)))
    [(⟨6, "Mylib.Calc.twice"⟩, none), (⟨3, "Mylib.Util.next"⟩, some ⟨1, [], .int⟩)] [] [] true
    (.and (.pre ⟨3, "Mylib.Util.next"⟩ [(.int (.var ⟨5, "x"⟩))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨3, "Mylib.Util.next"⟩ [(.int (.var ⟨5, "x"⟩))] .init (.int (.tmp 0)) (.tmp 1)) (.and (.pre ⟨3, "Mylib.Util.next"⟩ [(.int (.tmp 0))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨3, "Mylib.Util.next"⟩ [(.int (.tmp 0))] (.tmp 1) (.int (.tmp 2)) (.tmp 3)) (.post (.tmp 3) [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl, rfl, Mylib.Util.next₃_gives⟩, trivial⟩) trivial
    (fun _ _ ⟨r₇, hres, h⟩ => .intro x₅ (.intro r₇ (⟨rfl, hres, h⟩)))
  kernel_show (((Mylib.Util.next₃_spec.pre [(Value.int x₅)] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (Mylib.Util.next₃_spec.post [(Value.int x₅)] (μ) (Value.int t0) (t1)) → ((Mylib.Util.next₃_spec.pre [(Value.int t0)] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (Mylib.Util.next₃_spec.post [(Value.int t0)] (t1) (Value.int t2) (t3)) → (∃ (r₇ : Int), (Value.int t2) = .int r₇ ∧ ((-4611686018427387904) ≤ r₇) ∧ (r₇ ≤ 4611686018427387903) ∧ (r₇ = (x₅ + 2))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Mylib.Util.next₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `Mylib.Calc.twice` meets its contract: every call of `Mylib.Calc.twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Mylib.Calc.twice₆_correct : Mylib.Calc.twice₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Mylib.Calc.twice₆_fn, Mylib.Util.next₃_fn]) (.cons (.cons .nil Mylib.Util.next₃_body) Mylib.Calc.twice₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (Mylib.Calc.twice 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Mylib.Calc.twice₆_fn, Mylib.Util.next₃_fn] (.letin ⟨8, "_"⟩ (.app (.var ⟨6, "Mylib.Calc.twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨6, "Mylib.Calc.twice"⟩, Mylib.Calc.twice₆_fn.clos), (⟨3, "Mylib.Util.next"⟩, Mylib.Util.next₃_fn.clos), (⟨0, "Base.Consts.one"⟩, (.int 1))] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨6, "Mylib.Calc.twice"⟩, some ⟨1, [], .int⟩), (⟨3, "Mylib.Util.next"⟩, none)] [] []
    (.and (.pre ⟨6, "Mylib.Calc.twice"⟩ [(.int (.lit 3))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨6, "Mylib.Calc.twice"⟩ [(.int (.lit 3))] .init (.int (.tmp 0)) (.tmp 1)) (.forall_ .int (.eq (.tmp 2) (.tmp 0)) (.post (.tmp 1) [])))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, Mylib.Calc.twice₆_gives⟩, rfl, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((Mylib.Calc.twice₆_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (Mylib.Calc.twice₆_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → True))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Mylib.Calc.twice₆_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let _ = (Mylib.Calc.twice 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨8, "_"⟩ (.app (.var ⟨6, "Mylib.Calc.twice"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨6, "Mylib.Calc.twice"⟩, Mylib.Calc.twice₆_fn.clos), (⟨3, "Mylib.Util.next"⟩, Mylib.Util.next₃_fn.clos), (⟨0, "Base.Consts.one"⟩, (.int 1))] μ :=
  Holds.of_wp (S := .none) (Γ := [Mylib.Calc.twice₆_fn, Mylib.Util.next₃_fn]) (.cons (.cons .nil Mylib.Util.next₃_body) Mylib.Calc.twice₆_body) (top1_wp μ)
