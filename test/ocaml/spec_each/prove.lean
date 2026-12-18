import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let inc x = ...`, with its contract. -/
def inc₂_fn : RecFun where
  name := ⟨2, "inc"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₃ : Int), arg0 = .int x₀ ∧ res = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `inc`. If the proof fails, write one by hand. -/
theorem inc₂_body : inc₂_fn.BodyOk .none [inc₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] (fun r₃ : Int => ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + 1)))
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.lit 1))) (.allTmp (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 4611686018427387903)))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 0)) (.and .tt (.and .tt .tt))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 0))) .tt))) (.not (.eq (.tmp 1) (.lit 0)))) .tt)) (.app 0 [(.tmp 0)]))))
    (by decide +kernel) rfl (fun r h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (∀ t0 : Int, (t0 = (x₀ + (1 : Int))) → (∀ t1 : Int, ((((-4611686018427387904 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (4611686018427387903 : Int)))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → (((True ∧ (True ∧ True)) ∧ ((((True ∧ (True ∧ True)) ∧ ((((-4611686018427387904 : Int) ≤ t0) → (True ∧ (True ∧ True))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t0)) → True))) ∧ (¬ (t1 = (0 : Int)))) ∧ True)) ∧ ((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (x₀ + 1)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `inc` meets its contract: every call of `inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem inc₂_correct : inc₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [inc₂_fn]) (.cons .nil inc₂_body) (by simp)

/-- `let double x = ...`, without a contract: it gets the empty contract. Its proof
    says that `double` doesn't fail on integers. -/
def double₆_fn : RecFun where
  name := ⟨6, "double"⟩
  recursive := false
  x := ⟨4, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨4, "x"⟩) (.var ⟨4, "x"⟩)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨2, "inc"⟩, inc₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₄ : Int), arg0 = .int x₄ ∧ ((-4611686018427387904) ≤ x₄) ∧ (x₄ ≤ 4611686018427387903)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₄ : Int) (result : Int), arg0 = .int x₄ ∧ res = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₆_body : double₆_fn.BodyOk .none [double₆_fn, inc₂_fn] := by
  intro va μ ⟨x₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨4, "x"⟩] (fun result : Int => ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903))
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨4, "x"⟩) (.var ⟨4, "x"⟩))) (.allTmp (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 4611686018427387903)))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 0)) (.and .tt (.and .tt .tt))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 0))) .tt))) (.not (.eq (.tmp 1) (.lit 0)))) .tt)) (.app 0 [(.tmp 0)]))))
    (by decide +kernel) rfl (fun r h => .intro x₄ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (∀ t0 : Int, (t0 = (x₄ + x₄)) → (∀ t1 : Int, ((((-4611686018427387904 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (4611686018427387903 : Int)))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → (((True ∧ (True ∧ True)) ∧ ((((True ∧ (True ∧ True)) ∧ ((((-4611686018427387904 : Int) ≤ t0) → (True ∧ (True ∧ True))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t0)) → True))) ∧ (¬ (t1 = (0 : Int)))) ∧ True)) ∧ ((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₆_correct : double₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₆_fn, inc₂_fn]) (.cons (.cons .nil inc₂_body) double₆_body) (by simp)

/-- `let quad x = ...`, with its contract. -/
def quad₈_fn : RecFun where
  name := ⟨8, "quad"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.app (.var ⟨6, "double"⟩) (.app (.var ⟨6, "double"⟩) (.app (.var ⟨2, "inc"⟩) (.var ⟨7, "x"⟩))))
  ρ := [(⟨6, "double"⟩, double₆_fn.clos), (⟨2, "inc"⟩, inc₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ ((-4611686018427387904) ≤ x₇) ∧ (x₇ ≤ 4611686018427387903) ∧ ((0 ≤ x₇) ∧ (x₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (r₉ : Int), arg0 = .int x₇ ∧ res = .int r₉ ∧ ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ ≥ 4)
      | _, _, _, _ => False }

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₈_body : quad₈_fn.BodyOk .none [quad₈_fn, double₆_fn, inc₂_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [quad₈_fn, double₆_fn, inc₂_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₈_correct : quad₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₈_fn, double₆_fn, inc₂_fn]) (.cons (.cons (.cons .nil inc₂_body) double₆_body) quad₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let _ = (quad 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [quad₈_fn, double₆_fn, inc₂_fn] (.letin ⟨10, "_"⟩ (.app (.var ⟨8, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨8, "quad"⟩, quad₈_fn.clos), (⟨6, "double"⟩, double₆_fn.clos), (⟨2, "inc"⟩, inc₂_fn.clos)] μ := by
  simp [quad₈_fn, double₆_fn, inc₂_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let _ = (quad 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨10, "_"⟩ (.app (.var ⟨8, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨8, "quad"⟩, quad₈_fn.clos), (⟨6, "double"⟩, double₆_fn.clos), (⟨2, "inc"⟩, inc₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [quad₈_fn, double₆_fn, inc₂_fn]) (.cons (.cons (.cons .nil inc₂_body) double₆_body) quad₈_body) (top1_wp μ)
