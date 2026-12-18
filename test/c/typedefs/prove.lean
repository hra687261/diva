import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next a = ...`, with its contract. -/
def next₂_fn : RecFun where
  name := ⟨2, "next"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "a"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ (isSInt32 a₀) ∧ (a₀ < 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₀ : Int) (result₃ : Int), arg0 = .int a₀ ∧ res = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (a₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₂_body : next₂_fn.BodyOk .none [next₂_fn] := by
  intro va μ ⟨a₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "a"⟩] (fun result₃ : Int => (isSInt32 result₃) ∧ (result₃ = (a₀ + 1)))
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨0, "a"⟩) (.lit 1))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.and .tt (.and .tt .tt))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) .tt))) (.not (.eq (.tmp 1) (.lit 0)))) .tt)) (.app 0 [(.tmp 0)]))))
    (by decide +kernel) rfl (fun r h => .intro a₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (∀ t0 : Int, (t0 = (a₀ + (1 : Int))) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → (((True ∧ (True ∧ True)) ∧ ((((True ∧ (True ∧ True)) ∧ ((((-2147483648 : Int) ≤ t0) → (True ∧ (True ∧ True))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → True))) ∧ (¬ (t1 = (0 : Int)))) ∧ True)) ∧ (isSInt32 t0) ∧ (t0 = (a₀ + 1)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₂_correct : next₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₂_fn]) (.cons .nil next₂_body) (by simp)

/-- `first`, which has no contract. -/
def first₆_val : Value := .clos [] ⟨4, "p"⟩ (.letin ⟨5, "x"⟩ (.field (.var ⟨4, "p"⟩) 0) (.var ⟨5, "x"⟩)) [(⟨2, "next"⟩, next₂_fn.clos)]

/-- `let twice a = ...`, with its contract. -/
def twice₉_fn : RecFun where
  name := ⟨9, "twice"⟩
  recursive := false
  x := ⟨7, "a"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .mul (.int 2) (.var ⟨7, "a"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨6, "first"⟩, first₆_val), (⟨2, "next"⟩, next₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₇ : Int), arg0 = .int a₇ ∧ (isSInt32 a₇) ∧ (((0 - 1000) < a₇) ∧ (a₇ < 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₇ : Int) (result₁₀ : Int), arg0 = .int a₇ ∧ res = .int result₁₀ ∧ (isSInt32 result₁₀) ∧ (result₁₀ = (2 * a₇))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₉_body : twice₉_fn.BodyOk .none [twice₉_fn, next₂_fn] := by
  intro va μ ⟨a₇, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨7, "a"⟩] (fun result₁₀ : Int => (isSInt32 result₁₀) ∧ (result₁₀ = (2 * a₇)))
    (.allTmp (.eq (.tmp 0) (.mul (.lit 2) (.var ⟨7, "a"⟩))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.and .tt (.and .tt .tt))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) .tt))) (.not (.eq (.tmp 1) (.lit 0)))) .tt)) (.app 0 [(.tmp 0)]))))
    (by decide +kernel) rfl (fun r h => .intro a₇ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (∀ t0 : Int, (t0 = ((2 : Int) * a₇)) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → (((True ∧ (True ∧ True)) ∧ ((((True ∧ (True ∧ True)) ∧ ((((-2147483648 : Int) ≤ t0) → (True ∧ (True ∧ True))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → True))) ∧ (¬ (t1 = (0 : Int)))) ∧ True)) ∧ (isSInt32 t0) ∧ (t0 = (2 * a₇)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₉_correct : twice₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₉_fn, next₂_fn]) (.cons (.cons .nil next₂_body) twice₉_body) (by simp)

/-- `let swapped p = ...`, with its contract. -/
def swapped₁₃_fn : RecFun where
  name := ⟨13, "swapped"⟩
  recursive := false
  x := ⟨11, "p"⟩
  body := (.letin ⟨12, "q"⟩ (.record [(.field (.var ⟨11, "p"⟩) 1), (.int 0)]) (.var ⟨12, "q"⟩))
  ρ := [(⟨9, "twice"⟩, twice₉_fn.clos), (⟨6, "first"⟩, first₆_val), (⟨2, "next"⟩, next₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (p₁₁_0 : Int) (p₁₁_1 : Int), arg0 = .record [.int p₁₁_0, .int p₁₁_1] ∧ isSInt32 p₁₁_0 ∧ isSInt32 p₁₁_1 ∧ ((0 ≤ p₁₁_1) ∧ (p₁₁_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₁₁_0 : Int) (p₁₁_1 : Int) (result₁₄_0 : Int) (result₁₄_1 : Int), arg0 = .record [.int p₁₁_0, .int p₁₁_1] ∧ res = .record [.int result₁₄_0, .int result₁₄_1] ∧ isSInt32 p₁₁_0 ∧ isSInt32 p₁₁_1 ∧ isSInt32 result₁₄_0 ∧ isSInt32 result₁₄_1 ∧ ((result₁₄_0 = p₁₁_1) ∧ (result₁₄_1 = 0))
      | _, _, _, _ => False }

/-- The proof obligation of `swapped`. If the proof fails, write one by hand. -/
theorem swapped₁₃_body : swapped₁₃_fn.BodyOk .none [swapped₁₃_fn, twice₉_fn, next₂_fn] := by
  intro va μ ⟨p₁₁_0, p₁₁_1, hva, hpre⟩
  subst hva
  simp [swapped₁₃_fn, twice₉_fn, first₆_val, next₂_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `swapped` meets its contract: every call of `swapped` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swapped₁₃_correct : swapped₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swapped₁₃_fn, twice₉_fn, next₂_fn]) (.cons (.cons (.cons .nil next₂_body) twice₉_body) swapped₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let small = (((255 mod 256) + 256) mod 256) in (let small = ((((let %r = (small + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) mod 256) + 256) mod 256) in (let t = (twice 4) in (let p = {(next t); 3} in (let s = (swapped p) in (let %r = ((let %r = (p.0 + p.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [swapped₁₃_fn, twice₉_fn, next₂_fn] (.letin ⟨15, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨17, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "small"⟩) (.int 1)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨18, "t"⟩ (.app (.var ⟨9, "twice"⟩) (.int 4)) (.letin ⟨19, "p"⟩ (.record [(.app (.var ⟨2, "next"⟩) (.var ⟨18, "t"⟩)), (.int 3)]) (.letin ⟨20, "s"⟩ (.app (.var ⟨13, "swapped"⟩) (.var ⟨19, "p"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨19, "p"⟩) 0) (.field (.var ⟨19, "p"⟩) 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨20, "s"⟩) 0)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (fun _ _ => True) [(⟨13, "swapped"⟩, swapped₁₃_fn.clos), (⟨9, "twice"⟩, twice₉_fn.clos), (⟨6, "first"⟩, first₆_val), (⟨2, "next"⟩, next₂_fn.clos)] μ := by
  simp [swapped₁₃_fn, twice₉_fn, first₆_val, next₂_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let small = (((255 mod 256) + 256) mod 256) in (let small = ((((let %r = (small + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) mod 256) + 256) mod 256) in (let t = (twice 4) in (let p = {(next t); 3} in (let s = (swapped p) in (let %r = ((let %r = (p.0 + p.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨15, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨17, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "small"⟩) (.int 1)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨18, "t"⟩ (.app (.var ⟨9, "twice"⟩) (.int 4)) (.letin ⟨19, "p"⟩ (.record [(.app (.var ⟨2, "next"⟩) (.var ⟨18, "t"⟩)), (.int 3)]) (.letin ⟨20, "s"⟩ (.app (.var ⟨13, "swapped"⟩) (.var ⟨19, "p"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨19, "p"⟩) 0) (.field (.var ⟨19, "p"⟩) 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨20, "s"⟩) 0)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (fun _ _ => True) [(⟨13, "swapped"⟩, swapped₁₃_fn.clos), (⟨9, "twice"⟩, twice₉_fn.clos), (⟨6, "first"⟩, first₆_val), (⟨2, "next"⟩, next₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [swapped₁₃_fn, twice₉_fn, next₂_fn]) (.cons (.cons (.cons .nil next₂_body) twice₉_body) swapped₁₃_body) (top1_wp μ)
