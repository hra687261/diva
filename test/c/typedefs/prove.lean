import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `next`. -/
def next₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ (isSInt32 a₀) ∧ (a₀ < 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₀ : Int) (result₃ : Int), arg0 = .int a₀ ∧ res = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (a₀ + 1))
      | _, _, _, _ => False }

/-- `let next a = ...`, with its contract. -/
def next₂_fn : RecFun where
  name := ⟨2, "next"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "a"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := next₂_spec

/-- The result of `next` is an integer. -/
theorem next₂_gives : next₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [next₂_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₂_body : next₂_fn.BodyOk .none [next₂_fn] := by
  intro va μ ⟨a₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "a"⟩] [] [] []
    (fun (result₃_v : Value) (μ' : Store) => ∃ (result₃ : Int), result₃_v = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (a₀ + 1)))
    [(⟨2, "next"⟩, none)] [.value] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.add (.var ⟨0, "a"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.post .init [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨result₃, hres, h⟩ => .intro a₀ (.intro result₃ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (a₀ + (1 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (result₃ : Int), (Value.int t0) = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (a₀ + 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₂_correct : next₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₂_fn]) (.cons .nil next₂_body) (by simp)

/-- `first`, which has no contract. -/
def first₆_val : Value := .clos [] ⟨4, "p"⟩ (.letin ⟨5, "x"⟩ (.field (.var ⟨4, "p"⟩) 0) (.var ⟨5, "x"⟩)) [(⟨2, "next"⟩, next₂_fn.clos)]

/-- The contract of `twice`. -/
def twice₉_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (a₇ : Int), arg0 = .int a₇ ∧ (isSInt32 a₇) ∧ (((0 - 1000) < a₇) ∧ (a₇ < 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₇ : Int) (result₁₀ : Int), arg0 = .int a₇ ∧ res = .int result₁₀ ∧ (isSInt32 result₁₀) ∧ (result₁₀ = (2 * a₇))
      | _, _, _, _ => False }

/-- `let twice a = ...`, with its contract. -/
def twice₉_fn : RecFun where
  name := ⟨9, "twice"⟩
  recursive := false
  x := ⟨7, "a"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .mul (.int 2) (.var ⟨7, "a"⟩)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨6, "first"⟩, first₆_val), (⟨2, "next"⟩, next₂_fn.clos)]
  spec := twice₉_spec

/-- The result of `twice` is an integer. -/
theorem twice₉_gives : twice₉_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [twice₉_spec] at h
  split at h
  · obtain ⟨_, r, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₉_body : twice₉_fn.BodyOk .none [twice₉_fn, next₂_fn] := by
  intro va μ ⟨a₇, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨7, "a"⟩] [] [] []
    (fun (result₁₀_v : Value) (μ' : Store) => ∃ (result₁₀ : Int), result₁₀_v = .int result₁₀ ∧ (isSInt32 result₁₀) ∧ (result₁₀ = (2 * a₇)))
    [(⟨9, "twice"⟩, none), (⟨2, "next"⟩, none)] [.value, .value] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.mul (.lit 2) (.var ⟨7, "a"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.post .init [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₁₀, hres, h⟩ => .intro a₇ (.intro result₁₀ (⟨rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = ((2 : Int) * a₇)) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ (result₁₀ : Int), (Value.int t0) = .int result₁₀ ∧ (isSInt32 result₁₀) ∧ (result₁₀ = (2 * a₇))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₉_correct : twice₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₉_fn, next₂_fn]) (.cons (.cons .nil next₂_body) twice₉_body) (by simp)

/-- The contract of `swapped`. -/
def swapped₁₃_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (p₁₁_0 : Int) (p₁₁_1 : Int), arg0 = .record [.int p₁₁_0, .int p₁₁_1] ∧ isSInt32 p₁₁_0 ∧ isSInt32 p₁₁_1 ∧ ((0 ≤ p₁₁_1) ∧ (p₁₁_1 ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (p₁₁_0 : Int) (p₁₁_1 : Int) (result₁₄_0 : Int) (result₁₄_1 : Int), arg0 = .record [.int p₁₁_0, .int p₁₁_1] ∧ res = .record [.int result₁₄_0, .int result₁₄_1] ∧ isSInt32 p₁₁_0 ∧ isSInt32 p₁₁_1 ∧ isSInt32 result₁₄_0 ∧ isSInt32 result₁₄_1 ∧ ((result₁₄_0 = p₁₁_1) ∧ (result₁₄_1 = 0))
      | _, _, _, _ => False }

/-- `let swapped p = ...`, with its contract. -/
def swapped₁₃_fn : RecFun where
  name := ⟨13, "swapped"⟩
  recursive := false
  x := ⟨11, "p"⟩
  body := (.letin ⟨12, "q"⟩ (.record [(.field (.var ⟨11, "p"⟩) 1), (.int 0)]) (.var ⟨12, "q"⟩))
  ρ := [(⟨9, "twice"⟩, twice₉_fn.clos), (⟨6, "first"⟩, first₆_val), (⟨2, "next"⟩, next₂_fn.clos)]
  spec := swapped₁₃_spec

/-- The proof obligation of `swapped`. If the proof fails, write one by hand. -/
theorem swapped₁₃_body : swapped₁₃_fn.BodyOk .none [swapped₁₃_fn, twice₉_fn, next₂_fn] := by
  intro p₁₁ μ ⟨p₁₁_0, p₁₁_1, hva, hr0, hr1, hpre⟩
  apply Vc.vc_body [] [⟨11, "p"⟩] [] []
    (fun (result₁₄_v : Value) (μ' : Store) => ∃ (result₁₄_0 : Int) (result₁₄_1 : Int), result₁₄_v = .record [.int result₁₄_0, .int result₁₄_1] ∧ isSInt32 result₁₄_0 ∧ isSInt32 result₁₄_1 ∧ ((result₁₄_0 = p₁₁_1) ∧ (result₁₄_1 = 0)))
    [(⟨13, "swapped"⟩, none), (⟨9, "twice"⟩, none), (⟨2, "next"⟩, none)] [.value, .value, .value] [] [] false
    (.and (.vok (.field 1 (.var ⟨11, "p"⟩))) (.forall_ .val (.vgives (.field 1 (.var ⟨11, "p"⟩)) (.tmp 0)) (.forall_ .val (.vgives (.record (.cons (.tmp 0) (.cons (.int (.lit 0)) .nil))) (.tmp 1)) (.post .init [(.tmp 1)]))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₁₄_0, result₁₄_1, hres, hq0, hq1, h⟩ => .intro p₁₁_0 (.intro p₁₁_1 (.intro result₁₄_0 (.intro result₁₄_1 (⟨hva, hres, hr0, hr1, hq0, hq1, h⟩)))))
  kernel_show (((Outcome.isOk (fieldV p₁₁ 1) = true) ∧ (∀ t0 : Value, ((fieldV p₁₁ 1) = .ok t0) → (∀ t1 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons (Value.int (0 : Int)) Value.nil))))) = .ok t1) → (∃ (result₁₄_0 : Int) (result₁₄_1 : Int), t1 = .record [.int result₁₄_0, .int result₁₄_1] ∧ isSInt32 result₁₄_0 ∧ isSInt32 result₁₄_1 ∧ ((result₁₄_0 = p₁₁_1) ∧ (result₁₄_1 = 0)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `swapped` meets its contract: every call of `swapped` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swapped₁₃_correct : swapped₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swapped₁₃_fn, twice₉_fn, next₂_fn]) (.cons (.cons (.cons .nil next₂_body) twice₉_body) swapped₁₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let small = (((255 mod 256) + 256) mod 256) in (let small = ((((let %r = (small + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) mod 256) + 256) mod 256) in (let t = (twice 4) in (let p = {(next t); 3} in (let s = (swapped p) in (let %r = ((let %r = (p.0 + p.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [swapped₁₃_fn, twice₉_fn, next₂_fn] (.letin ⟨15, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨17, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "small"⟩) (.int 1)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨18, "t"⟩ (.app (.var ⟨9, "twice"⟩) (.int 4)) (.letin ⟨19, "p"⟩ (.record [(.app (.var ⟨2, "next"⟩) (.var ⟨18, "t"⟩)), (.int 3)]) (.letin ⟨20, "s"⟩ (.app (.var ⟨13, "swapped"⟩) (.var ⟨19, "p"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨19, "p"⟩) 0) (.field (.var ⟨19, "p"⟩) 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨20, "s"⟩) 0)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (fun _ _ => True) [(⟨13, "swapped"⟩, swapped₁₃_fn.clos), (⟨9, "twice"⟩, twice₉_fn.clos), (⟨6, "first"⟩, first₆_val), (⟨2, "next"⟩, next₂_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] [] [] (fun _ => True) [(⟨13, "swapped"⟩, some 1), (⟨9, "twice"⟩, some 1), (⟨2, "next"⟩, some 1)] [.value, .int, .int] [] []
    (.forall_ .int (.eq (.tmp 0) (.lit 255)) (.forall_ .int (.eq (.tmp 1) (.add (.tmp 0) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 1)) (.le (.tmp 1) (.lit 2147483647))) (.forall_ .int (.eq (.tmp 2) (.mod (.add (.mod (.tmp 1) (.lit 256)) (.lit 256)) (.lit 256))) (.and (.pre 1 [(.int (.lit 4))] .init) (.forall_ .int .tt (.forall_ .store (.postOf 1 [(.int (.lit 4))] .init (.int (.tmp 3)) (.tmp 4)) (.forall_ .int (.eq (.tmp 5) (.tmp 3)) (.and (.pre 2 [(.int (.tmp 5))] (.tmp 4)) (.forall_ .int .tt (.forall_ .store (.postOf 2 [(.int (.tmp 5))] (.tmp 4) (.int (.tmp 6)) (.tmp 7)) (.forall_ .val (.vgives (.record (.cons (.int (.tmp 6)) (.cons (.int (.lit 3)) .nil))) (.tmp 8)) (.and (.pre 0 [(.tmp 8)] (.tmp 7)) (.forall_ .val .tt (.forall_ .store (.postOf 0 [(.tmp 8)] (.tmp 7) (.tmp 9) (.tmp 10)) (.and (.vok (.field 0 (.tmp 8))) (.forall_ .val (.vgives (.field 0 (.tmp 8)) (.tmp 11)) (.and (.vok (.field 1 (.tmp 8))) (.forall_ .val (.vgives (.field 1 (.tmp 8)) (.tmp 12)) (.and (.isInt (.tmp 11)) (.forall_ .int (.veq (.tmp 11) (.int (.tmp 13))) (.and (.isInt (.tmp 12)) (.forall_ .int (.veq (.tmp 12) (.int (.tmp 14))) (.forall_ .int (.eq (.tmp 15) (.add (.tmp 13) (.tmp 14))) (.and (.and (.le (.lit (-2147483648)) (.tmp 15)) (.le (.tmp 15) (.lit 2147483647))) (.and (.vok (.field 0 (.tmp 9))) (.forall_ .val (.vgives (.field 0 (.tmp 9)) (.tmp 16)) (.and (.isInt (.tmp 16)) (.forall_ .int (.veq (.tmp 16) (.int (.tmp 17))) (.forall_ .int (.eq (.tmp 18) (.add (.tmp 15) (.tmp 17))) (.and (.and (.le (.lit (-2147483648)) (.tmp 18)) (.le (.tmp 18) (.lit 2147483647))) (.post (.tmp 10) []))))))))))))))))))))))))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, twice₉_gives, next₂_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show (∀ t0 : Int, (t0 = (255 : Int)) → (∀ t1 : Int, (t1 = (t0 + (1 : Int))) → ((((-2147483648 : Int) ≤ t1) ∧ (t1 ≤ (2147483647 : Int))) ∧ (∀ t2 : Int, (t2 = (Int.tmod ((Int.tmod t1 (256 : Int)) + (256 : Int)) (256 : Int))) → ((twice₉_spec.pre [(Value.int (4 : Int))] (μ)) ∧ (∀ t3 : Int, True → (∀ t4 : Store, (twice₉_spec.post [(Value.int (4 : Int))] (μ) (Value.int t3) (t4)) → (∀ t5 : Int, (t5 = t3) → ((next₂_spec.pre [(Value.int t5)] (t4)) ∧ (∀ t6 : Int, True → (∀ t7 : Store, (next₂_spec.post [(Value.int t5)] (t4) (Value.int t6) (t7)) → (∀ t8 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int t6) (Value.cons (Value.int (3 : Int)) Value.nil))))) = .ok t8) → ((swapped₁₃_spec.pre [t8] (t7)) ∧ (∀ t9 : Value, True → (∀ t10 : Store, (swapped₁₃_spec.post [t8] (t7) t9 (t10)) → ((Outcome.isOk (fieldV t8 0) = true) ∧ (∀ t11 : Value, ((fieldV t8 0) = .ok t11) → ((Outcome.isOk (fieldV t8 1) = true) ∧ (∀ t12 : Value, ((fieldV t8 1) = .ok t12) → ((Value.isInt t11 = true) ∧ (∀ t13 : Int, (t11 = (Value.int t13)) → ((Value.isInt t12 = true) ∧ (∀ t14 : Int, (t12 = (Value.int t14)) → (∀ t15 : Int, (t15 = (t13 + t14)) → ((((-2147483648 : Int) ≤ t15) ∧ (t15 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (fieldV t9 0) = true) ∧ (∀ t16 : Value, ((fieldV t9 0) = .ok t16) → ((Value.isInt t16 = true) ∧ (∀ t17 : Int, (t16 = (Value.int t17)) → (∀ t18 : Int, (t18 = (t15 + t17)) → ((((-2147483648 : Int) ≤ t18) ∧ (t18 ≤ (2147483647 : Int))) ∧ True)))))))))))))))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, swapped₁₃_spec, twice₉_spec, next₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let small = (((255 mod 256) + 256) mod 256) in (let small = ((((let %r = (small + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) mod 256) + 256) mod 256) in (let t = (twice 4) in (let p = {(next t); 3} in (let s = (swapped p) in (let %r = ((let %r = (p.0 + p.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨15, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨17, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "small"⟩) (.int 1)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨18, "t"⟩ (.app (.var ⟨9, "twice"⟩) (.int 4)) (.letin ⟨19, "p"⟩ (.record [(.app (.var ⟨2, "next"⟩) (.var ⟨18, "t"⟩)), (.int 3)]) (.letin ⟨20, "s"⟩ (.app (.var ⟨13, "swapped"⟩) (.var ⟨19, "p"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨19, "p"⟩) 0) (.field (.var ⟨19, "p"⟩) 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨20, "s"⟩) 0)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (fun _ _ => True) [(⟨13, "swapped"⟩, swapped₁₃_fn.clos), (⟨9, "twice"⟩, twice₉_fn.clos), (⟨6, "first"⟩, first₆_val), (⟨2, "next"⟩, next₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [swapped₁₃_fn, twice₉_fn, next₂_fn]) (.cons (.cons (.cons .nil next₂_body) twice₉_body) swapped₁₃_body) (top1_wp μ)
