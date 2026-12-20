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
  apply Vc.vc_body [⟨0, "a"⟩] [] []
    (fun result₃ : Int => (isSInt32 result₃) ∧ (result₃ = (a₀ + 1)))
    [(⟨2, "next"⟩, none)] [none] [] []
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨0, "a"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.app 0 [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro a₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (a₀ + (1 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ ((isSInt32 t0) ∧ (t0 = (a₀ + 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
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
  apply Vc.vc_body [⟨7, "a"⟩] [] []
    (fun result₁₀ : Int => (isSInt32 result₁₀) ∧ (result₁₀ = (2 * a₇)))
    [(⟨9, "twice"⟩, none), (⟨2, "next"⟩, none)] [none, none] [] []
    (.forallInt (.eq (.tmp 0) (.mul (.lit 2) (.var ⟨7, "a"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.app 0 [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro a₇ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = ((2 : Int) * a₇)) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ ((isSInt32 t0) ∧ (t0 = (2 * a₇))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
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
  intro p₁₁ μ ⟨p₁₁_0, p₁₁_1, hva, hr0, hr1, hpre⟩
  apply Vc.vc_body_val [] [⟨11, "p"⟩] []
    (fun (result₁₄ : Value) => ∃ (result₁₄_0 : Int) (result₁₄_1 : Int), result₁₄ = .record [.int result₁₄_0, .int result₁₄_1] ∧ isSInt32 result₁₄_0 ∧ isSInt32 result₁₄_1 ∧ ((result₁₄_0 = p₁₁_1) ∧ (result₁₄_1 = 0)))
    [(⟨13, "swapped"⟩, none), (⟨9, "twice"⟩, none), (⟨2, "next"⟩, none)] [none, none, none] [] []
    (.and (.vok (.field 1 (.var ⟨11, "p"⟩))) (.forallVal (.vgives (.field 1 (.var ⟨11, "p"⟩)) (.tmp 0)) (.forallVal (.vgives (.record (.cons (.tmp 0) (.cons (.int (.lit 0)) .nil))) (.tmp 1)) (.app 0 [(.tmp 1)]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun _ _ ⟨result₁₄_0, result₁₄_1, hres, hq0, hq1, h⟩ => .intro p₁₁_0 (.intro p₁₁_1 (.intro result₁₄_0 (.intro result₁₄_1 (⟨hva, hres, hr0, hr1, hq0, hq1, h⟩)))))
  kernel_show (((Outcome.isOk (fieldV p₁₁ 1) = true) ∧ (∀ t0 : Value, ((fieldV p₁₁ 1) = .ok t0) → (∀ t1 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons t0 (Value.cons (Value.int (0 : Int)) Value.nil))))) = .ok t1) → (∃ (result₁₄_0 : Int) (result₁₄_1 : Int), t1 = .record [.int result₁₄_0, .int result₁₄_1] ∧ isSInt32 result₁₄_0 ∧ isSInt32 result₁₄_1 ∧ ((result₁₄_0 = p₁₁_1) ∧ (result₁₄_1 = 0)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre hr0 hr1 ⊢
  all_goals split_omega

/-- `swapped` meets its contract: every call of `swapped` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem swapped₁₃_correct : swapped₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [swapped₁₃_fn, twice₉_fn, next₂_fn]) (.cons (.cons (.cons .nil next₂_body) twice₉_body) swapped₁₃_body) (by simp)

/-- The contract of `swapped` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def swapped₁₃_ispec : Vc.IntSpec where
  pre := fun
    | [p₁₁] => ∃ (p₁₁_0 : Int) (p₁₁_1 : Int), p₁₁ = .record [.int p₁₁_0, .int p₁₁_1] ∧ isSInt32 p₁₁_0 ∧ isSInt32 p₁₁_1 ∧ ((0 ≤ p₁₁_1) ∧ (p₁₁_1 ≤ 100))
    | _ => False
  post := fun
    | [p₁₁, result₁₄] => ∃ (p₁₁_0 : Int) (p₁₁_1 : Int) (result₁₄_0 : Int) (result₁₄_1 : Int), p₁₁ = .record [.int p₁₁_0, .int p₁₁_1] ∧ result₁₄ = .record [.int result₁₄_0, .int result₁₄_1] ∧ isSInt32 p₁₁_0 ∧ isSInt32 p₁₁_1 ∧ isSInt32 result₁₄_0 ∧ isSInt32 result₁₄_1 ∧ ((result₁₄_0 = p₁₁_1) ∧ (result₁₄_1 = 0))
    | _ => False
  res := .value

/-- `swapped₁₃_ispec` says what the contract of `swapped` says. -/
theorem swapped₁₃_link : swapped₁₃_ispec.Link swapped₁₃_fn.spec := by
  constructor
  · intro vs _ h
    simp only [swapped₁₃_ispec] at h
    split at h
    · obtain ⟨_, _, hr0, h⟩ := h
      exact ⟨_, _, hr0, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [swapped₁₃_ispec] at hp
    split at hp
    · obtain ⟨_, _, _, _, h0, hv, h⟩ := h
      exact ⟨_, _, _, _, h0, hv, h⟩
    · exact hp.elim

/-- The contract of `twice` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def twice₉_ispec : Vc.IntSpec where
  pre := fun
    | [.int a₇] => (isSInt32 a₇) ∧ (((0 - 1000) < a₇) ∧ (a₇ < 1000))
    | _ => False
  post := fun
    | [.int a₇, .int result₁₀] => (isSInt32 result₁₀) ∧ (result₁₀ = (2 * a₇))
    | _ => False

/-- `twice₉_ispec` says what the contract of `twice` says. -/
theorem twice₉_link : twice₉_ispec.Link twice₉_fn.spec := by
  constructor
  · intro vs _ h
    simp only [twice₉_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [twice₉_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `next` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def next₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int a₀] => (isSInt32 a₀) ∧ (a₀ < 100)
    | _ => False
  post := fun
    | [.int a₀, .int result₃] => (isSInt32 result₃) ∧ (result₃ = (a₀ + 1))
    | _ => False

/-- `next₂_ispec` says what the contract of `next` says. -/
theorem next₂_link : next₂_ispec.Link next₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [next₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [next₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let small = (((255 mod 256) + 256) mod 256) in (let small = ((((let %r = (small + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) mod 256) + 256) mod 256) in (let t = (twice 4) in (let p = {(next t); 3} in (let s = (swapped p) in (let %r = ((let %r = (p.0 + p.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [swapped₁₃_fn, twice₉_fn, next₂_fn] (.letin ⟨15, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨17, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "small"⟩) (.int 1)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨18, "t"⟩ (.app (.var ⟨9, "twice"⟩) (.int 4)) (.letin ⟨19, "p"⟩ (.record [(.app (.var ⟨2, "next"⟩) (.var ⟨18, "t"⟩)), (.int 3)]) (.letin ⟨20, "s"⟩ (.app (.var ⟨13, "swapped"⟩) (.var ⟨19, "p"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨19, "p"⟩) 0) (.field (.var ⟨19, "p"⟩) 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨20, "s"⟩) 0)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (fun _ _ => True) [(⟨13, "swapped"⟩, swapped₁₃_fn.clos), (⟨9, "twice"⟩, twice₉_fn.clos), (⟨6, "first"⟩, first₆_val), (⟨2, "next"⟩, next₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨13, "swapped"⟩, some 1), (⟨9, "twice"⟩, some 1), (⟨2, "next"⟩, some 1)] [some swapped₁₃_ispec, some twice₉_ispec, some next₂_ispec]
    (.forallInt (.eq (.tmp 0) (.lit 255)) (.forallInt (.eq (.tmp 1) (.add (.tmp 0) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 1)) (.le (.tmp 1) (.lit 2147483647))) (.forallInt (.eq (.tmp 2) (.mod (.add (.mod (.tmp 1) (.lit 256)) (.lit 256)) (.lit 256))) (.and (.app 3 [(.int (.lit 4))]) (.forallInt (.app 4 [(.int (.lit 4)), (.int (.tmp 3))]) (.forallInt (.eq (.tmp 4) (.tmp 3)) (.and (.app 5 [(.int (.tmp 4))]) (.forallInt (.app 6 [(.int (.tmp 4)), (.int (.tmp 5))]) (.forallVal (.vgives (.record (.cons (.int (.tmp 5)) (.cons (.int (.lit 3)) .nil))) (.tmp 6)) (.and (.app 1 [(.tmp 6)]) (.forallVal (.app 2 [(.tmp 6), (.tmp 7)]) (.and (.vok (.field 0 (.tmp 6))) (.forallVal (.vgives (.field 0 (.tmp 6)) (.tmp 8)) (.and (.vok (.field 1 (.tmp 6))) (.forallVal (.vgives (.field 1 (.tmp 6)) (.tmp 9)) (.and (.isInt (.tmp 8)) (.forallInt (.veq (.tmp 8) (.int (.tmp 10))) (.and (.isInt (.tmp 9)) (.forallInt (.veq (.tmp 9) (.int (.tmp 11))) (.forallInt (.eq (.tmp 12) (.add (.tmp 10) (.tmp 11))) (.and (.and (.le (.lit (-2147483648)) (.tmp 12)) (.le (.tmp 12) (.lit 2147483647))) (.and (.vok (.field 0 (.tmp 7))) (.forallVal (.vgives (.field 0 (.tmp 7)) (.tmp 13)) (.and (.isInt (.tmp 13)) (.forallInt (.veq (.tmp 13) (.int (.tmp 14))) (.forallInt (.eq (.tmp 15) (.add (.tmp 12) (.tmp 14))) (.and (.le (.lit (-2147483648)) (.tmp 15)) (.le (.tmp 15) (.lit 2147483647))))))))))))))))))))))))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨swapped₁₃_link, twice₉_link, next₂_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (∀ t0 : Int, (t0 = (255 : Int)) → (∀ t1 : Int, (t1 = (t0 + (1 : Int))) → ((((-2147483648 : Int) ≤ t1) ∧ (t1 ≤ (2147483647 : Int))) ∧ (∀ t2 : Int, (t2 = (Int.tmod ((Int.tmod t1 (256 : Int)) + (256 : Int)) (256 : Int))) → (((isSInt32 (4 : Int)) ∧ (((0 - 1000) < (4 : Int)) ∧ ((4 : Int) < 1000))) ∧ (∀ t3 : Int, ((isSInt32 t3) ∧ (t3 = (2 * (4 : Int)))) → (∀ t4 : Int, (t4 = t3) → (((isSInt32 t4) ∧ (t4 < 100)) ∧ (∀ t5 : Int, ((isSInt32 t5) ∧ (t5 = (t4 + 1))) → (∀ t6 : Value, ((Outcome.ok (Value.record (Value.elems (Value.cons (Value.int t5) (Value.cons (Value.int (3 : Int)) Value.nil))))) = .ok t6) → ((∃ (p₁₁_0 : Int) (p₁₁_1 : Int), t6 = .record [.int p₁₁_0, .int p₁₁_1] ∧ isSInt32 p₁₁_0 ∧ isSInt32 p₁₁_1 ∧ ((0 ≤ p₁₁_1) ∧ (p₁₁_1 ≤ 100))) ∧ (∀ t7 : Value, (∃ (p₁₁_0 : Int) (p₁₁_1 : Int) (result₁₄_0 : Int) (result₁₄_1 : Int), t6 = .record [.int p₁₁_0, .int p₁₁_1] ∧ t7 = .record [.int result₁₄_0, .int result₁₄_1] ∧ isSInt32 p₁₁_0 ∧ isSInt32 p₁₁_1 ∧ isSInt32 result₁₄_0 ∧ isSInt32 result₁₄_1 ∧ ((result₁₄_0 = p₁₁_1) ∧ (result₁₄_1 = 0))) → ((Outcome.isOk (fieldV t6 0) = true) ∧ (∀ t8 : Value, ((fieldV t6 0) = .ok t8) → ((Outcome.isOk (fieldV t6 1) = true) ∧ (∀ t9 : Value, ((fieldV t6 1) = .ok t9) → ((Value.isInt t8 = true) ∧ (∀ t10 : Int, (t8 = (Value.int t10)) → ((Value.isInt t9 = true) ∧ (∀ t11 : Int, (t9 = (Value.int t11)) → (∀ t12 : Int, (t12 = (t10 + t11)) → ((((-2147483648 : Int) ≤ t12) ∧ (t12 ≤ (2147483647 : Int))) ∧ ((Outcome.isOk (fieldV t7 0) = true) ∧ (∀ t13 : Value, ((fieldV t7 0) = .ok t13) → ((Value.isInt t13 = true) ∧ (∀ t14 : Int, (t13 = (Value.int t14)) → (∀ t15 : Int, (t15 = (t12 + t14)) → (((-2147483648 : Int) ≤ t15) ∧ (t15 ≤ (2147483647 : Int))))))))))))))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let small = (((255 mod 256) + 256) mod 256) in (let small = ((((let %r = (small + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) mod 256) + 256) mod 256) in (let t = (twice 4) in (let p = {(next t); 3} in (let s = (swapped p) in (let %r = ((let %r = (p.0 + p.1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s.0) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨15, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨17, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "small"⟩) (.int 1)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨18, "t"⟩ (.app (.var ⟨9, "twice"⟩) (.int 4)) (.letin ⟨19, "p"⟩ (.record [(.app (.var ⟨2, "next"⟩) (.var ⟨18, "t"⟩)), (.int 3)]) (.letin ⟨20, "s"⟩ (.app (.var ⟨13, "swapped"⟩) (.var ⟨19, "p"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨19, "p"⟩) 0) (.field (.var ⟨19, "p"⟩) 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.field (.var ⟨20, "s"⟩) 0)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (fun _ _ => True) [(⟨13, "swapped"⟩, swapped₁₃_fn.clos), (⟨9, "twice"⟩, twice₉_fn.clos), (⟨6, "first"⟩, first₆_val), (⟨2, "next"⟩, next₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [swapped₁₃_fn, twice₉_fn, next₂_fn]) (.cons (.cons (.cons .nil next₂_body) twice₉_body) swapped₁₃_body) (top1_wp μ)
