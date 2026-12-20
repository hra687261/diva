import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let abs x = ...`, without a contract: it gets the empty contract. Its proof
    says that `abs` doesn't fail on integers. -/
def abs₂_fn : RecFun where
  name := ⟨2, "abs"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨0, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (result : Int), arg0 = .int x₀ ∧ res = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The proof obligation of `abs`. If the proof fails, write one by hand. -/
theorem abs₂_body : abs₂_fn.BodyOk .none [abs₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun result : Int => ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903))
    [(⟨2, "abs"⟩, none)] [none] [] []
    (.forallInt (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.eq (.tmp 0) (.sub (.lit 0) (.var ⟨0, "x"⟩)))) (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903)))) (.forallInt (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.eq (.tmp 1) (.tmp 0))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.eq (.tmp 1) (.var ⟨0, "x"⟩)))) (.app 0 [(.int (.tmp 1))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, ((x₀ < (0 : Int)) → (t0 = ((0 : Int) - x₀))) → (((x₀ < (0 : Int)) → (((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int)))) ∧ (∀ t1 : Int, (((x₀ < (0 : Int)) → (t1 = t0)) ∧ ((¬ (x₀ < (0 : Int))) → (t1 = x₀))) → (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `abs` meets its contract: every call of `abs` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem abs₂_correct : abs₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [abs₂_fn]) (.cons .nil abs₂_body) (by simp)

/-- `let dist a b = ...`, with its contract. -/
def dist₆_fn : RecFun where
  name := ⟨6, "dist"⟩
  recursive := false
  x := ⟨3, "a"⟩
  rest := [⟨4, "b"⟩]
  body := (.app (.var ⟨2, "abs"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨3, "a"⟩) (.var ⟨4, "b"⟩)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨2, "abs"⟩, abs₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₃ : Int) (b₄ : Int), arg0 = .int a₃ ∧ arg1 = .int b₄ ∧ ((-4611686018427387904) ≤ a₃) ∧ (a₃ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₄) ∧ (b₄ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₃) ∧ ((a₃ ≤ 1000) ∧ (((0 - 1000) ≤ b₄) ∧ (b₄ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₃ : Int) (b₄ : Int) (r₇ : Int), arg0 = .int a₃ ∧ arg1 = .int b₄ ∧ res = .int r₇ ∧ ((-4611686018427387904) ≤ r₇) ∧ (r₇ ≤ 4611686018427387903) ∧ ((r₇ ≥ 0) ∧ ((r₇ = (a₃ - b₄)) ∨ (r₇ = (b₄ - a₃))))
      | _, _, _, _ => False }

/-- The contract of `abs` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def abs₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903)
    | _ => False
  post := fun
    | [.int x₀, .int result] => ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
    | _ => False

/-- `abs₂_ispec` says what the contract of `abs` says. -/
theorem abs₂_link : abs₂_ispec.Link abs₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [abs₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [abs₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `dist`. If the proof fails, write one by hand. -/
theorem dist₆_body : dist₆_fn.BodyOk .none [dist₆_fn, abs₂_fn] := by
  intro va0 va1 μ ⟨a₃, b₄, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [⟨3, "a"⟩, ⟨4, "b"⟩] [] []
    (fun r₇ : Int => ((-4611686018427387904) ≤ r₇) ∧ (r₇ ≤ 4611686018427387903) ∧ ((r₇ ≥ 0) ∧ ((r₇ = (a₃ - b₄)) ∨ (r₇ = (b₄ - a₃)))))
    [(⟨6, "dist"⟩, none), (⟨2, "abs"⟩, some 1)] [none, some abs₂_ispec] [] []
    (.forallInt (.eq (.tmp 0) (.sub (.var ⟨3, "a"⟩) (.var ⟨4, "b"⟩))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.and (.app 3 [(.int (.tmp 0))]) (.forallInt (.app 4 [(.int (.tmp 0)), (.int (.tmp 1))]) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, abs₂_link, trivial⟩) trivial
    (fun r _ h => .intro a₃ (.intro b₄ (.intro r (⟨rfl, rfl, rfl, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = (a₃ - b₄)) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ ((((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903)) ∧ (∀ t1 : Int, (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903)) → (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903) ∧ ((t1 ≥ 0) ∧ ((t1 = (a₃ - b₄)) ∨ (t1 = (b₄ - a₃))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist₆_correct : dist₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist₆_fn, abs₂_fn]) (.cons (.cons .nil abs₂_body) dist₆_body) (by simp)

/-- `let close a b d = ...`, with its contract. -/
def close₁₁_fn : RecFun where
  name := ⟨11, "close"⟩
  recursive := false
  x := ⟨8, "a"⟩
  rest := [⟨9, "b"⟩, ⟨10, "d"⟩]
  body := (.assert (.bool false))
  ρ := [(⟨6, "dist"⟩, dist₆_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (a₈ : Int) (b₉ : Int) (d₁₀ : Int), arg0 = .int a₈ ∧ arg1 = .int b₉ ∧ arg2 = .int d₁₀ ∧ (((0 - 1000) ≤ a₈) ∧ ((a₈ ≤ 1000) ∧ (((0 - 1000) ≤ b₉) ∧ (b₉ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (a₈ : Int) (b₉ : Int) (d₁₀ : Int) (r₁₂ : Bool), arg0 = .int a₈ ∧ arg1 = .int b₉ ∧ arg2 = .int d₁₀ ∧ res = .bool r₁₂ ∧ ((r₁₂ = true) ↔ (((a₈ - b₉) ≤ d₁₀) ∧ ((b₉ - a₈) ≤ d₁₀)))
      | _, _, _, _ => False }

/-- The proof obligation of `close`. If the proof fails, write one by hand. -/
theorem close₁₁_body : close₁₁_fn.BodyOk .none [close₁₁_fn, dist₆_fn, abs₂_fn] := by
  intro va0 va1 va2 μ ⟨a₈, b₉, d₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body_bool [⟨8, "a"⟩, ⟨9, "b"⟩, ⟨10, "d"⟩] [] []
    (fun r₁₂ : Bool => ((r₁₂ = true) ↔ (((a₈ - b₉) ≤ d₁₀) ∧ ((b₉ - a₈) ≤ d₁₀))))
    [(⟨11, "close"⟩, none), (⟨6, "dist"⟩, none), (⟨2, "abs"⟩, none)] [none, none, none] [] []
    .ff
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro a₈ (.intro b₉ (.intro d₁₀ (.intro r (⟨rfl, rfl, rfl, rfl, h⟩)))))
  kernel_show (False)
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hpre ⊢
  all_goals split_omega

/-- `close` meets its contract: every call of `close` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem close₁₁_correct : close₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [close₁₁_fn, dist₆_fn, abs₂_fn]) (.cons (.cons (.cons .nil abs₂_body) dist₆_body) close₁₁_body) (by simp)

/-- The contract of `close` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def close₁₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int a₈, .int b₉, .int d₁₀] => (((0 - 1000) ≤ a₈) ∧ ((a₈ ≤ 1000) ∧ (((0 - 1000) ≤ b₉) ∧ (b₉ ≤ 1000))))
    | _ => False
  post := fun
    | [.int a₈, .int b₉, .int d₁₀, .bool r₁₂] => ((r₁₂ = true) ↔ (((a₈ - b₉) ≤ d₁₀) ∧ ((b₉ - a₈) ≤ d₁₀)))
    | _ => False
  res := .bool

/-- `close₁₁_ispec` says what the contract of `close` says. -/
theorem close₁₁_link : close₁₁_ispec.Link close₁₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [close₁₁_ispec] at h
    split at h
    · exact ⟨_, _, _, rfl, rfl, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [close₁₁_ispec] at hp
    split at hp
    · obtain ⟨_, _, _, r, h0, h1, h2, hv, h⟩ := h
      cases h0
      cases h1
      cases h2
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [close₁₁_fn, dist₆_fn, abs₂_fn] (.letin ⟨13, "_"⟩ (.ite (.app (.app (.app (.var ⟨11, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨11, "close"⟩, close₁₁_fn.clos), (⟨6, "dist"⟩, dist₆_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨11, "close"⟩, some 3), (⟨6, "dist"⟩, none), (⟨2, "abs"⟩, none)] [some close₁₁_ispec, none, none]
    (.app 1 [(.int (.lit 3)), (.int (.lit 5)), (.int (.lit 2))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨close₁₁_link, trivial, trivial, trivial⟩) (fun _ _ => trivial)
  kernel_show ((((0 - 1000) ≤ (3 : Int)) ∧ (((3 : Int) ≤ 1000) ∧ (((0 - 1000) ≤ (5 : Int)) ∧ ((5 : Int) ≤ 1000)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, decide_eq_true_eq]
  all_goals split_omega

/-- The top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨13, "_"⟩ (.ite (.app (.app (.app (.var ⟨11, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨11, "close"⟩, close₁₁_fn.clos), (⟨6, "dist"⟩, dist₆_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [close₁₁_fn, dist₆_fn, abs₂_fn]) (.cons (.cons (.cons .nil abs₂_body) dist₆_body) close₁₁_body) (top1_wp μ)
