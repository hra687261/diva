import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let abs x = ...`, with its contract. -/
def abs₂_fn : RecFun where
  name := ⟨2, "abs"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.int 0)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨0, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ (x₀ > (0 - 10000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₃ : Int), arg0 = .int x₀ ∧ res = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ ((r₃ ≥ 0) ∧ ((r₃ = x₀) ∨ (r₃ = (0 - x₀))))
      | _, _, _, _ => False }

/-- The proof obligation of `abs`. If the proof fails, write one by hand. -/
theorem abs₂_body : abs₂_fn.BodyOk .none [abs₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun r₃ : Int => ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ ((r₃ ≥ 0) ∧ ((r₃ = x₀) ∨ (r₃ = (0 - x₀)))))
    [(⟨2, "abs"⟩, none)] [none] [] []
    (.forallInt (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.eq (.tmp 0) (.sub (.lit 0) (.var ⟨0, "x"⟩)))) (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903)))) (.forallInt (.and (.imp (.lt (.var ⟨0, "x"⟩) (.lit 0)) (.eq (.tmp 1) (.tmp 0))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.lit 0))) (.eq (.tmp 1) (.var ⟨0, "x"⟩)))) (.app 0 [(.int (.tmp 1))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, ((x₀ < (0 : Int)) → (t0 = ((0 : Int) - x₀))) → (((x₀ < (0 : Int)) → (((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int)))) ∧ (∀ t1 : Int, (((x₀ < (0 : Int)) → (t1 = t0)) ∧ ((¬ (x₀ < (0 : Int))) → (t1 = x₀))) → (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903) ∧ ((t1 ≥ 0) ∧ ((t1 = x₀) ∨ (t1 = (0 - x₀)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `abs` meets its contract: every call of `abs` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem abs₂_correct : abs₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [abs₂_fn]) (.cons .nil abs₂_body) (by simp)

/-- `let dist a b = ...`, with its contract. -/
def dist₇_fn : RecFun where
  name := ⟨7, "dist"⟩
  recursive := false
  x := ⟨4, "a"⟩
  rest := [⟨5, "b"⟩]
  body := (.app (.var ⟨2, "abs"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨2, "abs"⟩, abs₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₄ : Int) (b₅ : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ ((-4611686018427387904) ≤ a₄) ∧ (a₄ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₅) ∧ (b₅ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₄) ∧ ((a₄ ≤ 1000) ∧ (((0 - 1000) ≤ b₅) ∧ (b₅ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₄ : Int) (b₅ : Int) (r₈ : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ res = .int r₈ ∧ ((-4611686018427387904) ≤ r₈) ∧ (r₈ ≤ 4611686018427387903) ∧ ((r₈ ≥ 0) ∧ ((r₈ = (a₄ - b₅)) ∨ (r₈ = (b₅ - a₄))))
      | _, _, _, _ => False }

/-- The contract of `abs` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def abs₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ (x₀ > (0 - 10000))
    | _ => False
  post := fun
    | [.int x₀, .int r₃] => ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ ((r₃ ≥ 0) ∧ ((r₃ = x₀) ∨ (r₃ = (0 - x₀))))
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
theorem dist₇_body : dist₇_fn.BodyOk .none [dist₇_fn, abs₂_fn] := by
  intro va0 va1 μ ⟨a₄, b₅, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [⟨4, "a"⟩, ⟨5, "b"⟩] [] []
    (fun r₈ : Int => ((-4611686018427387904) ≤ r₈) ∧ (r₈ ≤ 4611686018427387903) ∧ ((r₈ ≥ 0) ∧ ((r₈ = (a₄ - b₅)) ∨ (r₈ = (b₅ - a₄)))))
    [(⟨7, "dist"⟩, none), (⟨2, "abs"⟩, some 1)] [none, some abs₂_ispec] [] []
    (.forallInt (.eq (.tmp 0) (.sub (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.and (.app 3 [(.int (.tmp 0))]) (.forallInt (.app 4 [(.int (.tmp 0)), (.int (.tmp 1))]) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, abs₂_link, trivial⟩) trivial
    (fun r _ h => .intro a₄ (.intro b₅ (.intro r (⟨rfl, rfl, rfl, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = (a₄ - b₅)) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ ((((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 > (0 - 10000))) ∧ (∀ t1 : Int, (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903) ∧ ((t1 ≥ 0) ∧ ((t1 = t0) ∨ (t1 = (0 - t0))))) → (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903) ∧ ((t1 ≥ 0) ∧ ((t1 = (a₄ - b₅)) ∨ (t1 = (b₅ - a₄))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `dist` meets its contract: every call of `dist` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dist₇_correct : dist₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dist₇_fn, abs₂_fn]) (.cons (.cons .nil abs₂_body) dist₇_body) (by simp)

/-- `let close a b d = ...`, with its contract. -/
def close₁₂_fn : RecFun where
  name := ⟨12, "close"⟩
  recursive := false
  x := ⟨9, "a"⟩
  rest := [⟨10, "b"⟩, ⟨11, "d"⟩]
  body := (.binop .le (.app (.app (.var ⟨7, "dist"⟩) (.var ⟨9, "a"⟩)) (.var ⟨10, "b"⟩)) (.var ⟨11, "d"⟩))
  ρ := [(⟨7, "dist"⟩, dist₇_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (a₉ : Int) (b₁₀ : Int) (d₁₁ : Int), arg0 = .int a₉ ∧ arg1 = .int b₁₀ ∧ arg2 = .int d₁₁ ∧ ((-4611686018427387904) ≤ a₉) ∧ (a₉ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₁₀) ∧ (b₁₀ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ d₁₁) ∧ (d₁₁ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₉) ∧ ((a₉ ≤ 1000) ∧ (((0 - 1000) ≤ b₁₀) ∧ (b₁₀ ≤ 1000))))
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (a₉ : Int) (b₁₀ : Int) (d₁₁ : Int) (r₁₃ : Bool), arg0 = .int a₉ ∧ arg1 = .int b₁₀ ∧ arg2 = .int d₁₁ ∧ res = .bool r₁₃ ∧ ((r₁₃ = true) ↔ (((a₉ - b₁₀) ≤ d₁₁) ∧ ((b₁₀ - a₉) ≤ d₁₁)))
      | _, _, _, _ => False }

/-- The contract of `dist` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def dist₇_ispec : Vc.IntSpec where
  pre := fun
    | [.int a₄, .int b₅] => ((-4611686018427387904) ≤ a₄) ∧ (a₄ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₅) ∧ (b₅ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₄) ∧ ((a₄ ≤ 1000) ∧ (((0 - 1000) ≤ b₅) ∧ (b₅ ≤ 1000))))
    | _ => False
  post := fun
    | [.int a₄, .int b₅, .int r₈] => ((-4611686018427387904) ≤ r₈) ∧ (r₈ ≤ 4611686018427387903) ∧ ((r₈ ≥ 0) ∧ ((r₈ = (a₄ - b₅)) ∨ (r₈ = (b₅ - a₄))))
    | _ => False

/-- `dist₇_ispec` says what the contract of `dist` says. -/
theorem dist₇_link : dist₇_ispec.Link dist₇_fn.spec := by
  constructor
  · intro vs _ h
    simp only [dist₇_ispec] at h
    split at h
    · exact ⟨_, _, rfl, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [dist₇_ispec] at hp
    split at hp
    · obtain ⟨_, _, r, h0, h1, hv, h⟩ := h
      cases h0
      cases h1
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `close`. If the proof fails, write one by hand. -/
theorem close₁₂_body : close₁₂_fn.BodyOk .none [close₁₂_fn, dist₇_fn, abs₂_fn] := by
  intro va0 va1 va2 μ ⟨a₉, b₁₀, d₁₁, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body_bool [⟨9, "a"⟩, ⟨10, "b"⟩, ⟨11, "d"⟩] [] []
    (fun r₁₃ : Bool => ((r₁₃ = true) ↔ (((a₉ - b₁₀) ≤ d₁₁) ∧ ((b₁₀ - a₉) ≤ d₁₁))))
    [(⟨12, "close"⟩, none), (⟨7, "dist"⟩, some 2), (⟨2, "abs"⟩, none)] [none, some dist₇_ispec, none] [] []
    (.and (.app 3 [(.int (.var ⟨9, "a"⟩)), (.int (.var ⟨10, "b"⟩))]) (.forallInt (.app 4 [(.int (.var ⟨9, "a"⟩)), (.int (.var ⟨10, "b"⟩)), (.int (.tmp 0))]) (.and (.imp (.le (.tmp 0) (.var ⟨11, "d"⟩)) (.app 0 [(.int (.lit 1))])) (.imp (.not (.le (.tmp 0) (.var ⟨11, "d"⟩))) (.app 0 [(.int (.lit 0))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨trivial, dist₇_link, trivial, trivial⟩) trivial
    (fun r _ h => .intro a₉ (.intro b₁₀ (.intro d₁₁ (.intro r (⟨rfl, rfl, rfl, rfl, h⟩)))))
  kernel_show (((((-4611686018427387904) ≤ a₉) ∧ (a₉ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₁₀) ∧ (b₁₀ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₉) ∧ ((a₉ ≤ 1000) ∧ (((0 - 1000) ≤ b₁₀) ∧ (b₁₀ ≤ 1000))))) ∧ (∀ t0 : Int, (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ ((t0 ≥ 0) ∧ ((t0 = (a₉ - b₁₀)) ∨ (t0 = (b₁₀ - a₉))))) → (((t0 ≤ d₁₁) → ((((decide ((1 : Int) ≠ 0)) = true) ↔ (((a₉ - b₁₀) ≤ d₁₁) ∧ ((b₁₀ - a₉) ≤ d₁₁))))) ∧ ((¬ (t0 ≤ d₁₁)) → ((((decide ((0 : Int) ≠ 0)) = true) ↔ (((a₉ - b₁₀) ≤ d₁₁) ∧ ((b₁₀ - a₉) ≤ d₁₁)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hpre ⊢
  all_goals split_omega

/-- `close` meets its contract: every call of `close` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem close₁₂_correct : close₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [close₁₂_fn, dist₇_fn, abs₂_fn]) (.cons (.cons (.cons .nil abs₂_body) dist₇_body) close₁₂_body) (by simp)

/-- The contract of `close` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def close₁₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int a₉, .int b₁₀, .int d₁₁] => ((-4611686018427387904) ≤ a₉) ∧ (a₉ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ b₁₀) ∧ (b₁₀ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ d₁₁) ∧ (d₁₁ ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ a₉) ∧ ((a₉ ≤ 1000) ∧ (((0 - 1000) ≤ b₁₀) ∧ (b₁₀ ≤ 1000))))
    | _ => False
  post := fun
    | [.int a₉, .int b₁₀, .int d₁₁, .bool r₁₃] => ((r₁₃ = true) ↔ (((a₉ - b₁₀) ≤ d₁₁) ∧ ((b₁₀ - a₉) ≤ d₁₁)))
    | _ => False
  res := .bool

/-- `close₁₂_ispec` says what the contract of `close` says. -/
theorem close₁₂_link : close₁₂_ispec.Link close₁₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [close₁₂_ispec] at h
    split at h
    · exact ⟨_, _, _, rfl, rfl, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [close₁₂_ispec] at hp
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
    wp .none [close₁₂_fn, dist₇_fn, abs₂_fn] (.letin ⟨14, "_"⟩ (.ite (.app (.app (.app (.var ⟨12, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨12, "close"⟩, close₁₂_fn.clos), (⟨7, "dist"⟩, dist₇_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨12, "close"⟩, some 3), (⟨7, "dist"⟩, none), (⟨2, "abs"⟩, none)] [some close₁₂_ispec, none, none]
    (.app 1 [(.int (.lit 3)), (.int (.lit 5)), (.int (.lit 2))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨close₁₂_link, trivial, trivial, trivial⟩) (fun _ _ => trivial)
  kernel_show (((-4611686018427387904) ≤ (3 : Int)) ∧ ((3 : Int) ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ (5 : Int)) ∧ ((5 : Int) ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ (2 : Int)) ∧ ((2 : Int) ≤ 4611686018427387903) ∧ (((0 - 1000) ≤ (3 : Int)) ∧ (((3 : Int) ≤ 1000) ∧ (((0 - 1000) ≤ (5 : Int)) ∧ ((5 : Int) ≤ 1000)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, decide_eq_true_eq]
  all_goals split_omega

/-- The top-level expression `(let _ = (if (((close 3) 5) 2) then 1 else 0) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨14, "_"⟩ (.ite (.app (.app (.app (.var ⟨12, "close"⟩) (.int 3)) (.int 5)) (.int 2)) (.int 1) (.int 0)) .unit) (fun _ _ => True) [(⟨12, "close"⟩, close₁₂_fn.clos), (⟨7, "dist"⟩, dist₇_fn.clos), (⟨2, "abs"⟩, abs₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [close₁₂_fn, dist₇_fn, abs₂_fn]) (.cons (.cons (.cons .nil abs₂_body) dist₇_body) close₁₂_body) (top1_wp μ)
