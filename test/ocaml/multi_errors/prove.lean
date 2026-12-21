import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let Lib.twice x = ...`, with its contract. -/
def Lib.twice₂_fn : RecFun where
  name := ⟨2, "Lib.twice"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ < 10))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₃ : Int), arg0 = .int x₀ ∧ res = .int r₃ ∧ ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ ≥ 0) ∧ (r₃ < 18)
      | _, _, _, _ => False }

/-- The proof obligation of `Lib.twice`. If the proof fails, write one by hand. -/
theorem Lib.twice₂_body : Lib.twice₂_fn.BodyOk .none [Lib.twice₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun r₃ : Int => ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ ≥ 0) ∧ (r₃ < 18))
    [(⟨2, "Lib.twice"⟩, none)] [none] [] []
    (.forallInt (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.app 0 [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ + x₀)) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 ≥ 0) ∧ (t0 < 18)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `Lib.twice` meets its contract: every call of `Lib.twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.twice₂_correct : Lib.twice₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.twice₂_fn]) (.cons .nil Lib.twice₂_body) (by simp)

/-- `let Lib.ratio n d = ...`, without a contract: it gets the empty contract. Its proof
    says that `Lib.ratio` doesn't fail on integers. -/
def Lib.ratio₇_fn : RecFun where
  name := ⟨7, "Lib.ratio"⟩
  recursive := false
  x := ⟨4, "n"⟩
  rest := [⟨5, "d"⟩]
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.var ⟨4, "n"⟩) (.var ⟨5, "d"⟩)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨2, "Lib.twice"⟩, Lib.twice₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (n₄ : Int) (d₅ : Int), arg0 = .int n₄ ∧ arg1 = .int d₅ ∧ ((-4611686018427387904) ≤ n₄) ∧ (n₄ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ d₅) ∧ (d₅ ≤ 4611686018427387903)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (n₄ : Int) (d₅ : Int) (result : Int), arg0 = .int n₄ ∧ arg1 = .int d₅ ∧ res = .int result ∧ ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
      | _, _, _, _ => False }

/-- The proof obligation of `Lib.ratio`. If the proof fails, write one by hand. -/
theorem Lib.ratio₇_body : Lib.ratio₇_fn.BodyOk .none [Lib.ratio₇_fn, Lib.twice₂_fn] := by
  intro va0 va1 μ ⟨n₄, d₅, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [⟨4, "n"⟩, ⟨5, "d"⟩] [] []
    (fun result : Int => ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903))
    [(⟨7, "Lib.ratio"⟩, none), (⟨2, "Lib.twice"⟩, none)] [none, none] [] []
    (.and (.not (.eq (.var ⟨5, "d"⟩) (.lit 0))) (.forallInt (.eq (.tmp 0) (.div (.var ⟨4, "n"⟩) (.var ⟨5, "d"⟩))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 0)) (.le (.tmp 0) (.lit 4611686018427387903))) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro n₄ (.intro d₅ (.intro r (⟨rfl, rfl, rfl, h⟩))))
  kernel_show (((¬ (d₅ = (0 : Int))) ∧ (∀ t0 : Int, (t0 = (Int.tdiv n₄ d₅)) → ((((-4611686018427387904 : Int) ≤ t0) ∧ (t0 ≤ (4611686018427387903 : Int))) ∧ (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `Lib.ratio` meets its contract: every call of `Lib.ratio` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem Lib.ratio₇_correct : Lib.ratio₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [Lib.ratio₇_fn, Lib.twice₂_fn]) (.cons (.cons .nil Lib.twice₂_body) Lib.ratio₇_body) (by simp)

/-- The contract of `Lib.ratio` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def Lib.ratio₇_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₄, .int d₅] => ((-4611686018427387904) ≤ n₄) ∧ (n₄ ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ d₅) ∧ (d₅ ≤ 4611686018427387903)
    | _ => False
  post := fun
    | [.int n₄, .int d₅, .int result] => ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
    | _ => False

/-- `Lib.ratio₇_ispec` says what the contract of `Lib.ratio` says. -/
theorem Lib.ratio₇_link : Lib.ratio₇_ispec.Link Lib.ratio₇_fn.spec := by
  constructor
  · intro vs _ h
    simp only [Lib.ratio₇_ispec] at h
    split at h
    · exact ⟨_, _, rfl, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [Lib.ratio₇_ispec] at hp
    split at hp
    · obtain ⟨_, _, r, h0, h1, hv, h⟩ := h
      cases h0
      cases h1
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `Lib.twice` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def Lib.twice₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ < 10))
    | _ => False
  post := fun
    | [.int x₀, .int r₃] => ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ ≥ 0) ∧ (r₃ < 18)
    | _ => False

/-- `Lib.twice₂_ispec` says what the contract of `Lib.twice` says. -/
theorem Lib.twice₂_link : Lib.twice₂_ispec.Link Lib.twice₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [Lib.twice₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [Lib.twice₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let a = (Lib.twice 12) in (let _ = ((Lib.ratio a) (let %r = (a - 24) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in ()))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [Lib.ratio₇_fn, Lib.twice₂_fn] (.letin ⟨8, "a"⟩ (.app (.var ⟨2, "Lib.twice"⟩) (.int 12)) (.letin ⟨10, "_"⟩ (.app (.app (.var ⟨7, "Lib.ratio"⟩) (.var ⟨8, "a"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨8, "a"⟩) (.int 24)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit)) (fun _ _ => True) [(⟨7, "Lib.ratio"⟩, Lib.ratio₇_fn.clos), (⟨2, "Lib.twice"⟩, Lib.twice₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨7, "Lib.ratio"⟩, some 2), (⟨2, "Lib.twice"⟩, some 1)] [some Lib.ratio₇_ispec, some Lib.twice₂_ispec]
    (.and (.app 3 [(.int (.lit 12))]) (.forallInt (.app 4 [(.int (.lit 12)), (.int (.tmp 0))]) (.forallInt (.eq (.tmp 1) (.tmp 0)) (.forallInt (.eq (.tmp 2) (.sub (.tmp 1) (.lit 24))) (.and (.and (.le (.lit (-4611686018427387904)) (.tmp 2)) (.le (.tmp 2) (.lit 4611686018427387903))) (.app 1 [(.int (.tmp 1)), (.int (.tmp 2))]))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨Lib.ratio₇_link, Lib.twice₂_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((((-4611686018427387904) ≤ (12 : Int)) ∧ ((12 : Int) ≤ 4611686018427387903) ∧ ((0 ≤ (12 : Int)) ∧ ((12 : Int) < 10))) ∧ (∀ t0 : Int, (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 ≥ 0) ∧ (t0 < 18)) → (∀ t1 : Int, (t1 = t0) → (∀ t2 : Int, (t2 = (t1 - (24 : Int))) → ((((-4611686018427387904 : Int) ≤ t2) ∧ (t2 ≤ (4611686018427387903 : Int))) ∧ (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903) ∧ ((-4611686018427387904) ≤ t2) ∧ (t2 ≤ 4611686018427387903)))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let a = (Lib.twice 12) in (let _ = ((Lib.ratio a) (let %r = (a - 24) in (let _ = (assert (if (-4611686018427387904 <= %r) then (%r <= 4611686018427387903) else false)) in %r))) in ()))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨8, "a"⟩ (.app (.var ⟨2, "Lib.twice"⟩) (.int 12)) (.letin ⟨10, "_"⟩ (.app (.app (.var ⟨7, "Lib.ratio"⟩) (.var ⟨8, "a"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨8, "a"⟩) (.int 24)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-4611686018427387904)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4611686018427387903)) (.bool false))) (.var ⟨-5, "%r"⟩)))) .unit)) (fun _ _ => True) [(⟨7, "Lib.ratio"⟩, Lib.ratio₇_fn.clos), (⟨2, "Lib.twice"⟩, Lib.twice₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [Lib.ratio₇_fn, Lib.twice₂_fn]) (.cons (.cons .nil Lib.twice₂_body) Lib.ratio₇_body) (top1_wp μ)
