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
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun r₃ : Int => ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + 1)))
    [(⟨2, "inc"⟩, none)] [none] []
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.lit 1))) (.allTmp (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 4611686018427387903)))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ + (1 : Int))) → (∀ t1 : Int, ((((-4611686018427387904 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (4611686018427387903 : Int)))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (x₀ + 1)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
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
  apply Vc.vc_body [⟨4, "x"⟩] [] []
    (fun result : Int => ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903))
    [(⟨6, "double"⟩, none), (⟨2, "inc"⟩, none)] [none, none] []
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨4, "x"⟩) (.var ⟨4, "x"⟩))) (.allTmp (.and (.imp (.le (.lit (-4611686018427387904)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 4611686018427387903)))) (.imp (.not (.le (.lit (-4611686018427387904)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₄ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₄ + x₄)) → (∀ t1 : Int, ((((-4611686018427387904 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (4611686018427387903 : Int)))) ∧ ((¬ ((-4611686018427387904 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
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

/-- The contract of `double` on integers and lists, for the calls in the proofs by `vc`. -/
def double₆_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₄] => ((-4611686018427387904) ≤ x₄) ∧ (x₄ ≤ 4611686018427387903)
    | _ => False
  post := fun
    | [.int x₄, .int result] => ((-4611686018427387904) ≤ result) ∧ (result ≤ 4611686018427387903)
    | _ => False

/-- `double₆_ispec` says what the contract of `double` says. -/
theorem double₆_link : double₆_ispec.Link double₆_fn.spec := by
  constructor
  · intro vs _ h
    simp only [double₆_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [double₆_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `inc` on integers and lists, for the calls in the proofs by `vc`. -/
def inc₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => ((-4611686018427387904) ≤ x₀) ∧ (x₀ ≤ 4611686018427387903) ∧ ((0 ≤ x₀) ∧ (x₀ ≤ 1000))
    | _ => False
  post := fun
    | [.int x₀, .int r₃] => ((-4611686018427387904) ≤ r₃) ∧ (r₃ ≤ 4611686018427387903) ∧ (r₃ = (x₀ + 1))
    | _ => False

/-- `inc₂_ispec` says what the contract of `inc` says. -/
theorem inc₂_link : inc₂_ispec.Link inc₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [inc₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [inc₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₈_body : quad₈_fn.BodyOk .none [quad₈_fn, double₆_fn, inc₂_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨7, "x"⟩] [] []
    (fun r₉ : Int => ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ ≥ 4))
    [(⟨8, "quad"⟩, none), (⟨6, "double"⟩, some 1), (⟨2, "inc"⟩, some 1)] [none, some double₆_ispec, some inc₂_ispec] []
    (.and (.app 5 [(.int (.var ⟨7, "x"⟩))]) (.allTmp (.app 6 [(.int (.var ⟨7, "x"⟩)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.tmp 0))]) (.allTmp (.app 4 [(.int (.tmp 0)), (.int (.tmp 1))]) (.and (.app 3 [(.int (.tmp 1))]) (.allTmp (.app 4 [(.int (.tmp 1)), (.int (.tmp 2))]) (.app 0 [(.int (.tmp 2))])))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, double₆_link, inc₂_link, trivial⟩) trivial
    (fun r _ h => .intro x₇ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((((-4611686018427387904) ≤ x₇) ∧ (x₇ ≤ 4611686018427387903) ∧ ((0 ≤ x₇) ∧ (x₇ ≤ 1000))) ∧ (∀ t0 : Int, (((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903) ∧ (t0 = (x₇ + 1))) → ((((-4611686018427387904) ≤ t0) ∧ (t0 ≤ 4611686018427387903)) ∧ (∀ t1 : Int, (((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903)) → ((((-4611686018427387904) ≤ t1) ∧ (t1 ≤ 4611686018427387903)) ∧ (∀ t2 : Int, (((-4611686018427387904) ≤ t2) ∧ (t2 ≤ 4611686018427387903)) → (((-4611686018427387904) ≤ t2) ∧ (t2 ≤ 4611686018427387903) ∧ (t2 ≥ 4)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₈_correct : quad₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₈_fn, double₆_fn, inc₂_fn]) (.cons (.cons (.cons .nil inc₂_body) double₆_body) quad₈_body) (by simp)

/-- The contract of `quad` on integers and lists, for the calls in the proofs by `vc`. -/
def quad₈_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₇] => ((-4611686018427387904) ≤ x₇) ∧ (x₇ ≤ 4611686018427387903) ∧ ((0 ≤ x₇) ∧ (x₇ ≤ 1000))
    | _ => False
  post := fun
    | [.int x₇, .int r₉] => ((-4611686018427387904) ≤ r₉) ∧ (r₉ ≤ 4611686018427387903) ∧ (r₉ ≥ 4)
    | _ => False

/-- `quad₈_ispec` says what the contract of `quad` says. -/
theorem quad₈_link : quad₈_ispec.Link quad₈_fn.spec := by
  constructor
  · intro vs _ h
    simp only [quad₈_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [quad₈_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let _ = (quad 3) in ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [quad₈_fn, double₆_fn, inc₂_fn] (.letin ⟨10, "_"⟩ (.app (.var ⟨8, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨8, "quad"⟩, quad₈_fn.clos), (⟨6, "double"⟩, double₆_fn.clos), (⟨2, "inc"⟩, inc₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨8, "quad"⟩, some 1), (⟨6, "double"⟩, none), (⟨2, "inc"⟩, none)] [some quad₈_ispec, none, none]
    (.app 1 [(.int (.lit 3))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨quad₈_link, trivial, trivial, trivial⟩) (fun _ _ => trivial)
  kernel_show (((-4611686018427387904) ≤ (3 : Int)) ∧ ((3 : Int) ≤ 4611686018427387903) ∧ ((0 ≤ (3 : Int)) ∧ ((3 : Int) ≤ 1000)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let _ = (quad 3) in ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨10, "_"⟩ (.app (.var ⟨8, "quad"⟩) (.int 3)) .unit) (fun _ _ => True) [(⟨8, "quad"⟩, quad₈_fn.clos), (⟨6, "double"⟩, double₆_fn.clos), (⟨2, "inc"⟩, inc₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [quad₈_fn, double₆_fn, inc₂_fn]) (.cons (.cons (.cons .nil inc₂_body) double₆_body) quad₈_body) (top1_wp μ)
