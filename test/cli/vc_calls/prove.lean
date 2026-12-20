import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let double x = ...`, with its contract. -/
def double₁_fn : RecFun where
  name := ⟨1, "double"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (x₀ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) (r₂ : Int), arg0 = .int x₀ ∧ res = .int r₂ ∧ (r₂ = (x₀ + x₀))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₁_body : double₁_fn.BodyOk .none [double₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun r₂ : Int => (r₂ = (x₀ + x₀)))
    [(⟨1, "double"⟩, none)] [none] [] []
    (.app 0 [(.int (.add (.var ⟨0, "x"⟩) (.var ⟨0, "x"⟩)))])
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((((x₀ + x₀) = (x₀ + x₀))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₁_correct : double₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [double₁_fn]) (.cons .nil double₁_body) (by simp)

/-- `let quad x = ...`, with its contract. -/
def quad₄_fn : RecFun where
  name := ⟨4, "quad"⟩
  recursive := false
  x := ⟨3, "x"⟩
  body := (.app (.var ⟨1, "double"⟩) (.app (.var ⟨1, "double"⟩) (.var ⟨3, "x"⟩)))
  ρ := [(⟨1, "double"⟩, double₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₃ : Int), arg0 = .int x₃ ∧ (x₃ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₃ : Int) (r₅ : Int), arg0 = .int x₃ ∧ res = .int r₅ ∧ (r₅ = (4 * x₃))
      | _, _, _, _ => False }

/-- The contract of `double` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def double₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => (x₀ ≥ 0)
    | _ => False
  post := fun
    | [.int x₀, .int r₂] => (r₂ = (x₀ + x₀))
    | _ => False

/-- `double₁_ispec` says what the contract of `double` says. -/
theorem double₁_link : double₁_ispec.Link double₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [double₁_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [double₁_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `quad`. If the proof fails, write one by hand. -/
theorem quad₄_body : quad₄_fn.BodyOk .none [quad₄_fn, double₁_fn] := by
  intro va μ ⟨x₃, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨3, "x"⟩] [] []
    (fun r₅ : Int => (r₅ = (4 * x₃)))
    [(⟨4, "quad"⟩, none), (⟨1, "double"⟩, some 1)] [none, some double₁_ispec] [] []
    (.and (.app 3 [(.int (.var ⟨3, "x"⟩))]) (.forallInt (.app 4 [(.int (.var ⟨3, "x"⟩)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.tmp 0))]) (.forallInt (.app 4 [(.int (.tmp 0)), (.int (.tmp 1))]) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, double₁_link, trivial⟩) trivial
    (fun r _ h => .intro x₃ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((((x₃ ≥ 0)) ∧ (∀ t0 : Int, ((t0 = (x₃ + x₃))) → (((t0 ≥ 0)) ∧ (∀ t1 : Int, ((t1 = (t0 + t0))) → ((t1 = (4 * x₃))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `quad` meets its contract: every call of `quad` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem quad₄_correct : quad₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [quad₄_fn, double₁_fn]) (.cons (.cons .nil double₁_body) quad₄_body) (by simp)

/-- `let add x y = ...`, with its contract. -/
def add₈_fn : RecFun where
  name := ⟨8, "add"⟩
  recursive := false
  x := ⟨6, "x"⟩
  rest := [⟨7, "y"⟩]
  body := (.binop .add (.var ⟨6, "x"⟩) (.var ⟨7, "y"⟩))
  ρ := [(⟨4, "quad"⟩, quad₄_fn.clos), (⟨1, "double"⟩, double₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (x₆ : Int) (y₇ : Int), arg0 = .int x₆ ∧ arg1 = .int y₇ ∧ True
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (x₆ : Int) (y₇ : Int) (r₉ : Int), arg0 = .int x₆ ∧ arg1 = .int y₇ ∧ res = .int r₉ ∧ (r₉ = (x₆ + y₇))
      | _, _, _, _ => False }

/-- The proof obligation of `add`. If the proof fails, write one by hand. -/
theorem add₈_body : add₈_fn.BodyOk .none [add₈_fn, quad₄_fn, double₁_fn] := by
  intro va0 va1 μ ⟨x₆, y₇, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [⟨6, "x"⟩, ⟨7, "y"⟩] [] []
    (fun r₉ : Int => (r₉ = (x₆ + y₇)))
    [(⟨8, "add"⟩, none), (⟨4, "quad"⟩, none), (⟨1, "double"⟩, none)] [none, none, none] [] []
    (.app 0 [(.int (.add (.var ⟨6, "x"⟩) (.var ⟨7, "y"⟩)))])
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₆ (.intro y₇ (.intro r (⟨rfl, rfl, rfl, h⟩))))
  kernel_show ((((x₆ + y₇) = (x₆ + y₇))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `add` meets its contract: every call of `add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add₈_correct : add₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add₈_fn, quad₄_fn, double₁_fn]) (.cons (.cons (.cons .nil double₁_body) quad₄_body) add₈_body) (by simp)

/-- `let add3 x = ...`, with its contract. -/
def add3₁₁_fn : RecFun where
  name := ⟨11, "add3"⟩
  recursive := false
  x := ⟨10, "x"⟩
  body := (.app (.app (.var ⟨8, "add"⟩) (.app (.app (.var ⟨8, "add"⟩) (.var ⟨10, "x"⟩)) (.int 1))) (.int 2))
  ρ := [(⟨8, "add"⟩, add₈_fn.clos), (⟨4, "quad"⟩, quad₄_fn.clos), (⟨1, "double"⟩, double₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₀ : Int), arg0 = .int x₁₀ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₀ : Int) (r₁₂ : Int), arg0 = .int x₁₀ ∧ res = .int r₁₂ ∧ (r₁₂ = (x₁₀ + 3))
      | _, _, _, _ => False }

/-- The contract of `add` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def add₈_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₆, .int y₇] => True
    | _ => False
  post := fun
    | [.int x₆, .int y₇, .int r₉] => (r₉ = (x₆ + y₇))
    | _ => False

/-- `add₈_ispec` says what the contract of `add` says. -/
theorem add₈_link : add₈_ispec.Link add₈_fn.spec := by
  constructor
  · intro vs _ h
    simp only [add₈_ispec] at h
    split at h
    · exact ⟨_, _, rfl, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [add₈_ispec] at hp
    split at hp
    · obtain ⟨_, _, r, h0, h1, hv, h⟩ := h
      cases h0
      cases h1
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `add3`. If the proof fails, write one by hand. -/
theorem add3₁₁_body : add3₁₁_fn.BodyOk .none [add3₁₁_fn, add₈_fn, quad₄_fn, double₁_fn] := by
  intro va μ ⟨x₁₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨10, "x"⟩] [] []
    (fun r₁₂ : Int => (r₁₂ = (x₁₀ + 3)))
    [(⟨11, "add3"⟩, none), (⟨8, "add"⟩, some 2), (⟨4, "quad"⟩, none), (⟨1, "double"⟩, none)] [none, some add₈_ispec, none, none] [] []
    (.and (.app 3 [(.int (.var ⟨10, "x"⟩)), (.int (.lit 1))]) (.forallInt (.app 4 [(.int (.var ⟨10, "x"⟩)), (.int (.lit 1)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.tmp 0)), (.int (.lit 2))]) (.forallInt (.app 4 [(.int (.tmp 0)), (.int (.lit 2)), (.int (.tmp 1))]) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, add₈_link, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₁₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((True) ∧ (∀ t0 : Int, ((t0 = (x₁₀ + (1 : Int)))) → ((True) ∧ (∀ t1 : Int, ((t1 = (t0 + (2 : Int)))) → ((t1 = (x₁₀ + 3))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `add3` meets its contract: every call of `add3` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem add3₁₁_correct : add3₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [add3₁₁_fn, add₈_fn, quad₄_fn, double₁_fn]) (.cons (.cons (.cons (.cons .nil double₁_body) quad₄_body) add₈_body) add3₁₁_body) (by simp)

/-- `let rec sum n = ...`, with its contract. -/
def sum₁₃_fn : RecFun where
  name := ⟨13, "sum"⟩
  recursive := true
  x := ⟨14, "n"⟩
  body := (.ite (.binop .le (.var ⟨14, "n"⟩) (.int 0)) (.int 0) (.binop .add (.var ⟨14, "n"⟩) (.app (.var ⟨13, "sum"⟩) (.binop .sub (.var ⟨14, "n"⟩) (.int 1)))))
  ρ := [(⟨11, "add3"⟩, add3₁₁_fn.clos), (⟨8, "add"⟩, add₈_fn.clos), (⟨4, "quad"⟩, quad₄_fn.clos), (⟨1, "double"⟩, double₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₄ : Int), arg0 = .int n₁₄ ∧ (n₁₄ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₄ : Int) (r₁₅ : Int), arg0 = .int n₁₄ ∧ res = .int r₁₅ ∧ (r₁₅ ≥ n₁₄)
      | _, _, _, _ => False }

/-- The contract of `sum` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def sum₁₃_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₁₄] => (n₁₄ ≥ 0)
    | _ => False
  post := fun
    | [.int n₁₄, .int r₁₅] => (r₁₅ ≥ n₁₄)
    | _ => False

/-- `sum₁₃_ispec` says what the contract of `sum` says. -/
theorem sum₁₃_link : sum₁₃_ispec.Link sum₁₃_fn.spec := by
  constructor
  · intro vs _ h
    simp only [sum₁₃_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [sum₁₃_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₁₃_body : sum₁₃_fn.BodyOk .none [sum₁₃_fn, add3₁₁_fn, add₈_fn, quad₄_fn, double₁_fn] := by
  intro va μ ⟨n₁₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨14, "n"⟩] [] []
    (fun r₁₅ : Int => (r₁₅ ≥ n₁₄))
    [(⟨13, "sum"⟩, some 1), (⟨11, "add3"⟩, none), (⟨8, "add"⟩, none), (⟨4, "quad"⟩, none), (⟨1, "double"⟩, none)] [some sum₁₃_ispec, none, none, none, none] [] []
    (.and (.imp (.not (.le (.var ⟨14, "n"⟩) (.lit 0))) (.app 1 [(.int (.sub (.var ⟨14, "n"⟩) (.lit 1)))])) (.forallInt (.imp (.not (.le (.var ⟨14, "n"⟩) (.lit 0))) (.app 2 [(.int (.sub (.var ⟨14, "n"⟩) (.lit 1))), (.int (.tmp 0))])) (.forallInt (.and (.imp (.le (.var ⟨14, "n"⟩) (.lit 0)) (.eq (.tmp 1) (.lit 0))) (.imp (.not (.le (.var ⟨14, "n"⟩) (.lit 0))) (.eq (.tmp 1) (.add (.var ⟨14, "n"⟩) (.tmp 0))))) (.app 0 [(.int (.tmp 1))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨sum₁₃_link, trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro n₁₄ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((((¬ (n₁₄ ≤ (0 : Int))) → (((n₁₄ - (1 : Int)) ≥ 0))) ∧ (∀ t0 : Int, ((¬ (n₁₄ ≤ (0 : Int))) → ((t0 ≥ (n₁₄ - (1 : Int))))) → (∀ t1 : Int, (((n₁₄ ≤ (0 : Int)) → (t1 = (0 : Int))) ∧ ((¬ (n₁₄ ≤ (0 : Int))) → (t1 = (n₁₄ + t0)))) → ((t1 ≥ n₁₄))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₁₃_correct : sum₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₁₃_fn, add3₁₁_fn, add₈_fn, quad₄_fn, double₁_fn]) (.cons (.cons (.cons (.cons (.cons .nil double₁_body) quad₄_body) add₈_body) add3₁₁_body) sum₁₃_body) (by simp)

/-- The contract of `add3` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def add3₁₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₁₀] => True
    | _ => False
  post := fun
    | [.int x₁₀, .int r₁₂] => (r₁₂ = (x₁₀ + 3))
    | _ => False

/-- `add3₁₁_ispec` says what the contract of `add3` says. -/
theorem add3₁₁_link : add3₁₁_ispec.Link add3₁₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [add3₁₁_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [add3₁₁_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `quad` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def quad₄_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₃] => (x₃ ≥ 0)
    | _ => False
  post := fun
    | [.int x₃, .int r₅] => (r₅ = (4 * x₃))
    | _ => False

/-- `quad₄_ispec` says what the contract of `quad` says. -/
theorem quad₄_link : quad₄_ispec.Link quad₄_fn.spec := by
  constructor
  · intro vs _ h
    simp only [quad₄_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [quad₄_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(quad (add3 (sum 4)))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum₁₃_fn, add3₁₁_fn, add₈_fn, quad₄_fn, double₁_fn] (.app (.var ⟨4, "quad"⟩) (.app (.var ⟨11, "add3"⟩) (.app (.var ⟨13, "sum"⟩) (.int 4)))) (fun _ _ => True) [(⟨13, "sum"⟩, sum₁₃_fn.clos), (⟨11, "add3"⟩, add3₁₁_fn.clos), (⟨8, "add"⟩, add₈_fn.clos), (⟨4, "quad"⟩, quad₄_fn.clos), (⟨1, "double"⟩, double₁_fn.clos)] μ := by
  apply Vc.vc_top [(⟨13, "sum"⟩, some 1), (⟨11, "add3"⟩, some 1), (⟨8, "add"⟩, none), (⟨4, "quad"⟩, some 1), (⟨1, "double"⟩, none)] [some sum₁₃_ispec, some add3₁₁_ispec, none, some quad₄_ispec, none]
    (.and (.app 1 [(.int (.lit 4))]) (.forallInt (.app 2 [(.int (.lit 4)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.tmp 0))]) (.forallInt (.app 4 [(.int (.tmp 0)), (.int (.tmp 1))]) (.app 7 [(.int (.tmp 1))])))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨sum₁₃_link, add3₁₁_link, trivial, quad₄_link, trivial, trivial⟩) (fun _ _ => trivial)
  kernel_show ((((4 : Int) ≥ 0)) ∧ (∀ t0 : Int, ((t0 ≥ (4 : Int))) → ((True) ∧ (∀ t1 : Int, ((t1 = (t0 + 3))) → ((t1 ≥ 0))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(quad (add3 (sum 4)))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨4, "quad"⟩) (.app (.var ⟨11, "add3"⟩) (.app (.var ⟨13, "sum"⟩) (.int 4)))) (fun _ _ => True) [(⟨13, "sum"⟩, sum₁₃_fn.clos), (⟨11, "add3"⟩, add3₁₁_fn.clos), (⟨8, "add"⟩, add₈_fn.clos), (⟨4, "quad"⟩, quad₄_fn.clos), (⟨1, "double"⟩, double₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₁₃_fn, add3₁₁_fn, add₈_fn, quad₄_fn, double₁_fn]) (.cons (.cons (.cons (.cons (.cons .nil double₁_body) quad₄_body) add₈_body) add3₁₁_body) sum₁₃_body) (top1_wp μ)
