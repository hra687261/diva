import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let twice x = ...`, with its contract. -/
def twice₂_fn : RecFun where
  name := ⟨2, "twice"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨0, "x"⟩) (.int 2)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) («%result₃» : Int), arg0 = .int x₀ ∧ res = .int «%result₃» ∧ (isSInt32 «%result₃») ∧ («%result₃» = (2 * x₀))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂_body : twice₂_fn.BodyOk .none [twice₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun «%result₃» : Int => (isSInt32 «%result₃») ∧ («%result₃» = (2 * x₀)))
    [(⟨2, "twice"⟩, none)] [none] []
    (.allTmp (.eq (.tmp 0) (.mul (.var ⟨0, "x"⟩) (.lit 2))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ * (2 : Int))) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ ((isSInt32 t0) ∧ (t0 = (2 * x₀)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂_correct : twice₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₂_fn]) (.cons .nil twice₂_body) (by simp)

/-- `let max a b = ...`, with its contract. -/
def max₆_fn : RecFun where
  name := ⟨6, "max"⟩
  recursive := false
  x := ⟨4, "a"⟩
  rest := [⟨5, "b"⟩]
  body := (.ite (.binop .gt (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩)) (.var ⟨4, "a"⟩) (.var ⟨5, "b"⟩))
  ρ := [(⟨2, "twice"⟩, twice₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₄ : Int) (b₅ : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ (isSInt32 a₄) ∧ (isSInt32 b₅) ∧ ((0 ≤ a₄) ∧ (a₄ ≤ 100)) ∧ ((0 ≤ b₅) ∧ (b₅ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₄ : Int) (b₅ : Int) («%result₇» : Int), arg0 = .int a₄ ∧ arg1 = .int b₅ ∧ res = .int «%result₇» ∧ (isSInt32 «%result₇») ∧ ((«%result₇» ≥ a₄) ∧ («%result₇» ≥ b₅)) ∧ («%result₇» ≤ 100)
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₆_body : max₆_fn.BodyOk .none [max₆_fn, twice₂_fn] := by
  intro va0 va1 μ ⟨a₄, b₅, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [⟨4, "a"⟩, ⟨5, "b"⟩] [] []
    (fun «%result₇» : Int => (isSInt32 «%result₇») ∧ ((«%result₇» ≥ a₄) ∧ («%result₇» ≥ b₅)) ∧ («%result₇» ≤ 100))
    [(⟨6, "max"⟩, none), (⟨2, "twice"⟩, none)] [none, none] []
    (.allTmp (.and (.imp (.lt (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩)) (.eq (.tmp 0) (.var ⟨4, "a"⟩))) (.imp (.not (.lt (.var ⟨5, "b"⟩) (.var ⟨4, "a"⟩))) (.eq (.tmp 0) (.var ⟨5, "b"⟩)))) (.app 0 [(.int (.tmp 0))]))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro a₄ (.intro b₅ (.intro r (⟨rfl, rfl, rfl, h⟩))))
  kernel_show ((∀ t0 : Int, (((b₅ < a₄) → (t0 = a₄)) ∧ ((¬ (b₅ < a₄)) → (t0 = b₅))) → ((isSInt32 t0) ∧ ((t0 ≥ a₄) ∧ (t0 ≥ b₅)) ∧ (t0 ≤ 100))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₆_correct : max₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₆_fn, twice₂_fn]) (.cons (.cons .nil twice₂_body) max₆_body) (by simp)

/-- `let rec sum n = ...`, with its contract. -/
def sum₈_fn : RecFun where
  name := ⟨8, "sum"⟩
  recursive := true
  x := ⟨9, "n"⟩
  body := (.ite (.binop .eq (.var ⟨9, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨9, "n"⟩) (.app (.var ⟨8, "sum"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨9, "n"⟩) (.int 1)) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨6, "max"⟩, max₆_fn.clos), (⟨2, "twice"⟩, twice₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₉ : Int), arg0 = .int n₉ ∧ (isSInt32 n₉) ∧ ((0 ≤ n₉) ∧ (n₉ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₉ : Int) («%result₁₂» : Int), arg0 = .int n₉ ∧ res = .int «%result₁₂» ∧ (isSInt32 «%result₁₂») ∧ ((0 ≤ «%result₁₂») ∧ («%result₁₂» ≤ (1000 * n₉)))
      | _, _, _, _ => False }

/-- The contract of `sum` on integers and lists, for the calls in the proofs by `vc`. -/
def sum₈_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₉] => (isSInt32 n₉) ∧ ((0 ≤ n₉) ∧ (n₉ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₉, .int «%result₁₂»] => (isSInt32 «%result₁₂») ∧ ((0 ≤ «%result₁₂») ∧ («%result₁₂» ≤ (1000 * n₉)))
    | _ => False

/-- `sum₈_ispec` says what the contract of `sum` says. -/
theorem sum₈_link : sum₈_ispec.Link sum₈_fn.spec := by
  constructor
  · intro vs _ h
    simp only [sum₈_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [sum₈_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `sum`. If the proof fails, write one by hand. -/
theorem sum₈_body : sum₈_fn.BodyOk .none [sum₈_fn, max₆_fn, twice₂_fn] := by
  intro va μ ⟨n₉, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨9, "n"⟩] [] []
    (fun «%result₁₂» : Int => (isSInt32 «%result₁₂») ∧ ((0 ≤ «%result₁₂») ∧ («%result₁₂» ≤ (1000 * n₉))))
    [(⟨8, "sum"⟩, some 1), (⟨6, "max"⟩, none), (⟨2, "twice"⟩, none)] [some sum₈_ispec, none, none] []
    (.allTmp (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨9, "n"⟩) (.lit 1)))) (.allTmp (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff)))) (.and (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.not (.eq (.tmp 1) (.lit 0)))) (.and (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.app 1 [(.int (.tmp 0))])) (.allTmp (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.app 2 [(.int (.tmp 0)), (.int (.tmp 2))])) (.allTmp (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.eq (.tmp 3) (.add (.var ⟨9, "n"⟩) (.tmp 2)))) (.allTmp (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.and (.imp (.le (.lit (-2147483648)) (.tmp 3)) (.iff (.not (.eq (.tmp 4) (.lit 0))) (.le (.tmp 3) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 3))) (.iff (.not (.eq (.tmp 4) (.lit 0))) .ff)))) (.and (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.not (.eq (.tmp 4) (.lit 0)))) (.allTmp (.and (.imp (.eq (.var ⟨9, "n"⟩) (.lit 0)) (.eq (.tmp 5) (.lit 0))) (.imp (.not (.eq (.var ⟨9, "n"⟩) (.lit 0))) (.eq (.tmp 5) (.tmp 3)))) (.app 0 [(.int (.tmp 5))]))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨sum₈_link, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro n₉ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₉ = (0 : Int))) → (t0 = (n₉ - (1 : Int)))) → (∀ t1 : Int, ((¬ (n₉ = (0 : Int))) → ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False)))) → (((¬ (n₉ = (0 : Int))) → (¬ (t1 = (0 : Int)))) ∧ (((¬ (n₉ = (0 : Int))) → ((isSInt32 t0) ∧ ((0 ≤ t0) ∧ (t0 ≤ 1000)))) ∧ (∀ t2 : Int, ((¬ (n₉ = (0 : Int))) → ((isSInt32 t2) ∧ ((0 ≤ t2) ∧ (t2 ≤ (1000 * t0))))) → (∀ t3 : Int, ((¬ (n₉ = (0 : Int))) → (t3 = (n₉ + t2))) → (∀ t4 : Int, ((¬ (n₉ = (0 : Int))) → ((((-2147483648 : Int) ≤ t3) → ((¬ (t4 = (0 : Int))) ↔ (t3 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t3)) → ((¬ (t4 = (0 : Int))) ↔ False)))) → (((¬ (n₉ = (0 : Int))) → (¬ (t4 = (0 : Int)))) ∧ (∀ t5 : Int, (((n₉ = (0 : Int)) → (t5 = (0 : Int))) ∧ ((¬ (n₉ = (0 : Int))) → (t5 = t3))) → ((isSInt32 t5) ∧ ((0 ≤ t5) ∧ (t5 ≤ (1000 * n₉))))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `sum` meets its contract: every call of `sum` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum₈_correct : sum₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum₈_fn, max₆_fn, twice₂_fn]) (.cons (.cons (.cons .nil twice₂_body) max₆_body) sum₈_body) (by simp)

/-- The contract of `max` on integers and lists, for the calls in the proofs by `vc`. -/
def max₆_ispec : Vc.IntSpec where
  pre := fun
    | [.int a₄, .int b₅] => (isSInt32 a₄) ∧ (isSInt32 b₅) ∧ ((0 ≤ a₄) ∧ (a₄ ≤ 100)) ∧ ((0 ≤ b₅) ∧ (b₅ ≤ 100))
    | _ => False
  post := fun
    | [.int a₄, .int b₅, .int «%result₇»] => (isSInt32 «%result₇») ∧ ((«%result₇» ≥ a₄) ∧ («%result₇» ≥ b₅)) ∧ («%result₇» ≤ 100)
    | _ => False

/-- `max₆_ispec` says what the contract of `max` says. -/
theorem max₆_link : max₆_ispec.Link max₆_fn.spec := by
  constructor
  · intro vs _ h
    simp only [max₆_ispec] at h
    split at h
    · exact ⟨_, _, rfl, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [max₆_ispec] at hp
    split at hp
    · obtain ⟨_, _, r, h0, h1, hv, h⟩ := h
      cases h0
      cases h1
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `twice` on integers and lists, for the calls in the proofs by `vc`. -/
def twice₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ ≤ 1000))
    | _ => False
  post := fun
    | [.int x₀, .int «%result₃»] => (isSInt32 «%result₃») ∧ («%result₃» = (2 * x₀))
    | _ => False

/-- `twice₂_ispec` says what the contract of `twice` says. -/
theorem twice₂_link : twice₂_ispec.Link twice₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [twice₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [twice₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (sum 3)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum₈_fn, max₆_fn, twice₂_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨2, "twice"⟩) (.int 3)) (.app (.app (.var ⟨6, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨8, "sum"⟩) (.int 3))) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨8, "sum"⟩, sum₈_fn.clos), (⟨6, "max"⟩, max₆_fn.clos), (⟨2, "twice"⟩, twice₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨8, "sum"⟩, some 1), (⟨6, "max"⟩, some 2), (⟨2, "twice"⟩, some 1)] [some sum₈_ispec, some max₆_ispec, some twice₂_ispec]
    (.and (.app 5 [(.int (.lit 3))]) (.allTmp (.app 6 [(.int (.lit 3)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.lit 1)), (.int (.lit 2))]) (.allTmp (.app 4 [(.int (.lit 1)), (.int (.lit 2)), (.int (.tmp 1))]) (.allTmp (.eq (.tmp 2) (.add (.tmp 0) (.tmp 1))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 2)) (.iff (.not (.eq (.tmp 3) (.lit 0))) (.le (.tmp 2) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 2))) (.iff (.not (.eq (.tmp 3) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 3) (.lit 0))) (.and (.app 1 [(.int (.lit 3))]) (.allTmp (.app 2 [(.int (.lit 3)), (.int (.tmp 4))]) (.allTmp (.eq (.tmp 5) (.add (.tmp 2) (.tmp 4))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 5)) (.iff (.not (.eq (.tmp 6) (.lit 0))) (.le (.tmp 5) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 5))) (.iff (.not (.eq (.tmp 6) (.lit 0))) .ff))) (.not (.eq (.tmp 6) (.lit 0))))))))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨sum₈_link, max₆_link, twice₂_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isSInt32 (3 : Int)) ∧ ((0 ≤ (3 : Int)) ∧ ((3 : Int) ≤ 1000))) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ (t0 = (2 * (3 : Int)))) → (((isSInt32 (1 : Int)) ∧ (isSInt32 (2 : Int)) ∧ ((0 ≤ (1 : Int)) ∧ ((1 : Int) ≤ 100)) ∧ ((0 ≤ (2 : Int)) ∧ ((2 : Int) ≤ 100))) ∧ (∀ t1 : Int, ((isSInt32 t1) ∧ ((t1 ≥ (1 : Int)) ∧ (t1 ≥ (2 : Int))) ∧ (t1 ≤ 100)) → (∀ t2 : Int, (t2 = (t0 + t1)) → (∀ t3 : Int, ((((-2147483648 : Int) ≤ t2) → ((¬ (t3 = (0 : Int))) ↔ (t2 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t2)) → ((¬ (t3 = (0 : Int))) ↔ False))) → ((¬ (t3 = (0 : Int))) ∧ (((isSInt32 (3 : Int)) ∧ ((0 ≤ (3 : Int)) ∧ ((3 : Int) ≤ 1000))) ∧ (∀ t4 : Int, ((isSInt32 t4) ∧ ((0 ≤ t4) ∧ (t4 ≤ (1000 * (3 : Int))))) → (∀ t5 : Int, (t5 = (t2 + t4)) → (∀ t6 : Int, ((((-2147483648 : Int) ≤ t5) → ((¬ (t6 = (0 : Int))) ↔ (t5 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t5)) → ((¬ (t6 = (0 : Int))) ↔ False))) → (¬ (t6 = (0 : Int))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((twice 3) + ((max 1) 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (sum 3)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨2, "twice"⟩) (.int 3)) (.app (.app (.var ⟨6, "max"⟩) (.int 1)) (.int 2))) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨8, "sum"⟩) (.int 3))) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨8, "sum"⟩, sum₈_fn.clos), (⟨6, "max"⟩, max₆_fn.clos), (⟨2, "twice"⟩, twice₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum₈_fn, max₆_fn, twice₂_fn]) (.cons (.cons (.cons .nil twice₂_body) max₆_body) sum₈_body) (top1_wp μ)
