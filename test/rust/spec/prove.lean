import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let rec count n = ...`, with its contract. -/
def count₀_fn : RecFun where
  name := ⟨0, "count"⟩
  recursive := true
  x := ⟨1, "n"⟩
  body := (.ite (.binop .le (.var ⟨1, "n"⟩) (.int 0)) (.int 0) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨2, "_"⟩ .unit (.letin ⟨-5, "%r"⟩ (.binop .add (.int 1) (.app (.var ⟨0, "count"⟩) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨1, "n"⟩) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁ : Int), arg0 = .int n₁ ∧ (isSInt32 n₁) ∧ ((0 ≤ n₁) ∧ (n₁ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁ : Int) («%result₆» : Int), arg0 = .int n₁ ∧ res = .int «%result₆» ∧ (isSInt32 «%result₆») ∧ («%result₆» = n₁)
      | _, _, _, _ => False }

/-- The contract of `count` on integers and lists, for the calls in the proofs by `vc`. -/
def count₀_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₁] => (isSInt32 n₁) ∧ ((0 ≤ n₁) ∧ (n₁ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₁, .int «%result₆»] => (isSInt32 «%result₆») ∧ («%result₆» = n₁)
    | _ => False

/-- `count₀_ispec` says what the contract of `count` says. -/
theorem count₀_link : count₀_ispec.Link count₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [count₀_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [count₀_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₀_body : count₀_fn.BodyOk .none [count₀_fn] := by
  intro va μ ⟨n₁, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨1, "n"⟩] [] []
    (fun «%result₆» : Int => (isSInt32 «%result₆») ∧ («%result₆» = n₁))
    [(⟨0, "count"⟩, some 1)] [some count₀_ispec] []
    (.allTmp (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 0) (.sub (.var ⟨1, "n"⟩) (.lit 1)))) (.allTmp (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.not (.eq (.tmp 1) (.lit 0)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.app 1 [(.int (.tmp 0))])) (.allTmp (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.app 2 [(.int (.tmp 0)), (.int (.tmp 2))])) (.allTmp (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 3) (.add (.lit 1) (.tmp 2)))) (.allTmp (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.and (.imp (.le (.lit (-2147483648)) (.tmp 3)) (.iff (.not (.eq (.tmp 4) (.lit 0))) (.le (.tmp 3) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 3))) (.iff (.not (.eq (.tmp 4) (.lit 0))) .ff)))) (.and (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.not (.eq (.tmp 4) (.lit 0)))) (.allTmp (.and (.imp (.le (.var ⟨1, "n"⟩) (.lit 0)) (.eq (.tmp 5) (.lit 0))) (.imp (.not (.le (.var ⟨1, "n"⟩) (.lit 0))) (.eq (.tmp 5) (.tmp 3)))) (.app 0 [(.int (.tmp 5))]))))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨count₀_link, trivial⟩) trivial
    (fun r _ h => .intro n₁ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, ((¬ (n₁ ≤ (0 : Int))) → (t0 = (n₁ - (1 : Int)))) → (∀ t1 : Int, ((¬ (n₁ ≤ (0 : Int))) → ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False)))) → (((¬ (n₁ ≤ (0 : Int))) → (¬ (t1 = (0 : Int)))) ∧ (((¬ (n₁ ≤ (0 : Int))) → ((isSInt32 t0) ∧ ((0 ≤ t0) ∧ (t0 ≤ 1000)))) ∧ (∀ t2 : Int, ((¬ (n₁ ≤ (0 : Int))) → ((isSInt32 t2) ∧ (t2 = t0))) → (∀ t3 : Int, ((¬ (n₁ ≤ (0 : Int))) → (t3 = ((1 : Int) + t2))) → (∀ t4 : Int, ((¬ (n₁ ≤ (0 : Int))) → ((((-2147483648 : Int) ≤ t3) → ((¬ (t4 = (0 : Int))) ↔ (t3 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t3)) → ((¬ (t4 = (0 : Int))) ↔ False)))) → (((¬ (n₁ ≤ (0 : Int))) → (¬ (t4 = (0 : Int)))) ∧ (∀ t5 : Int, (((n₁ ≤ (0 : Int)) → (t5 = (0 : Int))) ∧ ((¬ (n₁ ≤ (0 : Int))) → (t5 = t3))) → ((isSInt32 t5) ∧ (t5 = n₁))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₀_correct : count₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [count₀_fn]) (.cons .nil count₀_body) (by simp)

/-- `let sum2 n = ...`, with its contract. -/
def sum2₉_fn : RecFun where
  name := ⟨9, "sum2"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨0, "count"⟩) (.var ⟨7, "n"⟩)) (.app (.var ⟨0, "count"⟩) (.var ⟨7, "n"⟩))) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "count"⟩, count₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) («%result₁₀» : Int), arg0 = .int n₇ ∧ res = .int «%result₁₀» ∧ (isSInt32 «%result₁₀») ∧ («%result₁₀» ≥ 0)
      | _, _, _, _ => False }

/-- The proof obligation of `sum2`. If the proof fails, write one by hand. -/
theorem sum2₉_body : sum2₉_fn.BodyOk .none [sum2₉_fn, count₀_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨7, "n"⟩] [] []
    (fun «%result₁₀» : Int => (isSInt32 «%result₁₀») ∧ («%result₁₀» ≥ 0))
    [(⟨9, "sum2"⟩, none), (⟨0, "count"⟩, some 1)] [none, some count₀_ispec] []
    (.and (.app 3 [(.int (.var ⟨7, "n"⟩))]) (.allTmp (.app 4 [(.int (.var ⟨7, "n"⟩)), (.int (.tmp 0))]) (.and (.app 3 [(.int (.var ⟨7, "n"⟩))]) (.allTmp (.app 4 [(.int (.var ⟨7, "n"⟩)), (.int (.tmp 1))]) (.allTmp (.eq (.tmp 2) (.add (.tmp 0) (.tmp 1))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 2)) (.iff (.not (.eq (.tmp 3) (.lit 0))) (.le (.tmp 2) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 2))) (.iff (.not (.eq (.tmp 3) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 3) (.lit 0))) (.app 0 [(.int (.tmp 2))]))))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, count₀_link, trivial⟩) trivial
    (fun r _ h => .intro n₇ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((((isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ (t0 = n₇)) → (((isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))) ∧ (∀ t1 : Int, ((isSInt32 t1) ∧ (t1 = n₇)) → (∀ t2 : Int, (t2 = (t0 + t1)) → (∀ t3 : Int, ((((-2147483648 : Int) ≤ t2) → ((¬ (t3 = (0 : Int))) ↔ (t2 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t2)) → ((¬ (t3 = (0 : Int))) ↔ False))) → ((¬ (t3 = (0 : Int))) ∧ ((isSInt32 t2) ∧ (t2 ≥ 0))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `sum2` meets its contract: every call of `sum2` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem sum2₉_correct : sum2₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [sum2₉_fn, count₀_fn]) (.cons (.cons .nil count₀_body) sum2₉_body) (by simp)

/-- The contract of `sum2` on integers and lists, for the calls in the proofs by `vc`. -/
def sum2₉_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₇] => (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₇, .int «%result₁₀»] => (isSInt32 «%result₁₀») ∧ («%result₁₀» ≥ 0)
    | _ => False

/-- `sum2₉_ispec` says what the contract of `sum2` says. -/
theorem sum2₉_link : sum2₉_ispec.Link sum2₉_fn.spec := by
  constructor
  · intro vs _ h
    simp only [sum2₉_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [sum2₉_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(sum2 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [sum2₉_fn, count₀_fn] (.app (.var ⟨9, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨9, "sum2"⟩, sum2₉_fn.clos), (⟨0, "count"⟩, count₀_fn.clos)] μ := by
  apply Vc.vc_top [(⟨9, "sum2"⟩, some 1), (⟨0, "count"⟩, none)] [some sum2₉_ispec, none]
    (.app 1 [(.int (.lit 3))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, trivial, trivial⟩) (by exact ⟨sum2₉_link, trivial, trivial⟩) (fun _ _ => trivial)
  kernel_show ((isSInt32 (3 : Int)) ∧ ((0 ≤ (3 : Int)) ∧ ((3 : Int) ≤ 1000)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(sum2 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨9, "sum2"⟩) (.int 3)) (fun _ _ => True) [(⟨9, "sum2"⟩, sum2₉_fn.clos), (⟨0, "count"⟩, count₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [sum2₉_fn, count₀_fn]) (.cons (.cons .nil count₀_body) sum2₉_body) (top1_wp μ)
