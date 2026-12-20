import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let line_comments y = ...`, with its contract. -/
def line_comments₂_fn : RecFun where
  name := ⟨2, "line_comments"⟩
  recursive := false
  x := ⟨0, "y"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.int 10) (.var ⟨0, "y"⟩)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (y₀ : Int), arg0 = .int y₀ ∧ (isSInt32 y₀) ∧ (y₀ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (y₀ : Int) (result₃ : Int), arg0 = .int y₀ ∧ res = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (10 / y₀))
      | _, _, _, _ => False }

/-- The proof obligation of `line_comments`. If the proof fails, write one by hand. -/
theorem line_comments₂_body : line_comments₂_fn.BodyOk .none [line_comments₂_fn] := by
  intro va μ ⟨y₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "y"⟩] [] []
    (fun result₃ : Int => (isSInt32 result₃) ∧ (result₃ = (10 / y₀)))
    [(⟨2, "line_comments"⟩, none)] [none] []
    (.and (.not (.eq (.var ⟨0, "y"⟩) (.lit 0))) (.allTmp (.eq (.tmp 0) (.div (.lit 10) (.var ⟨0, "y"⟩))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro y₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((¬ (y₀ = (0 : Int))) ∧ (∀ t0 : Int, (t0 = (Int.tdiv (10 : Int) y₀)) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ ((isSInt32 t0) ∧ (t0 = (10 / y₀))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `line_comments` meets its contract: every call of `line_comments` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem line_comments₂_correct : line_comments₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [line_comments₂_fn]) (.cons .nil line_comments₂_body) (by simp)

/-- `let comment_after z = ...`, with its contract. -/
def comment_after₆_fn : RecFun where
  name := ⟨6, "comment_after"⟩
  recursive := false
  x := ⟨4, "z"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.int 10) (.var ⟨4, "z"⟩)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨2, "line_comments"⟩, line_comments₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (z₄ : Int), arg0 = .int z₄ ∧ (isSInt32 z₄) ∧ (z₄ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (z₄ : Int) (result₇ : Int), arg0 = .int z₄ ∧ res = .int result₇ ∧ (isSInt32 result₇)
      | _, _, _, _ => False }

/-- The proof obligation of `comment_after`. If the proof fails, write one by hand. -/
theorem comment_after₆_body : comment_after₆_fn.BodyOk .none [comment_after₆_fn, line_comments₂_fn] := by
  intro va μ ⟨z₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨4, "z"⟩] [] []
    (fun result₇ : Int => (isSInt32 result₇))
    [(⟨6, "comment_after"⟩, none), (⟨2, "line_comments"⟩, none)] [none, none] []
    (.and (.not (.eq (.var ⟨4, "z"⟩) (.lit 0))) (.allTmp (.eq (.tmp 0) (.div (.lit 10) (.var ⟨4, "z"⟩))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro z₄ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((¬ (z₄ = (0 : Int))) ∧ (∀ t0 : Int, (t0 = (Int.tdiv (10 : Int) z₄)) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ ((isSInt32 t0)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `comment_after` meets its contract: every call of `comment_after` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem comment_after₆_correct : comment_after₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [comment_after₆_fn, line_comments₂_fn]) (.cons (.cons .nil line_comments₂_body) comment_after₆_body) (by simp)

/-- `let on_prototype x = ...`, with its contract. -/
def on_prototype₁₀_fn : RecFun where
  name := ⟨10, "on_prototype"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .div (.int 10) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨6, "comment_after"⟩, comment_after₆_fn.clos), (⟨2, "line_comments"⟩, line_comments₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (isSInt32 x₈) ∧ (x₈ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) (result₁₁ : Int), arg0 = .int x₈ ∧ res = .int result₁₁ ∧ (isSInt32 result₁₁)
      | _, _, _, _ => False }

/-- The proof obligation of `on_prototype`. If the proof fails, write one by hand. -/
theorem on_prototype₁₀_body : on_prototype₁₀_fn.BodyOk .none [on_prototype₁₀_fn, comment_after₆_fn, line_comments₂_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨8, "x"⟩] [] []
    (fun result₁₁ : Int => (isSInt32 result₁₁))
    [(⟨10, "on_prototype"⟩, none), (⟨6, "comment_after"⟩, none), (⟨2, "line_comments"⟩, none)] [none, none, none] []
    (.and (.not (.eq (.var ⟨8, "x"⟩) (.lit 0))) (.allTmp (.eq (.tmp 0) (.div (.lit 10) (.var ⟨8, "x"⟩))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₈ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((¬ (x₈ = (0 : Int))) ∧ (∀ t0 : Int, (t0 = (Int.tdiv (10 : Int) x₈)) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ ((isSInt32 t0)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `on_prototype` meets its contract: every call of `on_prototype` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem on_prototype₁₀_correct : on_prototype₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [on_prototype₁₀_fn, comment_after₆_fn, line_comments₂_fn]) (.cons (.cons (.cons .nil line_comments₂_body) comment_after₆_body) on_prototype₁₀_body) (by simp)

/-- The contract of `on_prototype` on integers and lists, for the calls in the proofs by `vc`. -/
def on_prototype₁₀_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₈] => (isSInt32 x₈) ∧ (x₈ > 0)
    | _ => False
  post := fun
    | [.int x₈, .int result₁₁] => (isSInt32 result₁₁)
    | _ => False

/-- `on_prototype₁₀_ispec` says what the contract of `on_prototype` says. -/
theorem on_prototype₁₀_link : on_prototype₁₀_ispec.Link on_prototype₁₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [on_prototype₁₀_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [on_prototype₁₀_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `comment_after` on integers and lists, for the calls in the proofs by `vc`. -/
def comment_after₆_ispec : Vc.IntSpec where
  pre := fun
    | [.int z₄] => (isSInt32 z₄) ∧ (z₄ > 0)
    | _ => False
  post := fun
    | [.int z₄, .int result₇] => (isSInt32 result₇)
    | _ => False

/-- `comment_after₆_ispec` says what the contract of `comment_after` says. -/
theorem comment_after₆_link : comment_after₆_ispec.Link comment_after₆_fn.spec := by
  constructor
  · intro vs _ h
    simp only [comment_after₆_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [comment_after₆_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `line_comments` on integers and lists, for the calls in the proofs by `vc`. -/
def line_comments₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int y₀] => (isSInt32 y₀) ∧ (y₀ > 0)
    | _ => False
  post := fun
    | [.int y₀, .int result₃] => (isSInt32 result₃) ∧ (result₃ = (10 / y₀))
    | _ => False

/-- `line_comments₂_ispec` says what the contract of `line_comments` says. -/
theorem line_comments₂_link : line_comments₂_ispec.Link line_comments₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [line_comments₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [line_comments₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let %r = ((let %r = ((on_prototype 0) + (line_comments 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (comment_after 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [on_prototype₁₀_fn, comment_after₆_fn, line_comments₂_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨10, "on_prototype"⟩) (.int 0)) (.app (.var ⟨2, "line_comments"⟩) (.int 0))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨6, "comment_after"⟩) (.int 0))) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨10, "on_prototype"⟩, on_prototype₁₀_fn.clos), (⟨6, "comment_after"⟩, comment_after₆_fn.clos), (⟨2, "line_comments"⟩, line_comments₂_fn.clos)] μ := by
  apply Vc.vc_top [(⟨10, "on_prototype"⟩, some 1), (⟨6, "comment_after"⟩, some 1), (⟨2, "line_comments"⟩, some 1)] [some on_prototype₁₀_ispec, some comment_after₆_ispec, some line_comments₂_ispec]
    (.and (.app 1 [(.int (.lit 0))]) (.allTmp (.app 2 [(.int (.lit 0)), (.int (.tmp 0))]) (.and (.app 5 [(.int (.lit 0))]) (.allTmp (.app 6 [(.int (.lit 0)), (.int (.tmp 1))]) (.allTmp (.eq (.tmp 2) (.add (.tmp 0) (.tmp 1))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 2)) (.iff (.not (.eq (.tmp 3) (.lit 0))) (.le (.tmp 2) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 2))) (.iff (.not (.eq (.tmp 3) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 3) (.lit 0))) (.and (.app 3 [(.int (.lit 0))]) (.allTmp (.app 4 [(.int (.lit 0)), (.int (.tmp 4))]) (.allTmp (.eq (.tmp 5) (.add (.tmp 2) (.tmp 4))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 5)) (.iff (.not (.eq (.tmp 6) (.lit 0))) (.le (.tmp 5) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 5))) (.iff (.not (.eq (.tmp 6) (.lit 0))) .ff))) (.not (.eq (.tmp 6) (.lit 0))))))))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨on_prototype₁₀_link, comment_after₆_link, line_comments₂_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isSInt32 (0 : Int)) ∧ ((0 : Int) > 0)) ∧ (∀ t0 : Int, ((isSInt32 t0)) → (((isSInt32 (0 : Int)) ∧ ((0 : Int) > 0)) ∧ (∀ t1 : Int, ((isSInt32 t1) ∧ (t1 = (10 / (0 : Int)))) → (∀ t2 : Int, (t2 = (t0 + t1)) → (∀ t3 : Int, ((((-2147483648 : Int) ≤ t2) → ((¬ (t3 = (0 : Int))) ↔ (t2 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t2)) → ((¬ (t3 = (0 : Int))) ↔ False))) → ((¬ (t3 = (0 : Int))) ∧ (((isSInt32 (0 : Int)) ∧ ((0 : Int) > 0)) ∧ (∀ t4 : Int, ((isSInt32 t4)) → (∀ t5 : Int, (t5 = (t2 + t4)) → (∀ t6 : Int, ((((-2147483648 : Int) ≤ t5) → ((¬ (t6 = (0 : Int))) ↔ (t5 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t5)) → ((¬ (t6 = (0 : Int))) ↔ False))) → (¬ (t6 = (0 : Int))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let %r = ((let %r = ((on_prototype 0) + (line_comments 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (comment_after 0)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨10, "on_prototype"⟩) (.int 0)) (.app (.var ⟨2, "line_comments"⟩) (.int 0))) (.letin ⟨12, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨6, "comment_after"⟩) (.int 0))) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨10, "on_prototype"⟩, on_prototype₁₀_fn.clos), (⟨6, "comment_after"⟩, comment_after₆_fn.clos), (⟨2, "line_comments"⟩, line_comments₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [on_prototype₁₀_fn, comment_after₆_fn, line_comments₂_fn]) (.cons (.cons (.cons .nil line_comments₂_body) comment_after₆_body) on_prototype₁₀_body) (top1_wp μ)
