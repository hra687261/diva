import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 4 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₅ : Int) (n₀ : Int), arg0 = .int i₅ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 i₅) ∧ ((0 ≤ i₅) ∧ (i₅ ≤ n₀))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₀ : Int) (result₉ : Int), ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ res = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ = n₀) }
  | 16 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₁₇ : Int) (s₁₈ : Int) (n₁₀ : Int), arg0 = .int i₁₇ ∧ arg1 = .int s₁₈ ∧ ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 i₁₇) ∧ (isSInt32 s₁₈) ∧ ((0 ≤ i₁₇) ∧ (i₁₇ ≤ n₁₀)) ∧ (s₁₈ = (2 * i₁₇))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₀ : Int) (result₂₄ : Int), ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ res = .int result₂₄ ∧ (isSInt32 result₂₄) ∧ (result₂₄ = (2 * n₁₀)) }
  | 28 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (n₂₉ : Int) (n₂₅ : Int), arg0 = .int n₂₉ ∧ ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 1000)) ∧ (isSInt32 n₂₉) ∧ ((0 ≤ n₂₉) ∧ (n₂₉ ≤ 1000))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result₃₃ : Int), res = .int result₃₃ ∧ (isSInt32 result₃₃) ∧ (result₃₃ = 0) }
  | 40 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₄₁ : Int) (s₄₂ : Int) (n₃₄ : Int), arg0 = .int i₄₁ ∧ arg1 = .int s₄₂ ∧ ρ.lookup ⟨34, "n"⟩ = some (.int n₃₄) ∧ (isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100)) ∧ (isSInt32 i₄₁) ∧ (isSInt32 s₄₂) ∧ ((0 ≤ i₄₁) ∧ ((i₄₁ ≤ n₃₄) ∧ (s₄₂ = (10 * i₄₁))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₄ : Int) (result₅₇ : Int), ρ.lookup ⟨34, "n"⟩ = some (.int n₃₄) ∧ res = .int result₅₇ ∧ (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄)) }
  | 49 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (j₅₀ : Int) (s₅₁ : Int) (n₃₄ : Int) (i₄₁ : Int), arg0 = .int j₅₀ ∧ arg1 = .int s₅₁ ∧ ρ.lookup ⟨34, "n"⟩ = some (.int n₃₄) ∧ ρ.lookup ⟨41, "i"⟩ = some (.int i₄₁) ∧ (isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100)) ∧ (isSInt32 j₅₀) ∧ (isSInt32 s₅₁) ∧ ((0 ≤ j₅₀) ∧ ((j₅₀ ≤ 10) ∧ ((0 ≤ i₄₁) ∧ ((i₄₁ < n₃₄) ∧ (s₅₁ = ((10 * i₄₁) + j₅₀))))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₄ : Int) (result₅₇ : Int), ρ.lookup ⟨34, "n"⟩ = some (.int n₃₄) ∧ res = .int result₅₇ ∧ (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄)) }
  | 62 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₆₃ : Int) (n₅₈ : Int), arg0 = .int i₆₃ ∧ ρ.lookup ⟨58, "n"⟩ = some (.int n₅₈) ∧ (isSInt32 n₅₈) ∧ (isSInt32 i₆₃) ∧ ((0 ≤ i₆₃) ∧ (i₆₃ ≤ 100))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result : Int), res = .int result ∧ (isSInt32 result) }
  | 77 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (k₇₈ : Int) (s₇₉ : Int), arg0 = .int k₇₈ ∧ arg1 = .int s₇₉ ∧ (isSInt32 k₇₈) ∧ (isSInt32 s₇₉) ∧ ((0 ≤ k₇₈) ∧ ((k₇₈ ≤ 5) ∧ (s₇₉ = (3 * k₇₈))))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result : Int), res = .int result ∧ (isSInt32 result) }
  | _ => none

/-- `let count n = ...`, with its contract. -/
def count₈_fn : RecFun where
  name := ⟨8, "count"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "i"⟩ (.int 0) (.letrec ⟨4, "%loop"⟩ ⟨5, "i"⟩ (.ite (.binop .lt (.var ⟨5, "i"⟩) (.var ⟨0, "n"⟩)) (.letin ⟨7, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨5, "i"⟩) (.int 1)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨7, "i"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨2, "i"⟩ (.var ⟨5, "i"⟩) (.var ⟨2, "i"⟩)))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨1, "i"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) (result₉ : Int), arg0 = .int n₀ ∧ res = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ = n₀)
      | _, _, _, _ => False }

/-- The contract on integers and records of a loop of `count`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop4_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₀, .int i₅] => (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 i₅) ∧ ((0 ≤ i₅) ∧ (i₅ ≤ n₀))
    | _ => False
  post := fun
    | [.int n₀, .int i₅, .int result₉] => (isSInt32 result₉) ∧ (result₉ = n₀)
    | _ => False

/-- `loop4_ispec` says what the contract of the loop says. -/
theorem loop4_link :
    (Vc.LocalSpec.int loop4_ispec).LocalLink loopContracts ⟨4, "%loop"⟩ [⟨0, "n"⟩]
      [.int] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₀], ⟨hn₀, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop4_ispec] at h
      generalize hvs : List.map Value.int [n₀] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, _, rfl, hn₀, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop4_ispec] at hp
      generalize hvs : List.map Value.int [n₀] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        obtain ⟨n₀', r, hn₀', hv, h⟩ := h
        rw [hn₀] at hn₀'
        cases hn₀'
        exact ⟨r, hv, h⟩
      · exact hp.elim
    · intro vs _ h
      match vs with
      | [arg0] =>
        obtain ⟨i₅, n₀', harg0, hn₀', h⟩ := h
        rw [hn₀] at hn₀'
        cases hn₀'
        subst harg0
        exact ⟨⟨⟨_, rfl⟩, trivial⟩, h⟩
      | [] => exact h.elim
      | _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop4_ispec] at hp
      generalize hvs : List.map Value.int [n₀] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, r, hn₀, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `count`. If the proof fails, write one by hand. -/
theorem count₈_body : count₈_fn.BodyOk loopContracts [count₈_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "n"⟩] [] []
    (fun result₉ : Int => (isSInt32 result₉) ∧ (result₉ = n₀))
    [(⟨8, "count"⟩, none)] [none] [.int loop4_ispec] [(⟨4, "%loop"⟩, ⟨1, [⟨0, "n"⟩], [.int], false⟩)]
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.and (.forallInt .tt (.imp (.app 3 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 1))]) (.forallInt (.imp (.lt (.tmp 1) (.var ⟨0, "n"⟩)) (.eq (.tmp 2) (.add (.tmp 1) (.lit 1)))) (.and (.imp (.lt (.tmp 1) (.var ⟨0, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 1) (.var ⟨0, "n"⟩)) (.eq (.tmp 3) (.tmp 2))) (.and (.imp (.lt (.tmp 1) (.var ⟨0, "n"⟩)) (.app 3 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 3))])) (.forallInt (.imp (.lt (.tmp 1) (.var ⟨0, "n"⟩)) (.app 4 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))])) (.forallInt (.imp (.not (.lt (.tmp 1) (.var ⟨0, "n"⟩))) (.eq (.tmp 5) (.tmp 1))) (.forallInt (.and (.imp (.lt (.tmp 1) (.var ⟨0, "n"⟩)) (.eq (.tmp 6) (.tmp 4))) (.imp (.not (.lt (.tmp 1) (.var ⟨0, "n"⟩))) (.eq (.tmp 6) (.tmp 5)))) (.app 4 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 6))])))))))))) (.and (.app 3 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0))]) (.forallInt (.app 4 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))]) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop4_link⟩, trivial⟩)
    (fun r _ h => .intro n₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → ((∀ t1 : Int, True → (((isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 t1) ∧ ((0 ≤ t1) ∧ (t1 ≤ n₀))) → (∀ t2 : Int, ((t1 < n₀) → (t2 = (t1 + (1 : Int)))) → (((t1 < n₀) → (((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int)))) ∧ (∀ t3 : Int, ((t1 < n₀) → (t3 = t2)) → (((t1 < n₀) → ((isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 t3) ∧ ((0 ≤ t3) ∧ (t3 ≤ n₀)))) ∧ (∀ t4 : Int, ((t1 < n₀) → ((isSInt32 t4) ∧ (t4 = n₀))) → (∀ t5 : Int, ((¬ (t1 < n₀)) → (t5 = t1)) → (∀ t6 : Int, (((t1 < n₀) → (t6 = t4)) ∧ ((¬ (t1 < n₀)) → (t6 = t5))) → ((isSInt32 t6) ∧ (t6 = n₀))))))))))) ∧ (((isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 t0) ∧ ((0 ≤ t0) ∧ (t0 ≤ n₀))) ∧ (∀ t1 : Int, ((isSInt32 t1) ∧ (t1 = n₀)) → ((isSInt32 t1) ∧ (t1 = n₀)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `count` meets its contract: every call of `count` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem count₈_correct : count₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [count₈_fn]) (.cons .nil count₈_body) (by simp)

/-- `let twice n = ...`, with its contract. -/
def twice₂₃_fn : RecFun where
  name := ⟨23, "twice"⟩
  recursive := false
  x := ⟨10, "n"⟩
  body := (.letin ⟨11, "s"⟩ (.int 0) (.letin ⟨12, "i"⟩ (.int 0) (.letrec ⟨16, "%loop"⟩ ⟨17, "i"⟩ (.lam ⟨18, "s"⟩ (.ite (.binop .lt (.var ⟨17, "i"⟩) (.var ⟨10, "n"⟩)) (.letin ⟨20, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨18, "s"⟩) (.int 2)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨22, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨17, "i"⟩) (.int 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨22, "i"⟩)) (.var ⟨20, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨13, "i"⟩ (.var ⟨17, "i"⟩) (.letin ⟨14, "s"⟩ (.var ⟨18, "s"⟩) (.var ⟨14, "s"⟩)))))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨12, "i"⟩)) (.var ⟨11, "s"⟩)))))
  ρ := [(⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₀ : Int), arg0 = .int n₁₀ ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₀ : Int) (result₂₄ : Int), arg0 = .int n₁₀ ∧ res = .int result₂₄ ∧ (isSInt32 result₂₄) ∧ (result₂₄ = (2 * n₁₀))
      | _, _, _, _ => False }

/-- The contract on integers and records of a loop of `twice`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop16_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₁₀, .int i₁₇, .int s₁₈] => (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 i₁₇) ∧ (isSInt32 s₁₈) ∧ ((0 ≤ i₁₇) ∧ (i₁₇ ≤ n₁₀)) ∧ (s₁₈ = (2 * i₁₇))
    | _ => False
  post := fun
    | [.int n₁₀, .int i₁₇, .int s₁₈, .int result₂₄] => (isSInt32 result₂₄) ∧ (result₂₄ = (2 * n₁₀))
    | _ => False

/-- `loop16_ispec` says what the contract of the loop says. -/
theorem loop16_link :
    (Vc.LocalSpec.int loop16_ispec).LocalLink loopContracts ⟨16, "%loop"⟩ [⟨10, "n"⟩]
      [.int, .int] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₁₀], ⟨hn₁₀, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop16_ispec] at h
      generalize hvs : List.map Value.int [n₁₀] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, _, _, rfl, rfl, hn₁₀, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop16_ispec] at hp
      generalize hvs : List.map Value.int [n₁₀] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        obtain ⟨n₁₀', r, hn₁₀', hv, h⟩ := h
        rw [hn₁₀] at hn₁₀'
        cases hn₁₀'
        exact ⟨r, hv, h⟩
      · exact hp.elim
    · intro vs _ h
      match vs with
      | [arg0, arg1] =>
        obtain ⟨i₁₇, s₁₈, n₁₀', harg0, harg1, hn₁₀', h⟩ := h
        rw [hn₁₀] at hn₁₀'
        cases hn₁₀'
        subst harg0 harg1
        exact ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩, h⟩
      | [] => exact h.elim
      | [_] => exact h.elim
      | _ :: _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop16_ispec] at hp
      generalize hvs : List.map Value.int [n₁₀] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, r, hn₁₀, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₂₃_body : twice₂₃_fn.BodyOk loopContracts [twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₁₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨10, "n"⟩] [] []
    (fun result₂₄ : Int => (isSInt32 result₂₄) ∧ (result₂₄ = (2 * n₁₀)))
    [(⟨23, "twice"⟩, none), (⟨8, "count"⟩, none)] [none, none] [.int loop16_ispec] [(⟨16, "%loop"⟩, ⟨2, [⟨10, "n"⟩], [.int, .int], false⟩)]
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.and (.forallInt .tt (.forallInt .tt (.imp (.app 5 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 3))]) (.forallInt (.imp (.lt (.tmp 2) (.var ⟨10, "n"⟩)) (.eq (.tmp 4) (.add (.tmp 3) (.lit 2)))) (.and (.imp (.lt (.tmp 2) (.var ⟨10, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 2) (.var ⟨10, "n"⟩)) (.eq (.tmp 5) (.tmp 4))) (.forallInt (.imp (.lt (.tmp 2) (.var ⟨10, "n"⟩)) (.eq (.tmp 6) (.add (.tmp 2) (.lit 1)))) (.and (.imp (.lt (.tmp 2) (.var ⟨10, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 6)) (.le (.tmp 6) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 2) (.var ⟨10, "n"⟩)) (.eq (.tmp 7) (.tmp 6))) (.and (.imp (.lt (.tmp 2) (.var ⟨10, "n"⟩)) (.app 5 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 7)), (.int (.tmp 5))])) (.forallInt (.imp (.lt (.tmp 2) (.var ⟨10, "n"⟩)) (.app 6 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 7)), (.int (.tmp 5)), (.int (.tmp 8))])) (.forallInt (.imp (.not (.lt (.tmp 2) (.var ⟨10, "n"⟩))) (.eq (.tmp 9) (.tmp 2))) (.forallInt (.imp (.not (.lt (.tmp 2) (.var ⟨10, "n"⟩))) (.eq (.tmp 10) (.tmp 3))) (.forallInt (.and (.imp (.lt (.tmp 2) (.var ⟨10, "n"⟩)) (.eq (.tmp 11) (.tmp 8))) (.imp (.not (.lt (.tmp 2) (.var ⟨10, "n"⟩))) (.eq (.tmp 11) (.tmp 10)))) (.app 6 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 3)), (.int (.tmp 11))]))))))))))))))) (.and (.app 5 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0))]) (.forallInt (.app 6 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0)), (.int (.tmp 2))]) (.app 0 [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop16_link⟩, trivial⟩)
    (fun r _ h => .intro n₁₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((∀ t2 : Int, True → (∀ t3 : Int, True → (((isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 t2) ∧ (isSInt32 t3) ∧ ((0 ≤ t2) ∧ (t2 ≤ n₁₀)) ∧ (t3 = (2 * t2))) → (∀ t4 : Int, ((t2 < n₁₀) → (t4 = (t3 + (2 : Int)))) → (((t2 < n₁₀) → (((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int)))) ∧ (∀ t5 : Int, ((t2 < n₁₀) → (t5 = t4)) → (∀ t6 : Int, ((t2 < n₁₀) → (t6 = (t2 + (1 : Int)))) → (((t2 < n₁₀) → (((-2147483648 : Int) ≤ t6) ∧ (t6 ≤ (2147483647 : Int)))) ∧ (∀ t7 : Int, ((t2 < n₁₀) → (t7 = t6)) → (((t2 < n₁₀) → ((isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 t7) ∧ (isSInt32 t5) ∧ ((0 ≤ t7) ∧ (t7 ≤ n₁₀)) ∧ (t5 = (2 * t7)))) ∧ (∀ t8 : Int, ((t2 < n₁₀) → ((isSInt32 t8) ∧ (t8 = (2 * n₁₀)))) → (∀ t9 : Int, ((¬ (t2 < n₁₀)) → (t9 = t2)) → (∀ t10 : Int, ((¬ (t2 < n₁₀)) → (t10 = t3)) → (∀ t11 : Int, (((t2 < n₁₀) → (t11 = t8)) ∧ ((¬ (t2 < n₁₀)) → (t11 = t10))) → ((isSInt32 t11) ∧ (t11 = (2 * n₁₀))))))))))))))))) ∧ (((isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 t1) ∧ (isSInt32 t0) ∧ ((0 ≤ t1) ∧ (t1 ≤ n₁₀)) ∧ (t0 = (2 * t1))) ∧ (∀ t2 : Int, ((isSInt32 t2) ∧ (t2 = (2 * n₁₀))) → ((isSInt32 t2) ∧ (t2 = (2 * n₁₀)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₃_correct : twice₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₃_fn, count₈_fn]) (.cons (.cons .nil count₈_body) twice₂₃_body) (by simp)

/-- `let down n = ...`, with its contract. -/
def down₃₂_fn : RecFun where
  name := ⟨32, "down"⟩
  recursive := false
  x := ⟨25, "n"⟩
  body := (.letrec ⟨28, "%loop"⟩ ⟨29, "n"⟩ (.ite (.binop .gt (.var ⟨29, "n"⟩) (.int 0)) (.letin ⟨31, "n"⟩ (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨29, "n"⟩) (.int 1)) (.letin ⟨30, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨28, "%loop"⟩) (.var ⟨31, "n"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨26, "n"⟩ (.var ⟨29, "n"⟩) (.var ⟨26, "n"⟩)))) (.app (.var ⟨28, "%loop"⟩) (.var ⟨25, "n"⟩)))
  ρ := [(⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂₅ : Int), arg0 = .int n₂₅ ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂₅ : Int) (result₃₃ : Int), arg0 = .int n₂₅ ∧ res = .int result₃₃ ∧ (isSInt32 result₃₃) ∧ (result₃₃ = 0)
      | _, _, _, _ => False }

/-- The contract on integers and records of a loop of `down`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop28_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₂₅, .int n₂₉] => (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 1000)) ∧ (isSInt32 n₂₉) ∧ ((0 ≤ n₂₉) ∧ (n₂₉ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₂₅, .int n₂₉, .int result₃₃] => (isSInt32 result₃₃) ∧ (result₃₃ = 0)
    | _ => False

/-- `loop28_ispec` says what the contract of the loop says. -/
theorem loop28_link :
    (Vc.LocalSpec.int loop28_ispec).LocalLink loopContracts ⟨28, "%loop"⟩ [⟨25, "n"⟩]
      [.int] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₂₅], ⟨hn₂₅, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop28_ispec] at h
      generalize hvs : List.map Value.int [n₂₅] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, _, rfl, hn₂₅, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop28_ispec] at hp
      generalize hvs : List.map Value.int [n₂₅] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        obtain ⟨r, hv, h⟩ := h
        exact ⟨r, hv, h⟩
      · exact hp.elim
    · intro vs _ h
      match vs with
      | [arg0] =>
        obtain ⟨n₂₉, n₂₅', harg0, hn₂₅', h⟩ := h
        rw [hn₂₅] at hn₂₅'
        cases hn₂₅'
        subst harg0
        exact ⟨⟨⟨_, rfl⟩, trivial⟩, h⟩
      | [] => exact h.elim
      | _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop28_ispec] at hp
      generalize hvs : List.map Value.int [n₂₅] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨r, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `down`. If the proof fails, write one by hand. -/
theorem down₃₂_body : down₃₂_fn.BodyOk loopContracts [down₃₂_fn, twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₂₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨25, "n"⟩] [] []
    (fun result₃₃ : Int => (isSInt32 result₃₃) ∧ (result₃₃ = 0))
    [(⟨32, "down"⟩, none), (⟨23, "twice"⟩, none), (⟨8, "count"⟩, none)] [none, none, none] [.int loop28_ispec] [(⟨28, "%loop"⟩, ⟨3, [⟨25, "n"⟩], [.int], false⟩)]
    (.and (.forallInt .tt (.imp (.app 7 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 0))]) (.forallInt (.imp (.lt (.lit 0) (.tmp 0)) (.eq (.tmp 1) (.sub (.tmp 0) (.lit 1)))) (.and (.imp (.lt (.lit 0) (.tmp 0)) (.and (.le (.lit (-2147483648)) (.tmp 1)) (.le (.tmp 1) (.lit 2147483647)))) (.forallInt (.imp (.lt (.lit 0) (.tmp 0)) (.eq (.tmp 2) (.tmp 1))) (.and (.imp (.lt (.lit 0) (.tmp 0)) (.app 7 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 2))])) (.forallInt (.imp (.lt (.lit 0) (.tmp 0)) (.app 8 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 3))])) (.forallInt (.imp (.not (.lt (.lit 0) (.tmp 0))) (.eq (.tmp 4) (.tmp 0))) (.forallInt (.and (.imp (.lt (.lit 0) (.tmp 0)) (.eq (.tmp 5) (.tmp 3))) (.imp (.not (.lt (.lit 0) (.tmp 0))) (.eq (.tmp 5) (.tmp 4)))) (.app 8 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 5))])))))))))) (.and (.app 7 [(.int (.var ⟨25, "n"⟩)), (.int (.var ⟨25, "n"⟩))]) (.forallInt (.app 8 [(.int (.var ⟨25, "n"⟩)), (.int (.var ⟨25, "n"⟩)), (.int (.tmp 0))]) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop28_link⟩, trivial⟩)
    (fun r _ h => .intro n₂₅ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((∀ t0 : Int, True → (((isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 1000)) ∧ (isSInt32 t0) ∧ ((0 ≤ t0) ∧ (t0 ≤ 1000))) → (∀ t1 : Int, (((0 : Int) < t0) → (t1 = (t0 - (1 : Int)))) → ((((0 : Int) < t0) → (((-2147483648 : Int) ≤ t1) ∧ (t1 ≤ (2147483647 : Int)))) ∧ (∀ t2 : Int, (((0 : Int) < t0) → (t2 = t1)) → ((((0 : Int) < t0) → ((isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 1000)) ∧ (isSInt32 t2) ∧ ((0 ≤ t2) ∧ (t2 ≤ 1000)))) ∧ (∀ t3 : Int, (((0 : Int) < t0) → ((isSInt32 t3) ∧ (t3 = 0))) → (∀ t4 : Int, ((¬ ((0 : Int) < t0)) → (t4 = t0)) → (∀ t5 : Int, ((((0 : Int) < t0) → (t5 = t3)) ∧ ((¬ ((0 : Int) < t0)) → (t5 = t4))) → ((isSInt32 t5) ∧ (t5 = 0))))))))))) ∧ (((isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 1000)) ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 1000))) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ (t0 = 0)) → ((isSInt32 t0) ∧ (t0 = 0))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `down` meets its contract: every call of `down` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem down₃₂_correct : down₃₂_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [down₃₂_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) down₃₂_body) (by simp)

/-- `let tens n = ...`, with its contract. -/
def tens₅₆_fn : RecFun where
  name := ⟨56, "tens"⟩
  recursive := false
  x := ⟨34, "n"⟩
  body := (.letin ⟨35, "s"⟩ (.int 0) (.letin ⟨36, "i"⟩ (.int 0) (.letrec ⟨40, "%loop"⟩ ⟨41, "i"⟩ (.lam ⟨42, "s"⟩ (.ite (.binop .lt (.var ⟨41, "i"⟩) (.var ⟨34, "n"⟩)) (.letin ⟨43, "j"⟩ (.int 0) (.letrec ⟨49, "%loop"⟩ ⟨50, "j"⟩ (.lam ⟨51, "s"⟩ (.ite (.binop .lt (.var ⟨50, "j"⟩) (.int 10)) (.letin ⟨53, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨51, "s"⟩) (.int 1)) (.letin ⟨52, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨55, "j"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨50, "j"⟩) (.int 1)) (.letin ⟨54, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨49, "%loop"⟩) (.var ⟨55, "j"⟩)) (.var ⟨53, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨44, "j"⟩ (.var ⟨50, "j"⟩) (.letin ⟨45, "s"⟩ (.var ⟨51, "s"⟩) (.letin ⟨47, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨41, "i"⟩) (.int 1)) (.letin ⟨46, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨40, "%loop"⟩) (.var ⟨47, "i"⟩)) (.var ⟨45, "s"⟩)))))))) (.app (.app (.var ⟨49, "%loop"⟩) (.var ⟨43, "j"⟩)) (.var ⟨42, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨37, "i"⟩ (.var ⟨41, "i"⟩) (.letin ⟨38, "s"⟩ (.var ⟨42, "s"⟩) (.var ⟨38, "s"⟩)))))) (.app (.app (.var ⟨40, "%loop"⟩) (.var ⟨36, "i"⟩)) (.var ⟨35, "s"⟩)))))
  ρ := [(⟨32, "down"⟩, down₃₂_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₄ : Int), arg0 = .int n₃₄ ∧ (isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₄ : Int) (result₅₇ : Int), arg0 = .int n₃₄ ∧ res = .int result₅₇ ∧ (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄))
      | _, _, _, _ => False }

/-- The contract on integers and records of a loop of `tens`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop40_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₃₄, .int i₄₁, .int s₄₂] => (isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100)) ∧ (isSInt32 i₄₁) ∧ (isSInt32 s₄₂) ∧ ((0 ≤ i₄₁) ∧ ((i₄₁ ≤ n₃₄) ∧ (s₄₂ = (10 * i₄₁))))
    | _ => False
  post := fun
    | [.int n₃₄, .int i₄₁, .int s₄₂, .int result₅₇] => (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄))
    | _ => False

/-- `loop40_ispec` says what the contract of the loop says. -/
theorem loop40_link :
    (Vc.LocalSpec.int loop40_ispec).LocalLink loopContracts ⟨40, "%loop"⟩ [⟨34, "n"⟩]
      [.int, .int] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₃₄], ⟨hn₃₄, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop40_ispec] at h
      generalize hvs : List.map Value.int [n₃₄] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, _, _, rfl, rfl, hn₃₄, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop40_ispec] at hp
      generalize hvs : List.map Value.int [n₃₄] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        obtain ⟨n₃₄', r, hn₃₄', hv, h⟩ := h
        rw [hn₃₄] at hn₃₄'
        cases hn₃₄'
        exact ⟨r, hv, h⟩
      · exact hp.elim
    · intro vs _ h
      match vs with
      | [arg0, arg1] =>
        obtain ⟨i₄₁, s₄₂, n₃₄', harg0, harg1, hn₃₄', h⟩ := h
        rw [hn₃₄] at hn₃₄'
        cases hn₃₄'
        subst harg0 harg1
        exact ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩, h⟩
      | [] => exact h.elim
      | [_] => exact h.elim
      | _ :: _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop40_ispec] at hp
      generalize hvs : List.map Value.int [n₃₄] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, r, hn₃₄, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The contract on integers and records of a loop of `tens`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop49_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₃₄, .int i₄₁, .int j₅₀, .int s₅₁] => (isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100)) ∧ (isSInt32 j₅₀) ∧ (isSInt32 s₅₁) ∧ ((0 ≤ j₅₀) ∧ ((j₅₀ ≤ 10) ∧ ((0 ≤ i₄₁) ∧ ((i₄₁ < n₃₄) ∧ (s₅₁ = ((10 * i₄₁) + j₅₀))))))
    | _ => False
  post := fun
    | [.int n₃₄, .int i₄₁, .int j₅₀, .int s₅₁, .int result₅₇] => (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄))
    | _ => False

/-- `loop49_ispec` says what the contract of the loop says. -/
theorem loop49_link :
    (Vc.LocalSpec.int loop49_ispec).LocalLink loopContracts ⟨49, "%loop"⟩ [⟨34, "n"⟩, ⟨41, "i"⟩]
      [.int, .int] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₃₄, i₄₁], ⟨hn₃₄, hi₄₁, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop49_ispec] at h
      generalize hvs : List.map Value.int [n₃₄, i₄₁] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl, rfl⟩ := hvs
        exact ⟨_, _, _, _, rfl, rfl, hn₃₄, hi₄₁, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop49_ispec] at hp
      generalize hvs : List.map Value.int [n₃₄, i₄₁] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl, rfl⟩ := hvs
        obtain ⟨n₃₄', r, hn₃₄', hv, h⟩ := h
        rw [hn₃₄] at hn₃₄'
        cases hn₃₄'
        exact ⟨r, hv, h⟩
      · exact hp.elim
    · intro vs _ h
      match vs with
      | [arg0, arg1] =>
        obtain ⟨j₅₀, s₅₁, n₃₄', i₄₁', harg0, harg1, hn₃₄', hi₄₁', h⟩ := h
        rw [hn₃₄] at hn₃₄'
        cases hn₃₄'
        rw [hi₄₁] at hi₄₁'
        cases hi₄₁'
        subst harg0 harg1
        exact ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩, h⟩
      | [] => exact h.elim
      | [_] => exact h.elim
      | _ :: _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop49_ispec] at hp
      generalize hvs : List.map Value.int [n₃₄, i₄₁] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl, rfl⟩ := hvs
        exact ⟨_, r, hn₃₄, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | [_], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₅₆_body : tens₅₆_fn.BodyOk loopContracts [tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₃₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨34, "n"⟩] [] []
    (fun result₅₇ : Int => (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄)))
    [(⟨56, "tens"⟩, none), (⟨32, "down"⟩, none), (⟨23, "twice"⟩, none), (⟨8, "count"⟩, none)] [none, none, none, none] [.int loop40_ispec, .int loop49_ispec] [(⟨40, "%loop"⟩, ⟨4, [⟨34, "n"⟩], [.int, .int], false⟩), (⟨49, "%loop"⟩, ⟨5, [⟨34, "n"⟩, ⟨41, "i"⟩], [.int, .int], false⟩)]
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.and (.forallInt .tt (.forallInt .tt (.imp (.app 9 [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 3))]) (.forallInt (.imp (.lt (.tmp 2) (.var ⟨34, "n"⟩)) (.eq (.tmp 4) (.lit 0))) (.and (.imp (.lt (.tmp 2) (.var ⟨34, "n"⟩)) (.forallInt .tt (.forallInt .tt (.imp (.app 11 [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 5)), (.int (.tmp 6))]) (.forallInt (.imp (.lt (.tmp 5) (.lit 10)) (.eq (.tmp 7) (.add (.tmp 6) (.lit 1)))) (.and (.imp (.lt (.tmp 5) (.lit 10)) (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 5) (.lit 10)) (.eq (.tmp 8) (.tmp 7))) (.forallInt (.imp (.lt (.tmp 5) (.lit 10)) (.eq (.tmp 9) (.add (.tmp 5) (.lit 1)))) (.and (.imp (.lt (.tmp 5) (.lit 10)) (.and (.le (.lit (-2147483648)) (.tmp 9)) (.le (.tmp 9) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 5) (.lit 10)) (.eq (.tmp 10) (.tmp 9))) (.and (.imp (.lt (.tmp 5) (.lit 10)) (.app 11 [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 10)), (.int (.tmp 8))])) (.forallInt (.imp (.lt (.tmp 5) (.lit 10)) (.app 12 [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 10)), (.int (.tmp 8)), (.int (.tmp 11))])) (.forallInt (.imp (.not (.lt (.tmp 5) (.lit 10))) (.eq (.tmp 12) (.tmp 5))) (.forallInt (.imp (.not (.lt (.tmp 5) (.lit 10))) (.eq (.tmp 13) (.tmp 6))) (.forallInt (.imp (.not (.lt (.tmp 5) (.lit 10))) (.eq (.tmp 14) (.add (.tmp 2) (.lit 1)))) (.and (.imp (.not (.lt (.tmp 5) (.lit 10))) (.and (.le (.lit (-2147483648)) (.tmp 14)) (.le (.tmp 14) (.lit 2147483647)))) (.forallInt (.imp (.not (.lt (.tmp 5) (.lit 10))) (.eq (.tmp 15) (.tmp 14))) (.and (.imp (.not (.lt (.tmp 5) (.lit 10))) (.app 9 [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 15)), (.int (.tmp 13))])) (.forallInt (.imp (.not (.lt (.tmp 5) (.lit 10))) (.app 10 [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 15)), (.int (.tmp 13)), (.int (.tmp 16))])) (.forallInt (.and (.imp (.lt (.tmp 5) (.lit 10)) (.eq (.tmp 17) (.tmp 11))) (.imp (.not (.lt (.tmp 5) (.lit 10))) (.eq (.tmp 17) (.tmp 16)))) (.app 12 [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 5)), (.int (.tmp 6)), (.int (.tmp 17))]))))))))))))))))))))) (.and (.imp (.lt (.tmp 2) (.var ⟨34, "n"⟩)) (.app 11 [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 4)), (.int (.tmp 3))])) (.forallInt (.imp (.lt (.tmp 2) (.var ⟨34, "n"⟩)) (.app 12 [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 4)), (.int (.tmp 3)), (.int (.tmp 5))])) (.forallInt (.imp (.not (.lt (.tmp 2) (.var ⟨34, "n"⟩))) (.eq (.tmp 6) (.tmp 2))) (.forallInt (.imp (.not (.lt (.tmp 2) (.var ⟨34, "n"⟩))) (.eq (.tmp 7) (.tmp 3))) (.forallInt (.and (.imp (.lt (.tmp 2) (.var ⟨34, "n"⟩)) (.eq (.tmp 8) (.tmp 5))) (.imp (.not (.lt (.tmp 2) (.var ⟨34, "n"⟩))) (.eq (.tmp 8) (.tmp 7)))) (.app 10 [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 3)), (.int (.tmp 8))]))))))))))) (.and (.app 9 [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0))]) (.forallInt (.app 10 [(.int (.var ⟨34, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0)), (.int (.tmp 2))]) (.app 0 [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop40_link⟩, ⟨by decide, _, rfl, rfl, loop49_link⟩, trivial⟩)
    (fun r _ h => .intro n₃₄ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((∀ t2 : Int, True → (∀ t3 : Int, True → (((isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100)) ∧ (isSInt32 t2) ∧ (isSInt32 t3) ∧ ((0 ≤ t2) ∧ ((t2 ≤ n₃₄) ∧ (t3 = (10 * t2))))) → (∀ t4 : Int, ((t2 < n₃₄) → (t4 = (0 : Int))) → (((t2 < n₃₄) → (∀ t5 : Int, True → (∀ t6 : Int, True → (((isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100)) ∧ (isSInt32 t5) ∧ (isSInt32 t6) ∧ ((0 ≤ t5) ∧ ((t5 ≤ 10) ∧ ((0 ≤ t2) ∧ ((t2 < n₃₄) ∧ (t6 = ((10 * t2) + t5))))))) → (∀ t7 : Int, ((t5 < (10 : Int)) → (t7 = (t6 + (1 : Int)))) → (((t5 < (10 : Int)) → (((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int)))) ∧ (∀ t8 : Int, ((t5 < (10 : Int)) → (t8 = t7)) → (∀ t9 : Int, ((t5 < (10 : Int)) → (t9 = (t5 + (1 : Int)))) → (((t5 < (10 : Int)) → (((-2147483648 : Int) ≤ t9) ∧ (t9 ≤ (2147483647 : Int)))) ∧ (∀ t10 : Int, ((t5 < (10 : Int)) → (t10 = t9)) → (((t5 < (10 : Int)) → ((isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100)) ∧ (isSInt32 t10) ∧ (isSInt32 t8) ∧ ((0 ≤ t10) ∧ ((t10 ≤ 10) ∧ ((0 ≤ t2) ∧ ((t2 < n₃₄) ∧ (t8 = ((10 * t2) + t10)))))))) ∧ (∀ t11 : Int, ((t5 < (10 : Int)) → ((isSInt32 t11) ∧ (t11 = (10 * n₃₄)))) → (∀ t12 : Int, ((¬ (t5 < (10 : Int))) → (t12 = t5)) → (∀ t13 : Int, ((¬ (t5 < (10 : Int))) → (t13 = t6)) → (∀ t14 : Int, ((¬ (t5 < (10 : Int))) → (t14 = (t2 + (1 : Int)))) → (((¬ (t5 < (10 : Int))) → (((-2147483648 : Int) ≤ t14) ∧ (t14 ≤ (2147483647 : Int)))) ∧ (∀ t15 : Int, ((¬ (t5 < (10 : Int))) → (t15 = t14)) → (((¬ (t5 < (10 : Int))) → ((isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100)) ∧ (isSInt32 t15) ∧ (isSInt32 t13) ∧ ((0 ≤ t15) ∧ ((t15 ≤ n₃₄) ∧ (t13 = (10 * t15)))))) ∧ (∀ t16 : Int, ((¬ (t5 < (10 : Int))) → ((isSInt32 t16) ∧ (t16 = (10 * n₃₄)))) → (∀ t17 : Int, (((t5 < (10 : Int)) → (t17 = t11)) ∧ ((¬ (t5 < (10 : Int))) → (t17 = t16))) → ((isSInt32 t17) ∧ (t17 = (10 * n₃₄))))))))))))))))))))))) ∧ (((t2 < n₃₄) → ((isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100)) ∧ (isSInt32 t4) ∧ (isSInt32 t3) ∧ ((0 ≤ t4) ∧ ((t4 ≤ 10) ∧ ((0 ≤ t2) ∧ ((t2 < n₃₄) ∧ (t3 = ((10 * t2) + t4)))))))) ∧ (∀ t5 : Int, ((t2 < n₃₄) → ((isSInt32 t5) ∧ (t5 = (10 * n₃₄)))) → (∀ t6 : Int, ((¬ (t2 < n₃₄)) → (t6 = t2)) → (∀ t7 : Int, ((¬ (t2 < n₃₄)) → (t7 = t3)) → (∀ t8 : Int, (((t2 < n₃₄) → (t8 = t5)) ∧ ((¬ (t2 < n₃₄)) → (t8 = t7))) → ((isSInt32 t8) ∧ (t8 = (10 * n₃₄))))))))))))) ∧ (((isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100)) ∧ (isSInt32 t1) ∧ (isSInt32 t0) ∧ ((0 ≤ t1) ∧ ((t1 ≤ n₃₄) ∧ (t0 = (10 * t1))))) ∧ (∀ t2 : Int, ((isSInt32 t2) ∧ (t2 = (10 * n₃₄))) → ((isSInt32 t2) ∧ (t2 = (10 * n₃₄)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₅₆_correct : tens₅₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) down₃₂_body) tens₅₆_body) (by simp)

/-- `let steps n = ...`, without a contract: it gets the empty contract. Its proof
    says that `steps` doesn't fail on integers. -/
def steps₆₆_fn : RecFun where
  name := ⟨66, "steps"⟩
  recursive := false
  x := ⟨58, "n"⟩
  body := (.letin ⟨59, "i"⟩ (.int 0) (.letrec ⟨62, "%loop"⟩ ⟨63, "i"⟩ (.ite (.ite (.binop .lt (.var ⟨63, "i"⟩) (.var ⟨58, "n"⟩)) (.binop .lt (.var ⟨63, "i"⟩) (.int 100)) (.bool false)) (.letin ⟨65, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨63, "i"⟩) (.int 1)) (.letin ⟨64, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨62, "%loop"⟩) (.var ⟨65, "i"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨60, "i"⟩ (.var ⟨63, "i"⟩) (.var ⟨60, "i"⟩)))) (.app (.var ⟨62, "%loop"⟩) (.var ⟨59, "i"⟩))))
  ρ := [(⟨56, "tens"⟩, tens₅₆_fn.clos), (⟨32, "down"⟩, down₃₂_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₅₈ : Int), arg0 = .int n₅₈ ∧ (isSInt32 n₅₈)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅₈ : Int) (result : Int), arg0 = .int n₅₈ ∧ res = .int result ∧ (isSInt32 result)
      | _, _, _, _ => False }

/-- The contract on integers and records of a loop of `steps`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop62_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₅₈, .int i₆₃] => (isSInt32 n₅₈) ∧ (isSInt32 i₆₃) ∧ ((0 ≤ i₆₃) ∧ (i₆₃ ≤ 100))
    | _ => False
  post := fun
    | [.int n₅₈, .int i₆₃, .int result] => (isSInt32 result)
    | _ => False

/-- `loop62_ispec` says what the contract of the loop says. -/
theorem loop62_link :
    (Vc.LocalSpec.int loop62_ispec).LocalLink loopContracts ⟨62, "%loop"⟩ [⟨58, "n"⟩]
      [.int] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₅₈], ⟨hn₅₈, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop62_ispec] at h
      generalize hvs : List.map Value.int [n₅₈] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, _, rfl, hn₅₈, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop62_ispec] at hp
      generalize hvs : List.map Value.int [n₅₈] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        obtain ⟨r, hv, h⟩ := h
        exact ⟨r, hv, h⟩
      · exact hp.elim
    · intro vs _ h
      match vs with
      | [arg0] =>
        obtain ⟨i₆₃, n₅₈', harg0, hn₅₈', h⟩ := h
        rw [hn₅₈] at hn₅₈'
        cases hn₅₈'
        subst harg0
        exact ⟨⟨⟨_, rfl⟩, trivial⟩, h⟩
      | [] => exact h.elim
      | _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop62_ispec] at hp
      generalize hvs : List.map Value.int [n₅₈] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨r, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `steps`. If the proof fails, write one by hand. -/
theorem steps₆₆_body : steps₆₆_fn.BodyOk loopContracts [steps₆₆_fn, tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₅₈, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨58, "n"⟩] [] []
    (fun result : Int => (isSInt32 result))
    [(⟨66, "steps"⟩, none), (⟨56, "tens"⟩, none), (⟨32, "down"⟩, none), (⟨23, "twice"⟩, none), (⟨8, "count"⟩, none)] [none, none, none, none, none] [.int loop62_ispec] [(⟨62, "%loop"⟩, ⟨5, [⟨58, "n"⟩], [.int], false⟩)]
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.and (.forallInt .tt (.imp (.app 11 [(.int (.var ⟨58, "n"⟩)), (.int (.tmp 1))]) (.forallInt (.imp (.and (.lt (.tmp 1) (.var ⟨58, "n"⟩)) (.lt (.tmp 1) (.lit 100))) (.eq (.tmp 2) (.add (.tmp 1) (.lit 1)))) (.and (.imp (.and (.lt (.tmp 1) (.var ⟨58, "n"⟩)) (.lt (.tmp 1) (.lit 100))) (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647)))) (.forallInt (.imp (.and (.lt (.tmp 1) (.var ⟨58, "n"⟩)) (.lt (.tmp 1) (.lit 100))) (.eq (.tmp 3) (.tmp 2))) (.and (.imp (.and (.lt (.tmp 1) (.var ⟨58, "n"⟩)) (.lt (.tmp 1) (.lit 100))) (.app 11 [(.int (.var ⟨58, "n"⟩)), (.int (.tmp 3))])) (.forallInt (.imp (.and (.lt (.tmp 1) (.var ⟨58, "n"⟩)) (.lt (.tmp 1) (.lit 100))) (.app 12 [(.int (.var ⟨58, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))])) (.forallInt (.imp (.not (.and (.lt (.tmp 1) (.var ⟨58, "n"⟩)) (.lt (.tmp 1) (.lit 100)))) (.eq (.tmp 5) (.tmp 1))) (.forallInt (.and (.imp (.and (.lt (.tmp 1) (.var ⟨58, "n"⟩)) (.lt (.tmp 1) (.lit 100))) (.eq (.tmp 6) (.tmp 4))) (.imp (.not (.and (.lt (.tmp 1) (.var ⟨58, "n"⟩)) (.lt (.tmp 1) (.lit 100)))) (.eq (.tmp 6) (.tmp 5)))) (.app 12 [(.int (.var ⟨58, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 6))])))))))))) (.and (.app 11 [(.int (.var ⟨58, "n"⟩)), (.int (.tmp 0))]) (.forallInt (.app 12 [(.int (.var ⟨58, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))]) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop62_link⟩, trivial⟩)
    (fun r _ h => .intro n₅₈ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → ((∀ t1 : Int, True → (((isSInt32 n₅₈) ∧ (isSInt32 t1) ∧ ((0 ≤ t1) ∧ (t1 ≤ 100))) → (∀ t2 : Int, (((t1 < n₅₈) ∧ (t1 < (100 : Int))) → (t2 = (t1 + (1 : Int)))) → ((((t1 < n₅₈) ∧ (t1 < (100 : Int))) → (((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int)))) ∧ (∀ t3 : Int, (((t1 < n₅₈) ∧ (t1 < (100 : Int))) → (t3 = t2)) → ((((t1 < n₅₈) ∧ (t1 < (100 : Int))) → ((isSInt32 n₅₈) ∧ (isSInt32 t3) ∧ ((0 ≤ t3) ∧ (t3 ≤ 100)))) ∧ (∀ t4 : Int, (((t1 < n₅₈) ∧ (t1 < (100 : Int))) → ((isSInt32 t4))) → (∀ t5 : Int, ((¬ ((t1 < n₅₈) ∧ (t1 < (100 : Int)))) → (t5 = t1)) → (∀ t6 : Int, ((((t1 < n₅₈) ∧ (t1 < (100 : Int))) → (t6 = t4)) ∧ ((¬ ((t1 < n₅₈) ∧ (t1 < (100 : Int)))) → (t6 = t5))) → ((isSInt32 t6))))))))))) ∧ (((isSInt32 n₅₈) ∧ (isSInt32 t0) ∧ ((0 ≤ t0) ∧ (t0 ≤ 100))) ∧ (∀ t1 : Int, ((isSInt32 t1)) → ((isSInt32 t1)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `steps` meets its contract: every call of `steps` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem steps₆₆_correct : steps₆₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [steps₆₆_fn, tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) down₃₂_body) tens₅₆_body) steps₆₆_body) (by simp)

/-- The contract of `steps` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def steps₆₆_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₅₈] => (isSInt32 n₅₈)
    | _ => False
  post := fun
    | [.int n₅₈, .int result] => (isSInt32 result)
    | _ => False

/-- `steps₆₆_ispec` says what the contract of `steps` says. -/
theorem steps₆₆_link : steps₆₆_ispec.Link steps₆₆_fn.spec := by
  constructor
  · intro vs _ h
    simp only [steps₆₆_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [steps₆₆_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `tens` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def tens₅₆_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₃₄] => (isSInt32 n₃₄) ∧ ((0 ≤ n₃₄) ∧ (n₃₄ ≤ 100))
    | _ => False
  post := fun
    | [.int n₃₄, .int result₅₇] => (isSInt32 result₅₇) ∧ (result₅₇ = (10 * n₃₄))
    | _ => False

/-- `tens₅₆_ispec` says what the contract of `tens` says. -/
theorem tens₅₆_link : tens₅₆_ispec.Link tens₅₆_fn.spec := by
  constructor
  · intro vs _ h
    simp only [tens₅₆_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [tens₅₆_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `down` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def down₃₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₂₅] => (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₂₅, .int result₃₃] => (isSInt32 result₃₃) ∧ (result₃₃ = 0)
    | _ => False

/-- `down₃₂_ispec` says what the contract of `down` says. -/
theorem down₃₂_link : down₃₂_ispec.Link down₃₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [down₃₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [down₃₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `twice` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def twice₂₃_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₁₀] => (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₁₀, .int result₂₄] => (isSInt32 result₂₄) ∧ (result₂₄ = (2 * n₁₀))
    | _ => False

/-- `twice₂₃_ispec` says what the contract of `twice` says. -/
theorem twice₂₃_link : twice₂₃_ispec.Link twice₂₃_fn.spec := by
  constructor
  · intro vs _ h
    simp only [twice₂₃_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [twice₂₃_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `count` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def count₈_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₀] => (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₀, .int result₉] => (isSInt32 result₉) ∧ (result₉ = n₀)
    | _ => False

/-- `count₈_ispec` says what the contract of `count` says. -/
theorem count₈_link : count₈_ispec.Link count₈_fn.spec := by
  constructor
  · intro vs _ h
    simp only [count₈_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [count₈_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract on integers and records of a loop of a top-level expression, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop77_ispec : Vc.IntSpec where
  pre := fun
    | [.int k₇₈, .int s₇₉] => (isSInt32 k₇₈) ∧ (isSInt32 s₇₉) ∧ ((0 ≤ k₇₈) ∧ ((k₇₈ ≤ 5) ∧ (s₇₉ = (3 * k₇₈))))
    | _ => False
  post := fun
    | [.int k₇₈, .int s₇₉, .int result] => (isSInt32 result)
    | _ => False

/-- `loop77_ispec` says what the contract of the loop says. -/
theorem loop77_link :
    (Vc.LocalSpec.int loop77_ispec).LocalLink loopContracts ⟨77, "%loop"⟩ []
      [.int, .int] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [], _ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop77_ispec] at h
      generalize hvs : List.map Value.int [] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl⟩ := hvs
        exact ⟨_, _, rfl, rfl, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop77_ispec] at hp
      generalize hvs : List.map Value.int [] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl⟩ := hvs
        obtain ⟨r, hv, h⟩ := h
        exact ⟨r, hv, h⟩
      · exact hp.elim
    · intro vs _ h
      match vs with
      | [arg0, arg1] =>
        obtain ⟨k₇₈, s₇₉, harg0, harg1, h⟩ := h
        subst harg0 harg1
        exact ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩, h⟩
      | [] => exact h.elim
      | [_] => exact h.elim
      | _ :: _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop77_ispec] at hp
      generalize hvs : List.map Value.int [] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl⟩ := hvs
        exact ⟨r, rfl, h⟩
      · exact hp.elim
  | _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)


/-- The proof obligation of the top-level expression `(let _ = (steps 7) in (let s = 0 in (let k = 0 in (let rec %loop k = (fun s -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop k) s))) else (let %call = () in (let k = k in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop k) s)))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [steps₆₆_fn, tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn] (.letin ⟨67, "_"⟩ (.app (.var ⟨66, "steps"⟩) (.int 7)) (.letin ⟨68, "s"⟩ (.int 0) (.letin ⟨69, "k"⟩ (.int 0) (.letrec ⟨77, "%loop"⟩ ⟨78, "k"⟩ (.lam ⟨79, "s"⟩ (.ite (.binop .lt (.var ⟨78, "k"⟩) (.int 5)) (.letin ⟨81, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨79, "s"⟩) (.int 3)) (.letin ⟨80, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨83, "k"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨78, "k"⟩) (.int 1)) (.letin ⟨82, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨77, "%loop"⟩) (.var ⟨83, "k"⟩)) (.var ⟨81, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨70, "k"⟩ (.var ⟨78, "k"⟩) (.letin ⟨71, "s"⟩ (.var ⟨79, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨23, "twice"⟩) (.int 4))) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨32, "down"⟩) (.int 5))) (.letin ⟨73, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨56, "tens"⟩) (.int 2))) (.letin ⟨74, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨71, "s"⟩)) (.letin ⟨75, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (.app (.app (.var ⟨77, "%loop"⟩) (.var ⟨69, "k"⟩)) (.var ⟨68, "s"⟩)))))) (fun _ _ => True) [(⟨66, "steps"⟩, steps₆₆_fn.clos), (⟨56, "tens"⟩, tens₅₆_fn.clos), (⟨32, "down"⟩, down₃₂_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ := by
  apply Vc.vc_top_loops [(⟨66, "steps"⟩, some 1), (⟨56, "tens"⟩, some 1), (⟨32, "down"⟩, some 1), (⟨23, "twice"⟩, some 1), (⟨8, "count"⟩, some 1)] [some steps₆₆_ispec, some tens₅₆_ispec, some down₃₂_ispec, some twice₂₃_ispec, some count₈_ispec] [.int loop77_ispec] [(⟨77, "%loop"⟩, ⟨5, [], [.int, .int], false⟩)]
    (.and (.app 1 [(.int (.lit 7))]) (.forallInt (.app 2 [(.int (.lit 7)), (.int (.tmp 0))]) (.forallInt (.eq (.tmp 1) (.tmp 0)) (.forallInt (.eq (.tmp 2) (.lit 0)) (.forallInt (.eq (.tmp 3) (.lit 0)) (.and (.forallInt .tt (.forallInt .tt (.imp (.app 11 [(.int (.tmp 4)), (.int (.tmp 5))]) (.forallInt (.imp (.lt (.tmp 4) (.lit 5)) (.eq (.tmp 6) (.add (.tmp 5) (.lit 3)))) (.and (.imp (.lt (.tmp 4) (.lit 5)) (.and (.le (.lit (-2147483648)) (.tmp 6)) (.le (.tmp 6) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 4) (.lit 5)) (.eq (.tmp 7) (.tmp 6))) (.forallInt (.imp (.lt (.tmp 4) (.lit 5)) (.eq (.tmp 8) (.add (.tmp 4) (.lit 1)))) (.and (.imp (.lt (.tmp 4) (.lit 5)) (.and (.le (.lit (-2147483648)) (.tmp 8)) (.le (.tmp 8) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 4) (.lit 5)) (.eq (.tmp 9) (.tmp 8))) (.and (.imp (.lt (.tmp 4) (.lit 5)) (.app 11 [(.int (.tmp 9)), (.int (.tmp 7))])) (.forallInt (.imp (.lt (.tmp 4) (.lit 5)) (.app 12 [(.int (.tmp 9)), (.int (.tmp 7)), (.int (.tmp 10))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.eq (.tmp 11) (.tmp 4))) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.eq (.tmp 12) (.tmp 5))) (.and (.imp (.not (.lt (.tmp 4) (.lit 5))) (.app 9 [(.int (.lit 3))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.app 10 [(.int (.lit 3)), (.int (.tmp 13))])) (.and (.imp (.not (.lt (.tmp 4) (.lit 5))) (.app 7 [(.int (.lit 4))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.app 8 [(.int (.lit 4)), (.int (.tmp 14))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.eq (.tmp 15) (.add (.tmp 13) (.tmp 14)))) (.and (.imp (.not (.lt (.tmp 4) (.lit 5))) (.and (.le (.lit (-2147483648)) (.tmp 15)) (.le (.tmp 15) (.lit 2147483647)))) (.and (.imp (.not (.lt (.tmp 4) (.lit 5))) (.app 5 [(.int (.lit 5))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.app 6 [(.int (.lit 5)), (.int (.tmp 16))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.eq (.tmp 17) (.add (.tmp 15) (.tmp 16)))) (.and (.imp (.not (.lt (.tmp 4) (.lit 5))) (.and (.le (.lit (-2147483648)) (.tmp 17)) (.le (.tmp 17) (.lit 2147483647)))) (.and (.imp (.not (.lt (.tmp 4) (.lit 5))) (.app 3 [(.int (.lit 2))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.app 4 [(.int (.lit 2)), (.int (.tmp 18))])) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.eq (.tmp 19) (.add (.tmp 17) (.tmp 18)))) (.and (.imp (.not (.lt (.tmp 4) (.lit 5))) (.and (.le (.lit (-2147483648)) (.tmp 19)) (.le (.tmp 19) (.lit 2147483647)))) (.forallInt (.imp (.not (.lt (.tmp 4) (.lit 5))) (.eq (.tmp 20) (.add (.tmp 19) (.tmp 12)))) (.and (.imp (.not (.lt (.tmp 4) (.lit 5))) (.and (.le (.lit (-2147483648)) (.tmp 20)) (.le (.tmp 20) (.lit 2147483647)))) (.forallInt (.and (.imp (.lt (.tmp 4) (.lit 5)) (.eq (.tmp 21) (.tmp 10))) (.imp (.not (.lt (.tmp 4) (.lit 5))) (.eq (.tmp 21) (.tmp 20)))) (.app 12 [(.int (.tmp 4)), (.int (.tmp 5)), (.int (.tmp 21))]))))))))))))))))))))))))))))))) (.app 11 [(.int (.tmp 3)), (.int (.tmp 2))])))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨steps₆₆_link, tens₅₆_link, down₃₂_link, twice₂₃_link, count₈_link, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop77_link⟩, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isSInt32 (7 : Int))) ∧ (∀ t0 : Int, ((isSInt32 t0)) → (∀ t1 : Int, (t1 = t0) → (∀ t2 : Int, (t2 = (0 : Int)) → (∀ t3 : Int, (t3 = (0 : Int)) → ((∀ t4 : Int, True → (∀ t5 : Int, True → (((isSInt32 t4) ∧ (isSInt32 t5) ∧ ((0 ≤ t4) ∧ ((t4 ≤ 5) ∧ (t5 = (3 * t4))))) → (∀ t6 : Int, ((t4 < (5 : Int)) → (t6 = (t5 + (3 : Int)))) → (((t4 < (5 : Int)) → (((-2147483648 : Int) ≤ t6) ∧ (t6 ≤ (2147483647 : Int)))) ∧ (∀ t7 : Int, ((t4 < (5 : Int)) → (t7 = t6)) → (∀ t8 : Int, ((t4 < (5 : Int)) → (t8 = (t4 + (1 : Int)))) → (((t4 < (5 : Int)) → (((-2147483648 : Int) ≤ t8) ∧ (t8 ≤ (2147483647 : Int)))) ∧ (∀ t9 : Int, ((t4 < (5 : Int)) → (t9 = t8)) → (((t4 < (5 : Int)) → ((isSInt32 t9) ∧ (isSInt32 t7) ∧ ((0 ≤ t9) ∧ ((t9 ≤ 5) ∧ (t7 = (3 * t9)))))) ∧ (∀ t10 : Int, ((t4 < (5 : Int)) → ((isSInt32 t10))) → (∀ t11 : Int, ((¬ (t4 < (5 : Int))) → (t11 = t4)) → (∀ t12 : Int, ((¬ (t4 < (5 : Int))) → (t12 = t5)) → (((¬ (t4 < (5 : Int))) → ((isSInt32 (3 : Int)) ∧ ((0 ≤ (3 : Int)) ∧ ((3 : Int) ≤ 1000)))) ∧ (∀ t13 : Int, ((¬ (t4 < (5 : Int))) → ((isSInt32 t13) ∧ (t13 = (3 : Int)))) → (((¬ (t4 < (5 : Int))) → ((isSInt32 (4 : Int)) ∧ ((0 ≤ (4 : Int)) ∧ ((4 : Int) ≤ 1000)))) ∧ (∀ t14 : Int, ((¬ (t4 < (5 : Int))) → ((isSInt32 t14) ∧ (t14 = (2 * (4 : Int))))) → (∀ t15 : Int, ((¬ (t4 < (5 : Int))) → (t15 = (t13 + t14))) → (((¬ (t4 < (5 : Int))) → (((-2147483648 : Int) ≤ t15) ∧ (t15 ≤ (2147483647 : Int)))) ∧ (((¬ (t4 < (5 : Int))) → ((isSInt32 (5 : Int)) ∧ ((0 ≤ (5 : Int)) ∧ ((5 : Int) ≤ 1000)))) ∧ (∀ t16 : Int, ((¬ (t4 < (5 : Int))) → ((isSInt32 t16) ∧ (t16 = 0))) → (∀ t17 : Int, ((¬ (t4 < (5 : Int))) → (t17 = (t15 + t16))) → (((¬ (t4 < (5 : Int))) → (((-2147483648 : Int) ≤ t17) ∧ (t17 ≤ (2147483647 : Int)))) ∧ (((¬ (t4 < (5 : Int))) → ((isSInt32 (2 : Int)) ∧ ((0 ≤ (2 : Int)) ∧ ((2 : Int) ≤ 100)))) ∧ (∀ t18 : Int, ((¬ (t4 < (5 : Int))) → ((isSInt32 t18) ∧ (t18 = (10 * (2 : Int))))) → (∀ t19 : Int, ((¬ (t4 < (5 : Int))) → (t19 = (t17 + t18))) → (((¬ (t4 < (5 : Int))) → (((-2147483648 : Int) ≤ t19) ∧ (t19 ≤ (2147483647 : Int)))) ∧ (∀ t20 : Int, ((¬ (t4 < (5 : Int))) → (t20 = (t19 + t12))) → (((¬ (t4 < (5 : Int))) → (((-2147483648 : Int) ≤ t20) ∧ (t20 ≤ (2147483647 : Int)))) ∧ (∀ t21 : Int, (((t4 < (5 : Int)) → (t21 = t10)) ∧ ((¬ (t4 < (5 : Int))) → (t21 = t20))) → ((isSInt32 t21)))))))))))))))))))))))))))))))) ∧ ((isSInt32 t3) ∧ (isSInt32 t2) ∧ ((0 ≤ t3) ∧ ((t3 ≤ 5) ∧ (t2 = (3 * t3)))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let _ = (steps 7) in (let s = 0 in (let k = 0 in (let rec %loop k = (fun s -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop k) s))) else (let %call = () in (let k = k in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop k) s)))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨67, "_"⟩ (.app (.var ⟨66, "steps"⟩) (.int 7)) (.letin ⟨68, "s"⟩ (.int 0) (.letin ⟨69, "k"⟩ (.int 0) (.letrec ⟨77, "%loop"⟩ ⟨78, "k"⟩ (.lam ⟨79, "s"⟩ (.ite (.binop .lt (.var ⟨78, "k"⟩) (.int 5)) (.letin ⟨81, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨79, "s"⟩) (.int 3)) (.letin ⟨80, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨83, "k"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨78, "k"⟩) (.int 1)) (.letin ⟨82, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨77, "%loop"⟩) (.var ⟨83, "k"⟩)) (.var ⟨81, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨70, "k"⟩ (.var ⟨78, "k"⟩) (.letin ⟨71, "s"⟩ (.var ⟨79, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨23, "twice"⟩) (.int 4))) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨32, "down"⟩) (.int 5))) (.letin ⟨73, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨56, "tens"⟩) (.int 2))) (.letin ⟨74, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨71, "s"⟩)) (.letin ⟨75, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (.app (.app (.var ⟨77, "%loop"⟩) (.var ⟨69, "k"⟩)) (.var ⟨68, "s"⟩)))))) (fun _ _ => True) [(⟨66, "steps"⟩, steps₆₆_fn.clos), (⟨56, "tens"⟩, tens₅₆_fn.clos), (⟨32, "down"⟩, down₃₂_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [steps₆₆_fn, tens₅₆_fn, down₃₂_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) down₃₂_body) tens₅₆_body) steps₆₆_body) (top1_wp μ)
