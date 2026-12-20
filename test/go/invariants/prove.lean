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
      post := fun _ _ res _ => ∃ (n₀ : Int) («%result₉» : Int), ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ res = .int «%result₉» ∧ (isSInt32 «%result₉») ∧ («%result₉» = n₀) }
  | 16 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₁₇ : Int) (i₁₈ : Int) (n₁₀ : Int), arg0 = .int s₁₇ ∧ arg1 = .int i₁₈ ∧ ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 s₁₇) ∧ (isSInt32 i₁₈) ∧ ((0 ≤ i₁₈) ∧ (i₁₈ ≤ n₁₀)) ∧ (s₁₇ = (2 * i₁₈))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₀ : Int) («%result₂₄» : Int), ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ res = .int «%result₂₄» ∧ (isSInt32 «%result₂₄») ∧ («%result₂₄» = (2 * n₁₀)) }
  | 31 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₃₂ : Int) (i₃₃ : Int) (n₂₅ : Int), arg0 = .int s₃₂ ∧ arg1 = .int i₃₃ ∧ ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100)) ∧ (isSInt32 s₃₂) ∧ (isSInt32 i₃₃) ∧ (((0 ≤ i₃₃) ∧ (i₃₃ ≤ n₂₅)) ∧ (s₃₂ = (10 * i₃₃)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₂₅ : Int) («%result₄₈» : Int), ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ res = .int «%result₄₈» ∧ (isSInt32 «%result₄₈») ∧ («%result₄₈» = (10 * n₂₅)) }
  | 40 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₄₁ : Int) (j₄₂ : Int) (n₂₅ : Int) (i₃₃ : Int), arg0 = .int s₄₁ ∧ arg1 = .int j₄₂ ∧ ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ ρ.lookup ⟨33, "i"⟩ = some (.int i₃₃) ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100)) ∧ (isSInt32 s₄₁) ∧ (isSInt32 j₄₂) ∧ (((((0 ≤ j₄₂) ∧ (j₄₂ ≤ 10)) ∧ (0 ≤ i₃₃)) ∧ (i₃₃ < n₂₅)) ∧ (s₄₁ = ((10 * i₃₃) + j₄₂)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₂₅ : Int) («%result₄₈» : Int), ρ.lookup ⟨25, "n"⟩ = some (.int n₂₅) ∧ res = .int «%result₄₈» ∧ (isSInt32 «%result₄₈») ∧ («%result₄₈» = (10 * n₂₅)) }
  | 57 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (s₅₈ : Int) (k₅₉ : Int), arg0 = .int s₅₈ ∧ arg1 = .int k₅₉ ∧ (isSInt32 s₅₈) ∧ (isSInt32 k₅₉) ∧ (((0 ≤ k₅₉) ∧ (k₅₉ ≤ 5)) ∧ (s₅₈ = (3 * k₅₉)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result : Int), res = .int result ∧ True }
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
      | [arg0], _, res, _ => ∃ (n₀ : Int) («%result₉» : Int), arg0 = .int n₀ ∧ res = .int «%result₉» ∧ (isSInt32 «%result₉») ∧ («%result₉» = n₀)
      | _, _, _, _ => False }

/-- The contract on integers of a loop of `count`, for the proof by `vc`: the values of
    the names that it reads, then its parameters. -/
def loop4_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₀, .int i₅] => (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 i₅) ∧ ((0 ≤ i₅) ∧ (i₅ ≤ n₀))
    | _ => False
  post := fun
    | [.int n₀, .int i₅, .int «%result₉»] => (isSInt32 «%result₉») ∧ («%result₉» = n₀)
    | _ => False

/-- `loop4_ispec` says what the contract of the loop says. -/
theorem loop4_link :
    loop4_ispec.LocalLink loopContracts ⟨4, "%loop"⟩ [⟨0, "n"⟩] := by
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
        exact ⟨[i₅], rfl, h⟩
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
    (fun «%result₉» : Int => (isSInt32 «%result₉») ∧ («%result₉» = n₀))
    [(⟨8, "count"⟩, none)] [none, some loop4_ispec] [(⟨4, "%loop"⟩, 1, [⟨0, "n"⟩])]
    (.allTmp (.eq (.tmp 0) (.lit 0)) (.and (.allTmp .tt (.imp (.app 3 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 1))]) (.allTmp (.imp (.lt (.tmp 1) (.var ⟨0, "n"⟩)) (.eq (.tmp 2) (.add (.tmp 1) (.lit 1)))) (.allTmp (.imp (.lt (.tmp 1) (.var ⟨0, "n"⟩)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 2)) (.iff (.not (.eq (.tmp 3) (.lit 0))) (.le (.tmp 2) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 2))) (.iff (.not (.eq (.tmp 3) (.lit 0))) .ff)))) (.and (.imp (.lt (.tmp 1) (.var ⟨0, "n"⟩)) (.not (.eq (.tmp 3) (.lit 0)))) (.allTmp (.imp (.lt (.tmp 1) (.var ⟨0, "n"⟩)) (.eq (.tmp 4) (.tmp 2))) (.and (.imp (.lt (.tmp 1) (.var ⟨0, "n"⟩)) (.app 3 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 4))])) (.allTmp (.imp (.lt (.tmp 1) (.var ⟨0, "n"⟩)) (.app 4 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 4)), (.int (.tmp 5))])) (.allTmp (.imp (.not (.lt (.tmp 1) (.var ⟨0, "n"⟩))) (.eq (.tmp 6) (.tmp 1))) (.allTmp (.and (.imp (.lt (.tmp 1) (.var ⟨0, "n"⟩)) (.eq (.tmp 7) (.tmp 5))) (.imp (.not (.lt (.tmp 1) (.var ⟨0, "n"⟩))) (.eq (.tmp 7) (.tmp 6)))) (.app 4 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 7))]))))))))))) (.and (.app 3 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0))]) (.allTmp (.app 4 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))]) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) (by exact ⟨⟨_, rfl, loop4_link⟩, trivial⟩)
    (fun r _ h => .intro n₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → ((∀ t1 : Int, True → (((isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 t1) ∧ ((0 ≤ t1) ∧ (t1 ≤ n₀))) → (∀ t2 : Int, ((t1 < n₀) → (t2 = (t1 + (1 : Int)))) → (∀ t3 : Int, ((t1 < n₀) → ((((-2147483648 : Int) ≤ t2) → ((¬ (t3 = (0 : Int))) ↔ (t2 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t2)) → ((¬ (t3 = (0 : Int))) ↔ False)))) → (((t1 < n₀) → (¬ (t3 = (0 : Int)))) ∧ (∀ t4 : Int, ((t1 < n₀) → (t4 = t2)) → (((t1 < n₀) → ((isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 t4) ∧ ((0 ≤ t4) ∧ (t4 ≤ n₀)))) ∧ (∀ t5 : Int, ((t1 < n₀) → ((isSInt32 t5) ∧ (t5 = n₀))) → (∀ t6 : Int, ((¬ (t1 < n₀)) → (t6 = t1)) → (∀ t7 : Int, (((t1 < n₀) → (t7 = t5)) ∧ ((¬ (t1 < n₀)) → (t7 = t6))) → ((isSInt32 t7) ∧ (t7 = n₀)))))))))))) ∧ (((isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 t0) ∧ ((0 ≤ t0) ∧ (t0 ≤ n₀))) ∧ (∀ t1 : Int, ((isSInt32 t1) ∧ (t1 = n₀)) → ((isSInt32 t1) ∧ (t1 = n₀)))))))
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
  body := (.letin ⟨11, "s"⟩ (.int 0) (.letin ⟨12, "i"⟩ (.int 0) (.letrec ⟨16, "%loop"⟩ ⟨17, "s"⟩ (.lam ⟨18, "i"⟩ (.ite (.binop .lt (.var ⟨18, "i"⟩) (.var ⟨10, "n"⟩)) (.letin ⟨20, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨17, "s"⟩) (.int 2)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨22, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨18, "i"⟩) (.int 1)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨20, "s"⟩)) (.var ⟨22, "i"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨13, "s"⟩ (.var ⟨17, "s"⟩) (.letin ⟨14, "i"⟩ (.var ⟨18, "i"⟩) (.var ⟨13, "s"⟩)))))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨11, "s"⟩)) (.var ⟨12, "i"⟩)))))
  ρ := [(⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₀ : Int), arg0 = .int n₁₀ ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₀ : Int) («%result₂₄» : Int), arg0 = .int n₁₀ ∧ res = .int «%result₂₄» ∧ (isSInt32 «%result₂₄») ∧ («%result₂₄» = (2 * n₁₀))
      | _, _, _, _ => False }

/-- The contract on integers of a loop of `twice`, for the proof by `vc`: the values of
    the names that it reads, then its parameters. -/
def loop16_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₁₀, .int s₁₇, .int i₁₈] => (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 s₁₇) ∧ (isSInt32 i₁₈) ∧ ((0 ≤ i₁₈) ∧ (i₁₈ ≤ n₁₀)) ∧ (s₁₇ = (2 * i₁₈))
    | _ => False
  post := fun
    | [.int n₁₀, .int s₁₇, .int i₁₈, .int «%result₂₄»] => (isSInt32 «%result₂₄») ∧ («%result₂₄» = (2 * n₁₀))
    | _ => False

/-- `loop16_ispec` says what the contract of the loop says. -/
theorem loop16_link :
    loop16_ispec.LocalLink loopContracts ⟨16, "%loop"⟩ [⟨10, "n"⟩] := by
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
        obtain ⟨s₁₇, i₁₈, n₁₀', harg0, harg1, hn₁₀', h⟩ := h
        rw [hn₁₀] at hn₁₀'
        cases hn₁₀'
        subst harg0 harg1
        exact ⟨[s₁₇, i₁₈], rfl, h⟩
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
    (fun «%result₂₄» : Int => (isSInt32 «%result₂₄») ∧ («%result₂₄» = (2 * n₁₀)))
    [(⟨23, "twice"⟩, none), (⟨8, "count"⟩, none)] [none, none, some loop16_ispec] [(⟨16, "%loop"⟩, 2, [⟨10, "n"⟩])]
    (.allTmp (.eq (.tmp 0) (.lit 0)) (.allTmp (.eq (.tmp 1) (.lit 0)) (.and (.allTmp .tt (.allTmp .tt (.imp (.app 5 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 3))]) (.allTmp (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.eq (.tmp 4) (.add (.tmp 2) (.lit 2)))) (.allTmp (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 4)) (.iff (.not (.eq (.tmp 5) (.lit 0))) (.le (.tmp 4) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 4))) (.iff (.not (.eq (.tmp 5) (.lit 0))) .ff)))) (.and (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.not (.eq (.tmp 5) (.lit 0)))) (.allTmp (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.eq (.tmp 6) (.tmp 4))) (.allTmp (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.eq (.tmp 7) (.add (.tmp 3) (.lit 1)))) (.allTmp (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 7)) (.iff (.not (.eq (.tmp 8) (.lit 0))) (.le (.tmp 7) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 7))) (.iff (.not (.eq (.tmp 8) (.lit 0))) .ff)))) (.and (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.not (.eq (.tmp 8) (.lit 0)))) (.allTmp (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.eq (.tmp 9) (.tmp 7))) (.and (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.app 5 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 9))])) (.allTmp (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.app 6 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 6)), (.int (.tmp 9)), (.int (.tmp 10))])) (.allTmp (.imp (.not (.lt (.tmp 3) (.var ⟨10, "n"⟩))) (.eq (.tmp 11) (.tmp 2))) (.allTmp (.imp (.not (.lt (.tmp 3) (.var ⟨10, "n"⟩))) (.eq (.tmp 12) (.tmp 3))) (.allTmp (.and (.imp (.lt (.tmp 3) (.var ⟨10, "n"⟩)) (.eq (.tmp 13) (.tmp 10))) (.imp (.not (.lt (.tmp 3) (.var ⟨10, "n"⟩))) (.eq (.tmp 13) (.tmp 11)))) (.app 6 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 3)), (.int (.tmp 13))]))))))))))))))))) (.and (.app 5 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))]) (.allTmp (.app 6 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1)), (.int (.tmp 2))]) (.app 0 [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) (by exact ⟨⟨_, rfl, loop16_link⟩, trivial⟩)
    (fun r _ h => .intro n₁₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((∀ t2 : Int, True → (∀ t3 : Int, True → (((isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 t2) ∧ (isSInt32 t3) ∧ ((0 ≤ t3) ∧ (t3 ≤ n₁₀)) ∧ (t2 = (2 * t3))) → (∀ t4 : Int, ((t3 < n₁₀) → (t4 = (t2 + (2 : Int)))) → (∀ t5 : Int, ((t3 < n₁₀) → ((((-2147483648 : Int) ≤ t4) → ((¬ (t5 = (0 : Int))) ↔ (t4 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t4)) → ((¬ (t5 = (0 : Int))) ↔ False)))) → (((t3 < n₁₀) → (¬ (t5 = (0 : Int)))) ∧ (∀ t6 : Int, ((t3 < n₁₀) → (t6 = t4)) → (∀ t7 : Int, ((t3 < n₁₀) → (t7 = (t3 + (1 : Int)))) → (∀ t8 : Int, ((t3 < n₁₀) → ((((-2147483648 : Int) ≤ t7) → ((¬ (t8 = (0 : Int))) ↔ (t7 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t7)) → ((¬ (t8 = (0 : Int))) ↔ False)))) → (((t3 < n₁₀) → (¬ (t8 = (0 : Int)))) ∧ (∀ t9 : Int, ((t3 < n₁₀) → (t9 = t7)) → (((t3 < n₁₀) → ((isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 t6) ∧ (isSInt32 t9) ∧ ((0 ≤ t9) ∧ (t9 ≤ n₁₀)) ∧ (t6 = (2 * t9)))) ∧ (∀ t10 : Int, ((t3 < n₁₀) → ((isSInt32 t10) ∧ (t10 = (2 * n₁₀)))) → (∀ t11 : Int, ((¬ (t3 < n₁₀)) → (t11 = t2)) → (∀ t12 : Int, ((¬ (t3 < n₁₀)) → (t12 = t3)) → (∀ t13 : Int, (((t3 < n₁₀) → (t13 = t10)) ∧ ((¬ (t3 < n₁₀)) → (t13 = t11))) → ((isSInt32 t13) ∧ (t13 = (2 * n₁₀))))))))))))))))))) ∧ (((isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 t0) ∧ (isSInt32 t1) ∧ ((0 ≤ t1) ∧ (t1 ≤ n₁₀)) ∧ (t0 = (2 * t1))) ∧ (∀ t2 : Int, ((isSInt32 t2) ∧ (t2 = (2 * n₁₀))) → ((isSInt32 t2) ∧ (t2 = (2 * n₁₀)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₃_correct : twice₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₃_fn, count₈_fn]) (.cons (.cons .nil count₈_body) twice₂₃_body) (by simp)

/-- `let tens n = ...`, with its contract. -/
def tens₄₇_fn : RecFun where
  name := ⟨47, "tens"⟩
  recursive := false
  x := ⟨25, "n"⟩
  body := (.letin ⟨26, "s"⟩ (.int 0) (.letin ⟨27, "i"⟩ (.int 0) (.letrec ⟨31, "%loop"⟩ ⟨32, "s"⟩ (.lam ⟨33, "i"⟩ (.ite (.binop .lt (.var ⟨33, "i"⟩) (.var ⟨25, "n"⟩)) (.letin ⟨34, "j"⟩ (.int 0) (.letrec ⟨40, "%loop"⟩ ⟨41, "s"⟩ (.lam ⟨42, "j"⟩ (.ite (.binop .lt (.var ⟨42, "j"⟩) (.int 10)) (.letin ⟨44, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨41, "s"⟩) (.int 1)) (.letin ⟨43, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨46, "j"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨42, "j"⟩) (.int 1)) (.letin ⟨45, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨40, "%loop"⟩) (.var ⟨44, "s"⟩)) (.var ⟨46, "j"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨35, "s"⟩ (.var ⟨41, "s"⟩) (.letin ⟨36, "j"⟩ (.var ⟨42, "j"⟩) (.letin ⟨38, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨33, "i"⟩) (.int 1)) (.letin ⟨37, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨31, "%loop"⟩) (.var ⟨35, "s"⟩)) (.var ⟨38, "i"⟩)))))))) (.app (.app (.var ⟨40, "%loop"⟩) (.var ⟨32, "s"⟩)) (.var ⟨34, "j"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨28, "s"⟩ (.var ⟨32, "s"⟩) (.letin ⟨29, "i"⟩ (.var ⟨33, "i"⟩) (.var ⟨28, "s"⟩)))))) (.app (.app (.var ⟨31, "%loop"⟩) (.var ⟨26, "s"⟩)) (.var ⟨27, "i"⟩)))))
  ρ := [(⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂₅ : Int), arg0 = .int n₂₅ ∧ (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂₅ : Int) («%result₄₈» : Int), arg0 = .int n₂₅ ∧ res = .int «%result₄₈» ∧ (isSInt32 «%result₄₈») ∧ («%result₄₈» = (10 * n₂₅))
      | _, _, _, _ => False }

/-- The contract on integers of a loop of `tens`, for the proof by `vc`: the values of
    the names that it reads, then its parameters. -/
def loop31_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₂₅, .int s₃₂, .int i₃₃] => (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100)) ∧ (isSInt32 s₃₂) ∧ (isSInt32 i₃₃) ∧ (((0 ≤ i₃₃) ∧ (i₃₃ ≤ n₂₅)) ∧ (s₃₂ = (10 * i₃₃)))
    | _ => False
  post := fun
    | [.int n₂₅, .int s₃₂, .int i₃₃, .int «%result₄₈»] => (isSInt32 «%result₄₈») ∧ («%result₄₈» = (10 * n₂₅))
    | _ => False

/-- `loop31_ispec` says what the contract of the loop says. -/
theorem loop31_link :
    loop31_ispec.LocalLink loopContracts ⟨31, "%loop"⟩ [⟨25, "n"⟩] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₂₅], ⟨hn₂₅, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop31_ispec] at h
      generalize hvs : List.map Value.int [n₂₅] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, _, _, rfl, rfl, hn₂₅, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop31_ispec] at hp
      generalize hvs : List.map Value.int [n₂₅] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        obtain ⟨n₂₅', r, hn₂₅', hv, h⟩ := h
        rw [hn₂₅] at hn₂₅'
        cases hn₂₅'
        exact ⟨r, hv, h⟩
      · exact hp.elim
    · intro vs _ h
      match vs with
      | [arg0, arg1] =>
        obtain ⟨s₃₂, i₃₃, n₂₅', harg0, harg1, hn₂₅', h⟩ := h
        rw [hn₂₅] at hn₂₅'
        cases hn₂₅'
        subst harg0 harg1
        exact ⟨[s₃₂, i₃₃], rfl, h⟩
      | [] => exact h.elim
      | [_] => exact h.elim
      | _ :: _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop31_ispec] at hp
      generalize hvs : List.map Value.int [n₂₅] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, r, hn₂₅, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The contract on integers of a loop of `tens`, for the proof by `vc`: the values of
    the names that it reads, then its parameters. -/
def loop40_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₂₅, .int i₃₃, .int s₄₁, .int j₄₂] => (isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100)) ∧ (isSInt32 s₄₁) ∧ (isSInt32 j₄₂) ∧ (((((0 ≤ j₄₂) ∧ (j₄₂ ≤ 10)) ∧ (0 ≤ i₃₃)) ∧ (i₃₃ < n₂₅)) ∧ (s₄₁ = ((10 * i₃₃) + j₄₂)))
    | _ => False
  post := fun
    | [.int n₂₅, .int i₃₃, .int s₄₁, .int j₄₂, .int «%result₄₈»] => (isSInt32 «%result₄₈») ∧ («%result₄₈» = (10 * n₂₅))
    | _ => False

/-- `loop40_ispec` says what the contract of the loop says. -/
theorem loop40_link :
    loop40_ispec.LocalLink loopContracts ⟨40, "%loop"⟩ [⟨25, "n"⟩, ⟨33, "i"⟩] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₂₅, i₃₃], ⟨hn₂₅, hi₃₃, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop40_ispec] at h
      generalize hvs : List.map Value.int [n₂₅, i₃₃] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl, rfl⟩ := hvs
        exact ⟨_, _, _, _, rfl, rfl, hn₂₅, hi₃₃, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop40_ispec] at hp
      generalize hvs : List.map Value.int [n₂₅, i₃₃] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl, rfl⟩ := hvs
        obtain ⟨n₂₅', r, hn₂₅', hv, h⟩ := h
        rw [hn₂₅] at hn₂₅'
        cases hn₂₅'
        exact ⟨r, hv, h⟩
      · exact hp.elim
    · intro vs _ h
      match vs with
      | [arg0, arg1] =>
        obtain ⟨s₄₁, j₄₂, n₂₅', i₃₃', harg0, harg1, hn₂₅', hi₃₃', h⟩ := h
        rw [hn₂₅] at hn₂₅'
        cases hn₂₅'
        rw [hi₃₃] at hi₃₃'
        cases hi₃₃'
        subst harg0 harg1
        exact ⟨[s₄₁, j₄₂], rfl, h⟩
      | [] => exact h.elim
      | [_] => exact h.elim
      | _ :: _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop40_ispec] at hp
      generalize hvs : List.map Value.int [n₂₅, i₃₃] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl, rfl⟩ := hvs
        exact ⟨_, r, hn₂₅, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | [_], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₄₇_body : tens₄₇_fn.BodyOk loopContracts [tens₄₇_fn, twice₂₃_fn, count₈_fn] := by
  intro va μ ⟨n₂₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨25, "n"⟩] [] []
    (fun «%result₄₈» : Int => (isSInt32 «%result₄₈») ∧ («%result₄₈» = (10 * n₂₅)))
    [(⟨47, "tens"⟩, none), (⟨23, "twice"⟩, none), (⟨8, "count"⟩, none)] [none, none, none, some loop31_ispec, some loop40_ispec] [(⟨31, "%loop"⟩, 3, [⟨25, "n"⟩]), (⟨40, "%loop"⟩, 4, [⟨25, "n"⟩, ⟨33, "i"⟩])]
    (.allTmp (.eq (.tmp 0) (.lit 0)) (.allTmp (.eq (.tmp 1) (.lit 0)) (.and (.allTmp .tt (.allTmp .tt (.imp (.app 7 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 3))]) (.allTmp (.imp (.lt (.tmp 3) (.var ⟨25, "n"⟩)) (.eq (.tmp 4) (.lit 0))) (.and (.imp (.lt (.tmp 3) (.var ⟨25, "n"⟩)) (.allTmp .tt (.allTmp .tt (.imp (.app 9 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 5)), (.int (.tmp 6))]) (.allTmp (.imp (.lt (.tmp 6) (.lit 10)) (.eq (.tmp 7) (.add (.tmp 5) (.lit 1)))) (.allTmp (.imp (.lt (.tmp 6) (.lit 10)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 7)) (.iff (.not (.eq (.tmp 8) (.lit 0))) (.le (.tmp 7) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 7))) (.iff (.not (.eq (.tmp 8) (.lit 0))) .ff)))) (.and (.imp (.lt (.tmp 6) (.lit 10)) (.not (.eq (.tmp 8) (.lit 0)))) (.allTmp (.imp (.lt (.tmp 6) (.lit 10)) (.eq (.tmp 9) (.tmp 7))) (.allTmp (.imp (.lt (.tmp 6) (.lit 10)) (.eq (.tmp 10) (.add (.tmp 6) (.lit 1)))) (.allTmp (.imp (.lt (.tmp 6) (.lit 10)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 10)) (.iff (.not (.eq (.tmp 11) (.lit 0))) (.le (.tmp 10) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 10))) (.iff (.not (.eq (.tmp 11) (.lit 0))) .ff)))) (.and (.imp (.lt (.tmp 6) (.lit 10)) (.not (.eq (.tmp 11) (.lit 0)))) (.allTmp (.imp (.lt (.tmp 6) (.lit 10)) (.eq (.tmp 12) (.tmp 10))) (.and (.imp (.lt (.tmp 6) (.lit 10)) (.app 9 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 9)), (.int (.tmp 12))])) (.allTmp (.imp (.lt (.tmp 6) (.lit 10)) (.app 10 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 9)), (.int (.tmp 12)), (.int (.tmp 13))])) (.allTmp (.imp (.not (.lt (.tmp 6) (.lit 10))) (.eq (.tmp 14) (.tmp 5))) (.allTmp (.imp (.not (.lt (.tmp 6) (.lit 10))) (.eq (.tmp 15) (.tmp 6))) (.allTmp (.imp (.not (.lt (.tmp 6) (.lit 10))) (.eq (.tmp 16) (.add (.tmp 3) (.lit 1)))) (.allTmp (.imp (.not (.lt (.tmp 6) (.lit 10))) (.and (.imp (.le (.lit (-2147483648)) (.tmp 16)) (.iff (.not (.eq (.tmp 17) (.lit 0))) (.le (.tmp 16) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 16))) (.iff (.not (.eq (.tmp 17) (.lit 0))) .ff)))) (.and (.imp (.not (.lt (.tmp 6) (.lit 10))) (.not (.eq (.tmp 17) (.lit 0)))) (.allTmp (.imp (.not (.lt (.tmp 6) (.lit 10))) (.eq (.tmp 18) (.tmp 16))) (.and (.imp (.not (.lt (.tmp 6) (.lit 10))) (.app 7 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 14)), (.int (.tmp 18))])) (.allTmp (.imp (.not (.lt (.tmp 6) (.lit 10))) (.app 8 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 14)), (.int (.tmp 18)), (.int (.tmp 19))])) (.allTmp (.and (.imp (.lt (.tmp 6) (.lit 10)) (.eq (.tmp 20) (.tmp 13))) (.imp (.not (.lt (.tmp 6) (.lit 10))) (.eq (.tmp 20) (.tmp 19)))) (.app 10 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 5)), (.int (.tmp 6)), (.int (.tmp 20))])))))))))))))))))))))))) (.and (.imp (.lt (.tmp 3) (.var ⟨25, "n"⟩)) (.app 9 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 2)), (.int (.tmp 4))])) (.allTmp (.imp (.lt (.tmp 3) (.var ⟨25, "n"⟩)) (.app 10 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 2)), (.int (.tmp 4)), (.int (.tmp 5))])) (.allTmp (.imp (.not (.lt (.tmp 3) (.var ⟨25, "n"⟩))) (.eq (.tmp 6) (.tmp 2))) (.allTmp (.imp (.not (.lt (.tmp 3) (.var ⟨25, "n"⟩))) (.eq (.tmp 7) (.tmp 3))) (.allTmp (.and (.imp (.lt (.tmp 3) (.var ⟨25, "n"⟩)) (.eq (.tmp 8) (.tmp 5))) (.imp (.not (.lt (.tmp 3) (.var ⟨25, "n"⟩))) (.eq (.tmp 8) (.tmp 6)))) (.app 8 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 3)), (.int (.tmp 8))]))))))))))) (.and (.app 7 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))]) (.allTmp (.app 8 [(.int (.var ⟨25, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1)), (.int (.tmp 2))]) (.app 0 [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨_, rfl, loop31_link⟩, ⟨_, rfl, loop40_link⟩, trivial⟩)
    (fun r _ h => .intro n₂₅ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((∀ t2 : Int, True → (∀ t3 : Int, True → (((isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100)) ∧ (isSInt32 t2) ∧ (isSInt32 t3) ∧ (((0 ≤ t3) ∧ (t3 ≤ n₂₅)) ∧ (t2 = (10 * t3)))) → (∀ t4 : Int, ((t3 < n₂₅) → (t4 = (0 : Int))) → (((t3 < n₂₅) → (∀ t5 : Int, True → (∀ t6 : Int, True → (((isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100)) ∧ (isSInt32 t5) ∧ (isSInt32 t6) ∧ (((((0 ≤ t6) ∧ (t6 ≤ 10)) ∧ (0 ≤ t3)) ∧ (t3 < n₂₅)) ∧ (t5 = ((10 * t3) + t6)))) → (∀ t7 : Int, ((t6 < (10 : Int)) → (t7 = (t5 + (1 : Int)))) → (∀ t8 : Int, ((t6 < (10 : Int)) → ((((-2147483648 : Int) ≤ t7) → ((¬ (t8 = (0 : Int))) ↔ (t7 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t7)) → ((¬ (t8 = (0 : Int))) ↔ False)))) → (((t6 < (10 : Int)) → (¬ (t8 = (0 : Int)))) ∧ (∀ t9 : Int, ((t6 < (10 : Int)) → (t9 = t7)) → (∀ t10 : Int, ((t6 < (10 : Int)) → (t10 = (t6 + (1 : Int)))) → (∀ t11 : Int, ((t6 < (10 : Int)) → ((((-2147483648 : Int) ≤ t10) → ((¬ (t11 = (0 : Int))) ↔ (t10 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t10)) → ((¬ (t11 = (0 : Int))) ↔ False)))) → (((t6 < (10 : Int)) → (¬ (t11 = (0 : Int)))) ∧ (∀ t12 : Int, ((t6 < (10 : Int)) → (t12 = t10)) → (((t6 < (10 : Int)) → ((isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100)) ∧ (isSInt32 t9) ∧ (isSInt32 t12) ∧ (((((0 ≤ t12) ∧ (t12 ≤ 10)) ∧ (0 ≤ t3)) ∧ (t3 < n₂₅)) ∧ (t9 = ((10 * t3) + t12))))) ∧ (∀ t13 : Int, ((t6 < (10 : Int)) → ((isSInt32 t13) ∧ (t13 = (10 * n₂₅)))) → (∀ t14 : Int, ((¬ (t6 < (10 : Int))) → (t14 = t5)) → (∀ t15 : Int, ((¬ (t6 < (10 : Int))) → (t15 = t6)) → (∀ t16 : Int, ((¬ (t6 < (10 : Int))) → (t16 = (t3 + (1 : Int)))) → (∀ t17 : Int, ((¬ (t6 < (10 : Int))) → ((((-2147483648 : Int) ≤ t16) → ((¬ (t17 = (0 : Int))) ↔ (t16 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t16)) → ((¬ (t17 = (0 : Int))) ↔ False)))) → (((¬ (t6 < (10 : Int))) → (¬ (t17 = (0 : Int)))) ∧ (∀ t18 : Int, ((¬ (t6 < (10 : Int))) → (t18 = t16)) → (((¬ (t6 < (10 : Int))) → ((isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100)) ∧ (isSInt32 t14) ∧ (isSInt32 t18) ∧ (((0 ≤ t18) ∧ (t18 ≤ n₂₅)) ∧ (t14 = (10 * t18))))) ∧ (∀ t19 : Int, ((¬ (t6 < (10 : Int))) → ((isSInt32 t19) ∧ (t19 = (10 * n₂₅)))) → (∀ t20 : Int, (((t6 < (10 : Int)) → (t20 = t13)) ∧ ((¬ (t6 < (10 : Int))) → (t20 = t19))) → ((isSInt32 t20) ∧ (t20 = (10 * n₂₅)))))))))))))))))))))))))) ∧ (((t3 < n₂₅) → ((isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100)) ∧ (isSInt32 t2) ∧ (isSInt32 t4) ∧ (((((0 ≤ t4) ∧ (t4 ≤ 10)) ∧ (0 ≤ t3)) ∧ (t3 < n₂₅)) ∧ (t2 = ((10 * t3) + t4))))) ∧ (∀ t5 : Int, ((t3 < n₂₅) → ((isSInt32 t5) ∧ (t5 = (10 * n₂₅)))) → (∀ t6 : Int, ((¬ (t3 < n₂₅)) → (t6 = t2)) → (∀ t7 : Int, ((¬ (t3 < n₂₅)) → (t7 = t3)) → (∀ t8 : Int, (((t3 < n₂₅) → (t8 = t5)) ∧ ((¬ (t3 < n₂₅)) → (t8 = t6))) → ((isSInt32 t8) ∧ (t8 = (10 * n₂₅))))))))))))) ∧ (((isSInt32 n₂₅) ∧ ((0 ≤ n₂₅) ∧ (n₂₅ ≤ 100)) ∧ (isSInt32 t0) ∧ (isSInt32 t1) ∧ (((0 ≤ t1) ∧ (t1 ≤ n₂₅)) ∧ (t0 = (10 * t1)))) ∧ (∀ t2 : Int, ((isSInt32 t2) ∧ (t2 = (10 * n₂₅))) → ((isSInt32 t2) ∧ (t2 = (10 * n₂₅)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₄₇_correct : tens₄₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₄₇_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) tens₄₇_body) (by simp)

/-- The proof obligation of the top-level expression `(let s = 0 in (let k = 0 in (let rec %loop s = (fun k -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop s) k))) else (let %call = () in (let s = s in (let k = k in (let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop s) k))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [tens₄₇_fn, twice₂₃_fn, count₈_fn] (.letin ⟨49, "s"⟩ (.int 0) (.letin ⟨50, "k"⟩ (.int 0) (.letrec ⟨57, "%loop"⟩ ⟨58, "s"⟩ (.lam ⟨59, "k"⟩ (.ite (.binop .lt (.var ⟨59, "k"⟩) (.int 5)) (.letin ⟨61, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨58, "s"⟩) (.int 3)) (.letin ⟨60, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨63, "k"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨59, "k"⟩) (.int 1)) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨57, "%loop"⟩) (.var ⟨61, "s"⟩)) (.var ⟨63, "k"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨51, "s"⟩ (.var ⟨58, "s"⟩) (.letin ⟨52, "k"⟩ (.var ⟨59, "k"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨23, "twice"⟩) (.int 4))) (.letin ⟨53, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨47, "tens"⟩) (.int 2))) (.letin ⟨54, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨51, "s"⟩)) (.letin ⟨55, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (.app (.app (.var ⟨57, "%loop"⟩) (.var ⟨49, "s"⟩)) (.var ⟨50, "k"⟩))))) (fun _ _ => True) [(⟨47, "tens"⟩, tens₄₇_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ := by
  simp [tens₄₇_fn, twice₂₃_fn, count₈_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let s = 0 in (let k = 0 in (let rec %loop s = (fun k -> (if (k < 5) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (let k = (let %r = (k + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop s) k))) else (let %call = () in (let s = s in (let k = k in (let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))) in ((%loop s) k))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨49, "s"⟩ (.int 0) (.letin ⟨50, "k"⟩ (.int 0) (.letrec ⟨57, "%loop"⟩ ⟨58, "s"⟩ (.lam ⟨59, "k"⟩ (.ite (.binop .lt (.var ⟨59, "k"⟩) (.int 5)) (.letin ⟨61, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨58, "s"⟩) (.int 3)) (.letin ⟨60, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨63, "k"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨59, "k"⟩) (.int 1)) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨57, "%loop"⟩) (.var ⟨61, "s"⟩)) (.var ⟨63, "k"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨51, "s"⟩ (.var ⟨58, "s"⟩) (.letin ⟨52, "k"⟩ (.var ⟨59, "k"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨23, "twice"⟩) (.int 4))) (.letin ⟨53, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨47, "tens"⟩) (.int 2))) (.letin ⟨54, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨51, "s"⟩)) (.letin ⟨55, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))) (.app (.app (.var ⟨57, "%loop"⟩) (.var ⟨49, "s"⟩)) (.var ⟨50, "k"⟩))))) (fun _ _ => True) [(⟨47, "tens"⟩, tens₄₇_fn.clos), (⟨23, "twice"⟩, twice₂₃_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [tens₄₇_fn, twice₂₃_fn, count₈_fn]) (.cons (.cons (.cons .nil count₈_body) twice₂₃_body) tens₄₇_body) (top1_wp μ)
