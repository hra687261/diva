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
        | [arg0, arg1], _ => ∃ (i₁₇ : Int) (s₁₈ : Int) (n₁₀ : Int), arg0 = .int i₁₇ ∧ arg1 = .int s₁₈ ∧ ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 i₁₇) ∧ (isSInt32 s₁₈) ∧ ((0 ≤ i₁₇) ∧ (i₁₇ ≤ n₁₀)) ∧ (s₁₈ = (2 * i₁₇))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₁₀ : Int) («%result₂₂» : Int), ρ.lookup ⟨10, "n"⟩ = some (.int n₁₀) ∧ res = .int «%result₂₂» ∧ (isSInt32 «%result₂₂») ∧ («%result₂₂» = (2 * n₁₀)) }
  | 26 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (n₂₇ : Int) (n₂₃ : Int), arg0 = .int n₂₇ ∧ ρ.lookup ⟨23, "n"⟩ = some (.int n₂₃) ∧ (isSInt32 n₂₃) ∧ ((0 ≤ n₂₃) ∧ (n₂₃ ≤ 1000)) ∧ (isSInt32 n₂₇) ∧ ((0 ≤ n₂₇) ∧ (n₂₇ ≤ 1000))
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₃₁» : Int), res = .int «%result₃₁» ∧ (isSInt32 «%result₃₁») ∧ («%result₃₁» = 0) }
  | 38 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₃₉ : Int) (s₄₀ : Int) (n₃₂ : Int), arg0 = .int i₃₉ ∧ arg1 = .int s₄₀ ∧ ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 i₃₉) ∧ (isSInt32 s₄₀) ∧ (((0 ≤ i₃₉) ∧ (i₃₉ ≤ n₃₂)) ∧ (s₄₀ = (10 * i₃₉)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₂ : Int) («%result₄₉» : Int), ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ res = .int «%result₄₉» ∧ (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂)) }
  | 43 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (j₄₄ : Int) (s₄₅ : Int) (n₃₂ : Int) (i₃₉ : Int), arg0 = .int j₄₄ ∧ arg1 = .int s₄₅ ∧ ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ ρ.lookup ⟨39, "i"⟩ = some (.int i₃₉) ∧ (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 j₄₄) ∧ (isSInt32 s₄₅) ∧ (((((0 ≤ j₄₄) ∧ (j₄₄ ≤ 10)) ∧ (0 ≤ i₃₉)) ∧ (i₃₉ < n₃₂)) ∧ (s₄₅ = ((10 * i₃₉) + j₄₄)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₃₂ : Int) («%result₄₉» : Int), ρ.lookup ⟨32, "n"⟩ = some (.int n₃₂) ∧ res = .int «%result₄₉» ∧ (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂)) }
  | 54 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (i₅₅ : Int) (n₅₀ : Int), arg0 = .int i₅₅ ∧ ρ.lookup ⟨50, "n"⟩ = some (.int n₅₀) ∧ (isSInt32 n₅₀) ∧ (isSInt32 i₅₅) ∧ ((0 ≤ i₅₅) ∧ (i₅₅ ≤ 100))
        | _, _ => False
      post := fun _ _ res _ => ∃ (result : Int), res = .int result ∧ (isSInt32 result) }
  | 69 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (k₇₀ : Int) (s₇₁ : Int), arg0 = .int k₇₀ ∧ arg1 = .int s₇₁ ∧ (isSInt32 k₇₀) ∧ (isSInt32 s₇₁) ∧ (((0 ≤ k₇₀) ∧ (k₇₀ ≤ 5)) ∧ (s₇₁ = (3 * k₇₀)))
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

/-- The contract on integers and records of a loop of `count`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop4_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₀, .int i₅] => (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 i₅) ∧ ((0 ≤ i₅) ∧ (i₅ ≤ n₀))
    | _ => False
  post := fun
    | [.int n₀, .int i₅, .int «%result₉»] => (isSInt32 «%result₉») ∧ («%result₉» = n₀)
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
    (fun «%result₉» : Int => (isSInt32 «%result₉») ∧ («%result₉» = n₀))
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
def twice₂₁_fn : RecFun where
  name := ⟨21, "twice"⟩
  recursive := false
  x := ⟨10, "n"⟩
  body := (.letin ⟨11, "s"⟩ (.int 0) (.letin ⟨14, "%start"⟩ (.int 0) (.letin ⟨15, "%end"⟩ (.var ⟨10, "n"⟩) (.letrec ⟨16, "%loop"⟩ ⟨17, "i"⟩ (.lam ⟨18, "s"⟩ (.ite (.binop .lt (.var ⟨17, "i"⟩) (.var ⟨15, "%end"⟩)) (.letin ⟨20, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨18, "s"⟩) (.int 2)) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨16, "%loop"⟩) (.binop .add (.var ⟨17, "i"⟩) (.int 1))) (.var ⟨20, "s"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨12, "s"⟩ (.var ⟨18, "s"⟩) (.var ⟨12, "s"⟩))))) (.app (.app (.var ⟨16, "%loop"⟩) (.var ⟨14, "%start"⟩)) (.var ⟨11, "s"⟩))))))
  ρ := [(⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₁₀ : Int), arg0 = .int n₁₀ ∧ (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₁₀ : Int) («%result₂₂» : Int), arg0 = .int n₁₀ ∧ res = .int «%result₂₂» ∧ (isSInt32 «%result₂₂») ∧ («%result₂₂» = (2 * n₁₀))
      | _, _, _, _ => False }

/-- The contract on integers and records of a loop of `twice`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop16_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₁₀, .int i₁₇, .int s₁₈] => (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 i₁₇) ∧ (isSInt32 s₁₈) ∧ ((0 ≤ i₁₇) ∧ (i₁₇ ≤ n₁₀)) ∧ (s₁₈ = (2 * i₁₇))
    | _ => False
  post := fun
    | [.int n₁₀, .int i₁₇, .int s₁₈, .int «%result₂₂»] => (isSInt32 «%result₂₂») ∧ («%result₂₂» = (2 * n₁₀))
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
theorem twice₂₁_body : twice₂₁_fn.BodyOk loopContracts [twice₂₁_fn, count₈_fn] := by
  intro va μ ⟨n₁₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨10, "n"⟩] [] []
    (fun «%result₂₂» : Int => (isSInt32 «%result₂₂») ∧ («%result₂₂» = (2 * n₁₀)))
    [(⟨21, "twice"⟩, none), (⟨8, "count"⟩, none)] [none, none] [.int loop16_ispec] [(⟨16, "%loop"⟩, ⟨2, [⟨10, "n"⟩], [.int, .int], false⟩)]
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.forallInt (.eq (.tmp 2) (.var ⟨10, "n"⟩)) (.and (.forallInt .tt (.forallInt .tt (.imp (.app 5 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))]) (.forallInt (.imp (.lt (.tmp 3) (.tmp 2)) (.eq (.tmp 5) (.add (.tmp 4) (.lit 2)))) (.and (.imp (.lt (.tmp 3) (.tmp 2)) (.and (.le (.lit (-2147483648)) (.tmp 5)) (.le (.tmp 5) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 3) (.tmp 2)) (.eq (.tmp 6) (.tmp 5))) (.and (.imp (.lt (.tmp 3) (.tmp 2)) (.app 5 [(.int (.var ⟨10, "n"⟩)), (.int (.add (.tmp 3) (.lit 1))), (.int (.tmp 6))])) (.forallInt (.imp (.lt (.tmp 3) (.tmp 2)) (.app 6 [(.int (.var ⟨10, "n"⟩)), (.int (.add (.tmp 3) (.lit 1))), (.int (.tmp 6)), (.int (.tmp 7))])) (.forallInt (.imp (.not (.lt (.tmp 3) (.tmp 2))) (.eq (.tmp 8) (.tmp 4))) (.forallInt (.and (.imp (.lt (.tmp 3) (.tmp 2)) (.eq (.tmp 9) (.tmp 7))) (.imp (.not (.lt (.tmp 3) (.tmp 2))) (.eq (.tmp 9) (.tmp 8)))) (.app 6 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4)), (.int (.tmp 9))]))))))))))) (.and (.app 5 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0))]) (.forallInt (.app 6 [(.int (.var ⟨10, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0)), (.int (.tmp 3))]) (.app 0 [(.int (.tmp 3))])))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop16_link⟩, trivial⟩)
    (fun r _ h => .intro n₁₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → (∀ t2 : Int, (t2 = n₁₀) → ((∀ t3 : Int, True → (∀ t4 : Int, True → (((isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 t3) ∧ (isSInt32 t4) ∧ ((0 ≤ t3) ∧ (t3 ≤ n₁₀)) ∧ (t4 = (2 * t3))) → (∀ t5 : Int, ((t3 < t2) → (t5 = (t4 + (2 : Int)))) → (((t3 < t2) → (((-2147483648 : Int) ≤ t5) ∧ (t5 ≤ (2147483647 : Int)))) ∧ (∀ t6 : Int, ((t3 < t2) → (t6 = t5)) → (((t3 < t2) → ((isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 (t3 + (1 : Int))) ∧ (isSInt32 t6) ∧ ((0 ≤ (t3 + (1 : Int))) ∧ ((t3 + (1 : Int)) ≤ n₁₀)) ∧ (t6 = (2 * (t3 + (1 : Int)))))) ∧ (∀ t7 : Int, ((t3 < t2) → ((isSInt32 t7) ∧ (t7 = (2 * n₁₀)))) → (∀ t8 : Int, ((¬ (t3 < t2)) → (t8 = t4)) → (∀ t9 : Int, (((t3 < t2) → (t9 = t7)) ∧ ((¬ (t3 < t2)) → (t9 = t8))) → ((isSInt32 t9) ∧ (t9 = (2 * n₁₀))))))))))))) ∧ (((isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000)) ∧ (isSInt32 t1) ∧ (isSInt32 t0) ∧ ((0 ≤ t1) ∧ (t1 ≤ n₁₀)) ∧ (t0 = (2 * t1))) ∧ (∀ t3 : Int, ((isSInt32 t3) ∧ (t3 = (2 * n₁₀))) → ((isSInt32 t3) ∧ (t3 = (2 * n₁₀))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₂₁_correct : twice₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₂₁_fn, count₈_fn]) (.cons (.cons .nil count₈_body) twice₂₁_body) (by simp)

/-- `let down n = ...`, with its contract. -/
def down₃₀_fn : RecFun where
  name := ⟨30, "down"⟩
  recursive := false
  x := ⟨23, "n"⟩
  body := (.letrec ⟨26, "%loop"⟩ ⟨27, "n"⟩ (.ite (.binop .gt (.var ⟨27, "n"⟩) (.int 0)) (.letin ⟨29, "n"⟩ (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨27, "n"⟩) (.int 1)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨26, "%loop"⟩) (.var ⟨29, "n"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨24, "n"⟩ (.var ⟨27, "n"⟩) (.var ⟨24, "n"⟩)))) (.app (.var ⟨26, "%loop"⟩) (.var ⟨23, "n"⟩)))
  ρ := [(⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₂₃ : Int), arg0 = .int n₂₃ ∧ (isSInt32 n₂₃) ∧ ((0 ≤ n₂₃) ∧ (n₂₃ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₂₃ : Int) («%result₃₁» : Int), arg0 = .int n₂₃ ∧ res = .int «%result₃₁» ∧ (isSInt32 «%result₃₁») ∧ («%result₃₁» = 0)
      | _, _, _, _ => False }

/-- The contract on integers and records of a loop of `down`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop26_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₂₃, .int n₂₇] => (isSInt32 n₂₃) ∧ ((0 ≤ n₂₃) ∧ (n₂₃ ≤ 1000)) ∧ (isSInt32 n₂₇) ∧ ((0 ≤ n₂₇) ∧ (n₂₇ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₂₃, .int n₂₇, .int «%result₃₁»] => (isSInt32 «%result₃₁») ∧ («%result₃₁» = 0)
    | _ => False

/-- `loop26_ispec` says what the contract of the loop says. -/
theorem loop26_link :
    (Vc.LocalSpec.int loop26_ispec).LocalLink loopContracts ⟨26, "%loop"⟩ [⟨23, "n"⟩]
      [.int] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₂₃], ⟨hn₂₃, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop26_ispec] at h
      generalize hvs : List.map Value.int [n₂₃] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, _, rfl, hn₂₃, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop26_ispec] at hp
      generalize hvs : List.map Value.int [n₂₃] ++ ns = vs at hp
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
        obtain ⟨n₂₇, n₂₃', harg0, hn₂₃', h⟩ := h
        rw [hn₂₃] at hn₂₃'
        cases hn₂₃'
        subst harg0
        exact ⟨⟨⟨_, rfl⟩, trivial⟩, h⟩
      | [] => exact h.elim
      | _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop26_ispec] at hp
      generalize hvs : List.map Value.int [n₂₃] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨r, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `down`. If the proof fails, write one by hand. -/
theorem down₃₀_body : down₃₀_fn.BodyOk loopContracts [down₃₀_fn, twice₂₁_fn, count₈_fn] := by
  intro va μ ⟨n₂₃, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨23, "n"⟩] [] []
    (fun «%result₃₁» : Int => (isSInt32 «%result₃₁») ∧ («%result₃₁» = 0))
    [(⟨30, "down"⟩, none), (⟨21, "twice"⟩, none), (⟨8, "count"⟩, none)] [none, none, none] [.int loop26_ispec] [(⟨26, "%loop"⟩, ⟨3, [⟨23, "n"⟩], [.int], false⟩)]
    (.and (.forallInt .tt (.imp (.app 7 [(.int (.var ⟨23, "n"⟩)), (.int (.tmp 0))]) (.forallInt (.imp (.lt (.lit 0) (.tmp 0)) (.eq (.tmp 1) (.sub (.tmp 0) (.lit 1)))) (.and (.imp (.lt (.lit 0) (.tmp 0)) (.and (.le (.lit (-2147483648)) (.tmp 1)) (.le (.tmp 1) (.lit 2147483647)))) (.forallInt (.imp (.lt (.lit 0) (.tmp 0)) (.eq (.tmp 2) (.tmp 1))) (.and (.imp (.lt (.lit 0) (.tmp 0)) (.app 7 [(.int (.var ⟨23, "n"⟩)), (.int (.tmp 2))])) (.forallInt (.imp (.lt (.lit 0) (.tmp 0)) (.app 8 [(.int (.var ⟨23, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 3))])) (.forallInt (.imp (.not (.lt (.lit 0) (.tmp 0))) (.eq (.tmp 4) (.tmp 0))) (.forallInt (.and (.imp (.lt (.lit 0) (.tmp 0)) (.eq (.tmp 5) (.tmp 3))) (.imp (.not (.lt (.lit 0) (.tmp 0))) (.eq (.tmp 5) (.tmp 4)))) (.app 8 [(.int (.var ⟨23, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 5))])))))))))) (.and (.app 7 [(.int (.var ⟨23, "n"⟩)), (.int (.var ⟨23, "n"⟩))]) (.forallInt (.app 8 [(.int (.var ⟨23, "n"⟩)), (.int (.var ⟨23, "n"⟩)), (.int (.tmp 0))]) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop26_link⟩, trivial⟩)
    (fun r _ h => .intro n₂₃ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((∀ t0 : Int, True → (((isSInt32 n₂₃) ∧ ((0 ≤ n₂₃) ∧ (n₂₃ ≤ 1000)) ∧ (isSInt32 t0) ∧ ((0 ≤ t0) ∧ (t0 ≤ 1000))) → (∀ t1 : Int, (((0 : Int) < t0) → (t1 = (t0 - (1 : Int)))) → ((((0 : Int) < t0) → (((-2147483648 : Int) ≤ t1) ∧ (t1 ≤ (2147483647 : Int)))) ∧ (∀ t2 : Int, (((0 : Int) < t0) → (t2 = t1)) → ((((0 : Int) < t0) → ((isSInt32 n₂₃) ∧ ((0 ≤ n₂₃) ∧ (n₂₃ ≤ 1000)) ∧ (isSInt32 t2) ∧ ((0 ≤ t2) ∧ (t2 ≤ 1000)))) ∧ (∀ t3 : Int, (((0 : Int) < t0) → ((isSInt32 t3) ∧ (t3 = 0))) → (∀ t4 : Int, ((¬ ((0 : Int) < t0)) → (t4 = t0)) → (∀ t5 : Int, ((((0 : Int) < t0) → (t5 = t3)) ∧ ((¬ ((0 : Int) < t0)) → (t5 = t4))) → ((isSInt32 t5) ∧ (t5 = 0))))))))))) ∧ (((isSInt32 n₂₃) ∧ ((0 ≤ n₂₃) ∧ (n₂₃ ≤ 1000)) ∧ (isSInt32 n₂₃) ∧ ((0 ≤ n₂₃) ∧ (n₂₃ ≤ 1000))) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ (t0 = 0)) → ((isSInt32 t0) ∧ (t0 = 0))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `down` meets its contract: every call of `down` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem down₃₀_correct : down₃₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [down₃₀_fn, twice₂₁_fn, count₈_fn]) (.cons (.cons (.cons .nil count₈_body) twice₂₁_body) down₃₀_body) (by simp)

/-- `let tens n = ...`, with its contract. -/
def tens₄₈_fn : RecFun where
  name := ⟨48, "tens"⟩
  recursive := false
  x := ⟨32, "n"⟩
  body := (.letin ⟨33, "s"⟩ (.int 0) (.letin ⟨36, "%start"⟩ (.int 0) (.letin ⟨37, "%end"⟩ (.var ⟨32, "n"⟩) (.letrec ⟨38, "%loop"⟩ ⟨39, "i"⟩ (.lam ⟨40, "s"⟩ (.ite (.binop .lt (.var ⟨39, "i"⟩) (.var ⟨37, "%end"⟩)) (.letin ⟨41, "%start"⟩ (.int 0) (.letin ⟨42, "%end"⟩ (.int 10) (.letrec ⟨43, "%loop"⟩ ⟨44, "j"⟩ (.lam ⟨45, "s"⟩ (.ite (.binop .lt (.var ⟨44, "j"⟩) (.var ⟨42, "%end"⟩)) (.letin ⟨47, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨45, "s"⟩) (.int 1)) (.letin ⟨46, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨43, "%loop"⟩) (.binop .add (.var ⟨44, "j"⟩) (.int 1))) (.var ⟨47, "s"⟩))) (.app (.app (.var ⟨38, "%loop"⟩) (.binop .add (.var ⟨39, "i"⟩) (.int 1))) (.var ⟨45, "s"⟩)))) (.app (.app (.var ⟨43, "%loop"⟩) (.var ⟨41, "%start"⟩)) (.var ⟨40, "s"⟩))))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨34, "s"⟩ (.var ⟨40, "s"⟩) (.var ⟨34, "s"⟩))))) (.app (.app (.var ⟨38, "%loop"⟩) (.var ⟨36, "%start"⟩)) (.var ⟨33, "s"⟩))))))
  ρ := [(⟨30, "down"⟩, down₃₀_fn.clos), (⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₃₂ : Int), arg0 = .int n₃₂ ∧ (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₃₂ : Int) («%result₄₉» : Int), arg0 = .int n₃₂ ∧ res = .int «%result₄₉» ∧ (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂))
      | _, _, _, _ => False }

/-- The contract on integers and records of a loop of `tens`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop38_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₃₂, .int i₃₉, .int s₄₀] => (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 i₃₉) ∧ (isSInt32 s₄₀) ∧ (((0 ≤ i₃₉) ∧ (i₃₉ ≤ n₃₂)) ∧ (s₄₀ = (10 * i₃₉)))
    | _ => False
  post := fun
    | [.int n₃₂, .int i₃₉, .int s₄₀, .int «%result₄₉»] => (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂))
    | _ => False

/-- `loop38_ispec` says what the contract of the loop says. -/
theorem loop38_link :
    (Vc.LocalSpec.int loop38_ispec).LocalLink loopContracts ⟨38, "%loop"⟩ [⟨32, "n"⟩]
      [.int, .int] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₃₂], ⟨hn₃₂, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop38_ispec] at h
      generalize hvs : List.map Value.int [n₃₂] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, _, _, rfl, rfl, hn₃₂, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop38_ispec] at hp
      generalize hvs : List.map Value.int [n₃₂] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        obtain ⟨n₃₂', r, hn₃₂', hv, h⟩ := h
        rw [hn₃₂] at hn₃₂'
        cases hn₃₂'
        exact ⟨r, hv, h⟩
      · exact hp.elim
    · intro vs _ h
      match vs with
      | [arg0, arg1] =>
        obtain ⟨i₃₉, s₄₀, n₃₂', harg0, harg1, hn₃₂', h⟩ := h
        rw [hn₃₂] at hn₃₂'
        cases hn₃₂'
        subst harg0 harg1
        exact ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩, h⟩
      | [] => exact h.elim
      | [_] => exact h.elim
      | _ :: _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop38_ispec] at hp
      generalize hvs : List.map Value.int [n₃₂] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, r, hn₃₂, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The contract on integers and records of a loop of `tens`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop43_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₃₂, .int i₃₉, .int j₄₄, .int s₄₅] => (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 j₄₄) ∧ (isSInt32 s₄₅) ∧ (((((0 ≤ j₄₄) ∧ (j₄₄ ≤ 10)) ∧ (0 ≤ i₃₉)) ∧ (i₃₉ < n₃₂)) ∧ (s₄₅ = ((10 * i₃₉) + j₄₄)))
    | _ => False
  post := fun
    | [.int n₃₂, .int i₃₉, .int j₄₄, .int s₄₅, .int «%result₄₉»] => (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂))
    | _ => False

/-- `loop43_ispec` says what the contract of the loop says. -/
theorem loop43_link :
    (Vc.LocalSpec.int loop43_ispec).LocalLink loopContracts ⟨43, "%loop"⟩ [⟨32, "n"⟩, ⟨39, "i"⟩]
      [.int, .int] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₃₂, i₃₉], ⟨hn₃₂, hi₃₉, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop43_ispec] at h
      generalize hvs : List.map Value.int [n₃₂, i₃₉] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl, rfl⟩ := hvs
        exact ⟨_, _, _, _, rfl, rfl, hn₃₂, hi₃₉, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop43_ispec] at hp
      generalize hvs : List.map Value.int [n₃₂, i₃₉] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl, rfl⟩ := hvs
        obtain ⟨n₃₂', r, hn₃₂', hv, h⟩ := h
        rw [hn₃₂] at hn₃₂'
        cases hn₃₂'
        exact ⟨r, hv, h⟩
      · exact hp.elim
    · intro vs _ h
      match vs with
      | [arg0, arg1] =>
        obtain ⟨j₄₄, s₄₅, n₃₂', i₃₉', harg0, harg1, hn₃₂', hi₃₉', h⟩ := h
        rw [hn₃₂] at hn₃₂'
        cases hn₃₂'
        rw [hi₃₉] at hi₃₉'
        cases hi₃₉'
        subst harg0 harg1
        exact ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩, h⟩
      | [] => exact h.elim
      | [_] => exact h.elim
      | _ :: _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop43_ispec] at hp
      generalize hvs : List.map Value.int [n₃₂, i₃₉] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl, rfl⟩ := hvs
        exact ⟨_, r, hn₃₂, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | [_], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `tens`. If the proof fails, write one by hand. -/
theorem tens₄₈_body : tens₄₈_fn.BodyOk loopContracts [tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn] := by
  intro va μ ⟨n₃₂, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨32, "n"⟩] [] []
    (fun «%result₄₉» : Int => (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂)))
    [(⟨48, "tens"⟩, none), (⟨30, "down"⟩, none), (⟨21, "twice"⟩, none), (⟨8, "count"⟩, none)] [none, none, none, none] [.int loop38_ispec, .int loop43_ispec] [(⟨38, "%loop"⟩, ⟨4, [⟨32, "n"⟩], [.int, .int], false⟩), (⟨43, "%loop"⟩, ⟨5, [⟨32, "n"⟩, ⟨39, "i"⟩], [.int, .int], false⟩)]
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.forallInt (.eq (.tmp 2) (.var ⟨32, "n"⟩)) (.and (.forallInt .tt (.forallInt .tt (.imp (.app 9 [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))]) (.forallInt (.imp (.lt (.tmp 3) (.tmp 2)) (.eq (.tmp 5) (.lit 0))) (.forallInt (.imp (.lt (.tmp 3) (.tmp 2)) (.eq (.tmp 6) (.lit 10))) (.and (.imp (.lt (.tmp 3) (.tmp 2)) (.forallInt .tt (.forallInt .tt (.imp (.app 11 [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 7)), (.int (.tmp 8))]) (.forallInt (.imp (.lt (.tmp 7) (.tmp 6)) (.eq (.tmp 9) (.add (.tmp 8) (.lit 1)))) (.and (.imp (.lt (.tmp 7) (.tmp 6)) (.and (.le (.lit (-2147483648)) (.tmp 9)) (.le (.tmp 9) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 7) (.tmp 6)) (.eq (.tmp 10) (.tmp 9))) (.and (.imp (.lt (.tmp 7) (.tmp 6)) (.app 11 [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 3)), (.int (.add (.tmp 7) (.lit 1))), (.int (.tmp 10))])) (.forallInt (.imp (.lt (.tmp 7) (.tmp 6)) (.app 12 [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 3)), (.int (.add (.tmp 7) (.lit 1))), (.int (.tmp 10)), (.int (.tmp 11))])) (.and (.imp (.not (.lt (.tmp 7) (.tmp 6))) (.app 9 [(.int (.var ⟨32, "n"⟩)), (.int (.add (.tmp 3) (.lit 1))), (.int (.tmp 8))])) (.forallInt (.imp (.not (.lt (.tmp 7) (.tmp 6))) (.app 10 [(.int (.var ⟨32, "n"⟩)), (.int (.add (.tmp 3) (.lit 1))), (.int (.tmp 8)), (.int (.tmp 12))])) (.forallInt (.and (.imp (.lt (.tmp 7) (.tmp 6)) (.eq (.tmp 13) (.tmp 11))) (.imp (.not (.lt (.tmp 7) (.tmp 6))) (.eq (.tmp 13) (.tmp 12)))) (.app 12 [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 7)), (.int (.tmp 8)), (.int (.tmp 13))]))))))))))))) (.and (.imp (.lt (.tmp 3) (.tmp 2)) (.app 11 [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 5)), (.int (.tmp 4))])) (.forallInt (.imp (.lt (.tmp 3) (.tmp 2)) (.app 12 [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 5)), (.int (.tmp 4)), (.int (.tmp 7))])) (.forallInt (.imp (.not (.lt (.tmp 3) (.tmp 2))) (.eq (.tmp 8) (.tmp 4))) (.forallInt (.and (.imp (.lt (.tmp 3) (.tmp 2)) (.eq (.tmp 9) (.tmp 7))) (.imp (.not (.lt (.tmp 3) (.tmp 2))) (.eq (.tmp 9) (.tmp 8)))) (.app 10 [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4)), (.int (.tmp 9))]))))))))))) (.and (.app 9 [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0))]) (.forallInt (.app 10 [(.int (.var ⟨32, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0)), (.int (.tmp 3))]) (.app 0 [(.int (.tmp 3))])))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop38_link⟩, ⟨by decide, _, rfl, rfl, loop43_link⟩, trivial⟩)
    (fun r _ h => .intro n₃₂ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → (∀ t2 : Int, (t2 = n₃₂) → ((∀ t3 : Int, True → (∀ t4 : Int, True → (((isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 t3) ∧ (isSInt32 t4) ∧ (((0 ≤ t3) ∧ (t3 ≤ n₃₂)) ∧ (t4 = (10 * t3)))) → (∀ t5 : Int, ((t3 < t2) → (t5 = (0 : Int))) → (∀ t6 : Int, ((t3 < t2) → (t6 = (10 : Int))) → (((t3 < t2) → (∀ t7 : Int, True → (∀ t8 : Int, True → (((isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 t7) ∧ (isSInt32 t8) ∧ (((((0 ≤ t7) ∧ (t7 ≤ 10)) ∧ (0 ≤ t3)) ∧ (t3 < n₃₂)) ∧ (t8 = ((10 * t3) + t7)))) → (∀ t9 : Int, ((t7 < t6) → (t9 = (t8 + (1 : Int)))) → (((t7 < t6) → (((-2147483648 : Int) ≤ t9) ∧ (t9 ≤ (2147483647 : Int)))) ∧ (∀ t10 : Int, ((t7 < t6) → (t10 = t9)) → (((t7 < t6) → ((isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 (t7 + (1 : Int))) ∧ (isSInt32 t10) ∧ (((((0 ≤ (t7 + (1 : Int))) ∧ ((t7 + (1 : Int)) ≤ 10)) ∧ (0 ≤ t3)) ∧ (t3 < n₃₂)) ∧ (t10 = ((10 * t3) + (t7 + (1 : Int))))))) ∧ (∀ t11 : Int, ((t7 < t6) → ((isSInt32 t11) ∧ (t11 = (10 * n₃₂)))) → (((¬ (t7 < t6)) → ((isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 (t3 + (1 : Int))) ∧ (isSInt32 t8) ∧ (((0 ≤ (t3 + (1 : Int))) ∧ ((t3 + (1 : Int)) ≤ n₃₂)) ∧ (t8 = (10 * (t3 + (1 : Int))))))) ∧ (∀ t12 : Int, ((¬ (t7 < t6)) → ((isSInt32 t12) ∧ (t12 = (10 * n₃₂)))) → (∀ t13 : Int, (((t7 < t6) → (t13 = t11)) ∧ ((¬ (t7 < t6)) → (t13 = t12))) → ((isSInt32 t13) ∧ (t13 = (10 * n₃₂))))))))))))))) ∧ (((t3 < t2) → ((isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 t5) ∧ (isSInt32 t4) ∧ (((((0 ≤ t5) ∧ (t5 ≤ 10)) ∧ (0 ≤ t3)) ∧ (t3 < n₃₂)) ∧ (t4 = ((10 * t3) + t5))))) ∧ (∀ t7 : Int, ((t3 < t2) → ((isSInt32 t7) ∧ (t7 = (10 * n₃₂)))) → (∀ t8 : Int, ((¬ (t3 < t2)) → (t8 = t4)) → (∀ t9 : Int, (((t3 < t2) → (t9 = t7)) ∧ ((¬ (t3 < t2)) → (t9 = t8))) → ((isSInt32 t9) ∧ (t9 = (10 * n₃₂))))))))))))) ∧ (((isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100)) ∧ (isSInt32 t1) ∧ (isSInt32 t0) ∧ (((0 ≤ t1) ∧ (t1 ≤ n₃₂)) ∧ (t0 = (10 * t1)))) ∧ (∀ t3 : Int, ((isSInt32 t3) ∧ (t3 = (10 * n₃₂))) → ((isSInt32 t3) ∧ (t3 = (10 * n₃₂))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `tens` meets its contract: every call of `tens` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem tens₄₈_correct : tens₄₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn]) (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₁_body) down₃₀_body) tens₄₈_body) (by simp)

/-- `let steps n = ...`, without a contract: it gets the empty contract. Its proof
    says that `steps` doesn't fail on integers. -/
def steps₅₈_fn : RecFun where
  name := ⟨58, "steps"⟩
  recursive := false
  x := ⟨50, "n"⟩
  body := (.letin ⟨51, "i"⟩ (.int 0) (.letrec ⟨54, "%loop"⟩ ⟨55, "i"⟩ (.ite (.ite (.binop .lt (.var ⟨55, "i"⟩) (.var ⟨50, "n"⟩)) (.binop .lt (.var ⟨55, "i"⟩) (.int 100)) (.bool false)) (.letin ⟨57, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨55, "i"⟩) (.int 1)) (.letin ⟨56, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨54, "%loop"⟩) (.var ⟨57, "i"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨52, "i"⟩ (.var ⟨55, "i"⟩) (.var ⟨52, "i"⟩)))) (.app (.var ⟨54, "%loop"⟩) (.var ⟨51, "i"⟩))))
  ρ := [(⟨48, "tens"⟩, tens₄₈_fn.clos), (⟨30, "down"⟩, down₃₀_fn.clos), (⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₅₀ : Int), arg0 = .int n₅₀ ∧ (isSInt32 n₅₀)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₅₀ : Int) (result : Int), arg0 = .int n₅₀ ∧ res = .int result ∧ (isSInt32 result)
      | _, _, _, _ => False }

/-- The contract on integers and records of a loop of `steps`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop54_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₅₀, .int i₅₅] => (isSInt32 n₅₀) ∧ (isSInt32 i₅₅) ∧ ((0 ≤ i₅₅) ∧ (i₅₅ ≤ 100))
    | _ => False
  post := fun
    | [.int n₅₀, .int i₅₅, .int result] => (isSInt32 result)
    | _ => False

/-- `loop54_ispec` says what the contract of the loop says. -/
theorem loop54_link :
    (Vc.LocalSpec.int loop54_ispec).LocalLink loopContracts ⟨54, "%loop"⟩ [⟨50, "n"⟩]
      [.int] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₅₀], ⟨hn₅₀, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop54_ispec] at h
      generalize hvs : List.map Value.int [n₅₀] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, _, rfl, hn₅₀, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop54_ispec] at hp
      generalize hvs : List.map Value.int [n₅₀] ++ ns = vs at hp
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
        obtain ⟨i₅₅, n₅₀', harg0, hn₅₀', h⟩ := h
        rw [hn₅₀] at hn₅₀'
        cases hn₅₀'
        subst harg0
        exact ⟨⟨⟨_, rfl⟩, trivial⟩, h⟩
      | [] => exact h.elim
      | _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop54_ispec] at hp
      generalize hvs : List.map Value.int [n₅₀] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨r, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `steps`. If the proof fails, write one by hand. -/
theorem steps₅₈_body : steps₅₈_fn.BodyOk loopContracts [steps₅₈_fn, tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn] := by
  intro va μ ⟨n₅₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨50, "n"⟩] [] []
    (fun result : Int => (isSInt32 result))
    [(⟨58, "steps"⟩, none), (⟨48, "tens"⟩, none), (⟨30, "down"⟩, none), (⟨21, "twice"⟩, none), (⟨8, "count"⟩, none)] [none, none, none, none, none] [.int loop54_ispec] [(⟨54, "%loop"⟩, ⟨5, [⟨50, "n"⟩], [.int], false⟩)]
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.and (.forallInt .tt (.imp (.app 11 [(.int (.var ⟨50, "n"⟩)), (.int (.tmp 1))]) (.forallInt (.imp (.and (.lt (.tmp 1) (.var ⟨50, "n"⟩)) (.lt (.tmp 1) (.lit 100))) (.eq (.tmp 2) (.add (.tmp 1) (.lit 1)))) (.and (.imp (.and (.lt (.tmp 1) (.var ⟨50, "n"⟩)) (.lt (.tmp 1) (.lit 100))) (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647)))) (.forallInt (.imp (.and (.lt (.tmp 1) (.var ⟨50, "n"⟩)) (.lt (.tmp 1) (.lit 100))) (.eq (.tmp 3) (.tmp 2))) (.and (.imp (.and (.lt (.tmp 1) (.var ⟨50, "n"⟩)) (.lt (.tmp 1) (.lit 100))) (.app 11 [(.int (.var ⟨50, "n"⟩)), (.int (.tmp 3))])) (.forallInt (.imp (.and (.lt (.tmp 1) (.var ⟨50, "n"⟩)) (.lt (.tmp 1) (.lit 100))) (.app 12 [(.int (.var ⟨50, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))])) (.forallInt (.imp (.not (.and (.lt (.tmp 1) (.var ⟨50, "n"⟩)) (.lt (.tmp 1) (.lit 100)))) (.eq (.tmp 5) (.tmp 1))) (.forallInt (.and (.imp (.and (.lt (.tmp 1) (.var ⟨50, "n"⟩)) (.lt (.tmp 1) (.lit 100))) (.eq (.tmp 6) (.tmp 4))) (.imp (.not (.and (.lt (.tmp 1) (.var ⟨50, "n"⟩)) (.lt (.tmp 1) (.lit 100)))) (.eq (.tmp 6) (.tmp 5)))) (.app 12 [(.int (.var ⟨50, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 6))])))))))))) (.and (.app 11 [(.int (.var ⟨50, "n"⟩)), (.int (.tmp 0))]) (.forallInt (.app 12 [(.int (.var ⟨50, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))]) (.app 0 [(.int (.tmp 1))])))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop54_link⟩, trivial⟩)
    (fun r _ h => .intro n₅₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → ((∀ t1 : Int, True → (((isSInt32 n₅₀) ∧ (isSInt32 t1) ∧ ((0 ≤ t1) ∧ (t1 ≤ 100))) → (∀ t2 : Int, (((t1 < n₅₀) ∧ (t1 < (100 : Int))) → (t2 = (t1 + (1 : Int)))) → ((((t1 < n₅₀) ∧ (t1 < (100 : Int))) → (((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int)))) ∧ (∀ t3 : Int, (((t1 < n₅₀) ∧ (t1 < (100 : Int))) → (t3 = t2)) → ((((t1 < n₅₀) ∧ (t1 < (100 : Int))) → ((isSInt32 n₅₀) ∧ (isSInt32 t3) ∧ ((0 ≤ t3) ∧ (t3 ≤ 100)))) ∧ (∀ t4 : Int, (((t1 < n₅₀) ∧ (t1 < (100 : Int))) → ((isSInt32 t4))) → (∀ t5 : Int, ((¬ ((t1 < n₅₀) ∧ (t1 < (100 : Int)))) → (t5 = t1)) → (∀ t6 : Int, ((((t1 < n₅₀) ∧ (t1 < (100 : Int))) → (t6 = t4)) ∧ ((¬ ((t1 < n₅₀) ∧ (t1 < (100 : Int)))) → (t6 = t5))) → ((isSInt32 t6))))))))))) ∧ (((isSInt32 n₅₀) ∧ (isSInt32 t0) ∧ ((0 ≤ t0) ∧ (t0 ≤ 100))) ∧ (∀ t1 : Int, ((isSInt32 t1)) → ((isSInt32 t1)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `steps` meets its contract: every call of `steps` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem steps₅₈_correct : steps₅₈_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [steps₅₈_fn, tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₁_body) down₃₀_body) tens₄₈_body) steps₅₈_body) (by simp)

/-- The contract of `steps` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def steps₅₈_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₅₀] => (isSInt32 n₅₀)
    | _ => False
  post := fun
    | [.int n₅₀, .int result] => (isSInt32 result)
    | _ => False

/-- `steps₅₈_ispec` says what the contract of `steps` says. -/
theorem steps₅₈_link : steps₅₈_ispec.Link steps₅₈_fn.spec := by
  constructor
  · intro vs _ h
    simp only [steps₅₈_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [steps₅₈_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `tens` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def tens₄₈_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₃₂] => (isSInt32 n₃₂) ∧ ((0 ≤ n₃₂) ∧ (n₃₂ ≤ 100))
    | _ => False
  post := fun
    | [.int n₃₂, .int «%result₄₉»] => (isSInt32 «%result₄₉») ∧ («%result₄₉» = (10 * n₃₂))
    | _ => False

/-- `tens₄₈_ispec` says what the contract of `tens` says. -/
theorem tens₄₈_link : tens₄₈_ispec.Link tens₄₈_fn.spec := by
  constructor
  · intro vs _ h
    simp only [tens₄₈_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [tens₄₈_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `down` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def down₃₀_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₂₃] => (isSInt32 n₂₃) ∧ ((0 ≤ n₂₃) ∧ (n₂₃ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₂₃, .int «%result₃₁»] => (isSInt32 «%result₃₁») ∧ («%result₃₁» = 0)
    | _ => False

/-- `down₃₀_ispec` says what the contract of `down` says. -/
theorem down₃₀_link : down₃₀_ispec.Link down₃₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [down₃₀_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [down₃₀_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `twice` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def twice₂₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₁₀] => (isSInt32 n₁₀) ∧ ((0 ≤ n₁₀) ∧ (n₁₀ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₁₀, .int «%result₂₂»] => (isSInt32 «%result₂₂») ∧ («%result₂₂» = (2 * n₁₀))
    | _ => False

/-- `twice₂₁_ispec` says what the contract of `twice` says. -/
theorem twice₂₁_link : twice₂₁_ispec.Link twice₂₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [twice₂₁_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [twice₂₁_ispec] at hp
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
    | [.int n₀, .int «%result₉»] => (isSInt32 «%result₉») ∧ («%result₉» = n₀)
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
def loop69_ispec : Vc.IntSpec where
  pre := fun
    | [.int k₇₀, .int s₇₁] => (isSInt32 k₇₀) ∧ (isSInt32 s₇₁) ∧ (((0 ≤ k₇₀) ∧ (k₇₀ ≤ 5)) ∧ (s₇₁ = (3 * k₇₀)))
    | _ => False
  post := fun
    | [.int k₇₀, .int s₇₁, .int result] => True
    | _ => False

/-- `loop69_ispec` says what the contract of the loop says. -/
theorem loop69_link :
    (Vc.LocalSpec.int loop69_ispec).LocalLink loopContracts ⟨69, "%loop"⟩ []
      [.int, .int] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [], _ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop69_ispec] at h
      generalize hvs : List.map Value.int [] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl⟩ := hvs
        exact ⟨_, _, rfl, rfl, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop69_ispec] at hp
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
        obtain ⟨k₇₀, s₇₁, harg0, harg1, h⟩ := h
        subst harg0 harg1
        exact ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩, h⟩
      | [] => exact h.elim
      | [_] => exact h.elim
      | _ :: _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop69_ispec] at hp
      generalize hvs : List.map Value.int [] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl⟩ := hvs
        exact ⟨r, rfl, h⟩
      · exact hp.elim
  | _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)


/-- The proof obligation of the top-level expression `(let _ = (steps 7) in (let s = 0 in (let %start = 0 in (let %end = 5 in (let rec %loop k = (fun s -> (if (k < %end) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop (k + 1)) s)) else (let %call = () in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))) in ((%loop %start) s))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [steps₅₈_fn, tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn] (.letin ⟨59, "_"⟩ (.app (.var ⟨58, "steps"⟩) (.int 7)) (.letin ⟨60, "s"⟩ (.int 0) (.letin ⟨67, "%start"⟩ (.int 0) (.letin ⟨68, "%end"⟩ (.int 5) (.letrec ⟨69, "%loop"⟩ ⟨70, "k"⟩ (.lam ⟨71, "s"⟩ (.ite (.binop .lt (.var ⟨70, "k"⟩) (.var ⟨68, "%end"⟩)) (.letin ⟨73, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨71, "s"⟩) (.int 3)) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨69, "%loop"⟩) (.binop .add (.var ⟨70, "k"⟩) (.int 1))) (.var ⟨73, "s"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨61, "s"⟩ (.var ⟨71, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨21, "twice"⟩) (.int 4))) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨30, "down"⟩) (.int 5))) (.letin ⟨63, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨48, "tens"⟩) (.int 2))) (.letin ⟨64, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨61, "s"⟩)) (.letin ⟨65, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))) (.app (.app (.var ⟨69, "%loop"⟩) (.var ⟨67, "%start"⟩)) (.var ⟨60, "s"⟩))))))) (fun _ _ => True) [(⟨58, "steps"⟩, steps₅₈_fn.clos), (⟨48, "tens"⟩, tens₄₈_fn.clos), (⟨30, "down"⟩, down₃₀_fn.clos), (⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ := by
  apply Vc.vc_top_loops [(⟨58, "steps"⟩, some 1), (⟨48, "tens"⟩, some 1), (⟨30, "down"⟩, some 1), (⟨21, "twice"⟩, some 1), (⟨8, "count"⟩, some 1)] [some steps₅₈_ispec, some tens₄₈_ispec, some down₃₀_ispec, some twice₂₁_ispec, some count₈_ispec] [.int loop69_ispec] [(⟨69, "%loop"⟩, ⟨5, [], [.int, .int], false⟩)]
    (.and (.app 1 [(.int (.lit 7))]) (.forallInt (.app 2 [(.int (.lit 7)), (.int (.tmp 0))]) (.forallInt (.eq (.tmp 1) (.tmp 0)) (.forallInt (.eq (.tmp 2) (.lit 0)) (.forallInt (.eq (.tmp 3) (.lit 0)) (.forallInt (.eq (.tmp 4) (.lit 5)) (.and (.forallInt .tt (.forallInt .tt (.imp (.app 11 [(.int (.tmp 5)), (.int (.tmp 6))]) (.forallInt (.imp (.lt (.tmp 5) (.tmp 4)) (.eq (.tmp 7) (.add (.tmp 6) (.lit 3)))) (.and (.imp (.lt (.tmp 5) (.tmp 4)) (.and (.le (.lit (-2147483648)) (.tmp 7)) (.le (.tmp 7) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 5) (.tmp 4)) (.eq (.tmp 8) (.tmp 7))) (.and (.imp (.lt (.tmp 5) (.tmp 4)) (.app 11 [(.int (.add (.tmp 5) (.lit 1))), (.int (.tmp 8))])) (.forallInt (.imp (.lt (.tmp 5) (.tmp 4)) (.app 12 [(.int (.add (.tmp 5) (.lit 1))), (.int (.tmp 8)), (.int (.tmp 9))])) (.forallInt (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.eq (.tmp 10) (.tmp 6))) (.and (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.app 9 [(.int (.lit 3))])) (.forallInt (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.app 10 [(.int (.lit 3)), (.int (.tmp 11))])) (.and (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.app 7 [(.int (.lit 4))])) (.forallInt (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.app 8 [(.int (.lit 4)), (.int (.tmp 12))])) (.forallInt (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.eq (.tmp 13) (.add (.tmp 11) (.tmp 12)))) (.and (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.and (.le (.lit (-2147483648)) (.tmp 13)) (.le (.tmp 13) (.lit 2147483647)))) (.and (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.app 5 [(.int (.lit 5))])) (.forallInt (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.app 6 [(.int (.lit 5)), (.int (.tmp 14))])) (.forallInt (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.eq (.tmp 15) (.add (.tmp 13) (.tmp 14)))) (.and (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.and (.le (.lit (-2147483648)) (.tmp 15)) (.le (.tmp 15) (.lit 2147483647)))) (.and (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.app 3 [(.int (.lit 2))])) (.forallInt (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.app 4 [(.int (.lit 2)), (.int (.tmp 16))])) (.forallInt (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.eq (.tmp 17) (.add (.tmp 15) (.tmp 16)))) (.and (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.and (.le (.lit (-2147483648)) (.tmp 17)) (.le (.tmp 17) (.lit 2147483647)))) (.forallInt (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.eq (.tmp 18) (.add (.tmp 17) (.tmp 10)))) (.and (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.and (.le (.lit (-2147483648)) (.tmp 18)) (.le (.tmp 18) (.lit 2147483647)))) (.forallInt (.and (.imp (.lt (.tmp 5) (.tmp 4)) (.eq (.tmp 19) (.tmp 9))) (.imp (.not (.lt (.tmp 5) (.tmp 4))) (.eq (.tmp 19) (.tmp 18)))) (.app 12 [(.int (.tmp 5)), (.int (.tmp 6)), (.int (.tmp 19))]))))))))))))))))))))))))))) (.app 11 [(.int (.tmp 3)), (.int (.tmp 2))]))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨steps₅₈_link, tens₄₈_link, down₃₀_link, twice₂₁_link, count₈_link, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop69_link⟩, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isSInt32 (7 : Int))) ∧ (∀ t0 : Int, ((isSInt32 t0)) → (∀ t1 : Int, (t1 = t0) → (∀ t2 : Int, (t2 = (0 : Int)) → (∀ t3 : Int, (t3 = (0 : Int)) → (∀ t4 : Int, (t4 = (5 : Int)) → ((∀ t5 : Int, True → (∀ t6 : Int, True → (((isSInt32 t5) ∧ (isSInt32 t6) ∧ (((0 ≤ t5) ∧ (t5 ≤ 5)) ∧ (t6 = (3 * t5)))) → (∀ t7 : Int, ((t5 < t4) → (t7 = (t6 + (3 : Int)))) → (((t5 < t4) → (((-2147483648 : Int) ≤ t7) ∧ (t7 ≤ (2147483647 : Int)))) ∧ (∀ t8 : Int, ((t5 < t4) → (t8 = t7)) → (((t5 < t4) → ((isSInt32 (t5 + (1 : Int))) ∧ (isSInt32 t8) ∧ (((0 ≤ (t5 + (1 : Int))) ∧ ((t5 + (1 : Int)) ≤ 5)) ∧ (t8 = (3 * (t5 + (1 : Int))))))) ∧ (∀ t9 : Int, ((t5 < t4) → (True)) → (∀ t10 : Int, ((¬ (t5 < t4)) → (t10 = t6)) → (((¬ (t5 < t4)) → ((isSInt32 (3 : Int)) ∧ ((0 ≤ (3 : Int)) ∧ ((3 : Int) ≤ 1000)))) ∧ (∀ t11 : Int, ((¬ (t5 < t4)) → ((isSInt32 t11) ∧ (t11 = (3 : Int)))) → (((¬ (t5 < t4)) → ((isSInt32 (4 : Int)) ∧ ((0 ≤ (4 : Int)) ∧ ((4 : Int) ≤ 1000)))) ∧ (∀ t12 : Int, ((¬ (t5 < t4)) → ((isSInt32 t12) ∧ (t12 = (2 * (4 : Int))))) → (∀ t13 : Int, ((¬ (t5 < t4)) → (t13 = (t11 + t12))) → (((¬ (t5 < t4)) → (((-2147483648 : Int) ≤ t13) ∧ (t13 ≤ (2147483647 : Int)))) ∧ (((¬ (t5 < t4)) → ((isSInt32 (5 : Int)) ∧ ((0 ≤ (5 : Int)) ∧ ((5 : Int) ≤ 1000)))) ∧ (∀ t14 : Int, ((¬ (t5 < t4)) → ((isSInt32 t14) ∧ (t14 = 0))) → (∀ t15 : Int, ((¬ (t5 < t4)) → (t15 = (t13 + t14))) → (((¬ (t5 < t4)) → (((-2147483648 : Int) ≤ t15) ∧ (t15 ≤ (2147483647 : Int)))) ∧ (((¬ (t5 < t4)) → ((isSInt32 (2 : Int)) ∧ ((0 ≤ (2 : Int)) ∧ ((2 : Int) ≤ 100)))) ∧ (∀ t16 : Int, ((¬ (t5 < t4)) → ((isSInt32 t16) ∧ (t16 = (10 * (2 : Int))))) → (∀ t17 : Int, ((¬ (t5 < t4)) → (t17 = (t15 + t16))) → (((¬ (t5 < t4)) → (((-2147483648 : Int) ≤ t17) ∧ (t17 ≤ (2147483647 : Int)))) ∧ (∀ t18 : Int, ((¬ (t5 < t4)) → (t18 = (t17 + t10))) → (((¬ (t5 < t4)) → (((-2147483648 : Int) ≤ t18) ∧ (t18 ≤ (2147483647 : Int)))) ∧ (∀ t19 : Int, (((t5 < t4) → (t19 = t9)) ∧ ((¬ (t5 < t4)) → (t19 = t18))) → (True))))))))))))))))))))))))))) ∧ ((isSInt32 t3) ∧ (isSInt32 t2) ∧ (((0 ≤ t3) ∧ (t3 ≤ 5)) ∧ (t2 = (3 * t3)))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let _ = (steps 7) in (let s = 0 in (let %start = 0 in (let %end = 5 in (let rec %loop k = (fun s -> (if (k < %end) then (let s = (let %r = (s + 3) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in ((%loop (k + 1)) s)) else (let %call = () in (let s = s in (let %r = ((let %r = ((let %r = ((let %r = ((count 3) + (twice 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (down 5)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (tens 2)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))) in ((%loop %start) s))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨59, "_"⟩ (.app (.var ⟨58, "steps"⟩) (.int 7)) (.letin ⟨60, "s"⟩ (.int 0) (.letin ⟨67, "%start"⟩ (.int 0) (.letin ⟨68, "%end"⟩ (.int 5) (.letrec ⟨69, "%loop"⟩ ⟨70, "k"⟩ (.lam ⟨71, "s"⟩ (.ite (.binop .lt (.var ⟨70, "k"⟩) (.var ⟨68, "%end"⟩)) (.letin ⟨73, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨71, "s"⟩) (.int 3)) (.letin ⟨72, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨69, "%loop"⟩) (.binop .add (.var ⟨70, "k"⟩) (.int 1))) (.var ⟨73, "s"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨61, "s"⟩ (.var ⟨71, "s"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨8, "count"⟩) (.int 3)) (.app (.var ⟨21, "twice"⟩) (.int 4))) (.letin ⟨62, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨30, "down"⟩) (.int 5))) (.letin ⟨63, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨48, "tens"⟩) (.int 2))) (.letin ⟨64, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨61, "s"⟩)) (.letin ⟨65, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))) (.app (.app (.var ⟨69, "%loop"⟩) (.var ⟨67, "%start"⟩)) (.var ⟨60, "s"⟩))))))) (fun _ _ => True) [(⟨58, "steps"⟩, steps₅₈_fn.clos), (⟨48, "tens"⟩, tens₄₈_fn.clos), (⟨30, "down"⟩, down₃₀_fn.clos), (⟨21, "twice"⟩, twice₂₁_fn.clos), (⟨8, "count"⟩, count₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [steps₅₈_fn, tens₄₈_fn, down₃₀_fn, twice₂₁_fn, count₈_fn]) (.cons (.cons (.cons (.cons (.cons .nil count₈_body) twice₂₁_body) down₃₀_body) tens₄₈_body) steps₅₈_body) (top1_wp μ)
