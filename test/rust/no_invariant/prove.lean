import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 3 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (x₄ : Int) (x₀ : Int), arg0 = .int x₄ ∧ ρ.lookup ⟨0, "x"⟩ = some (.int x₀) ∧ (isSInt32 x₀) ∧ (isSInt32 x₄)
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₈» : Int), res = .int «%result₈» ∧ (isSInt32 «%result₈») ∧ («%result₈» ≤ 0) }
  | 12 => some <| fun ρ => {
      pre := fun
        | [arg0], _ => ∃ (x₁₃ : Int) (x₉ : Int), arg0 = .int x₁₃ ∧ ρ.lookup ⟨9, "x"⟩ = some (.int x₉) ∧ (isSInt32 x₉) ∧ (isSInt32 x₁₃)
        | _, _ => False
      post := fun _ _ res _ => ∃ («%result₁₇» : Int), res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ ((«%result₁₇» ≤ 0) ∨ («%result₁₇» ≥ 1000)) }
  | _ => none

/-- `let halve x = ...`, with its contract. -/
def halve₇_fn : RecFun where
  name := ⟨7, "halve"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letrec ⟨3, "%loop"⟩ ⟨4, "x"⟩ (.ite (.binop .gt (.var ⟨4, "x"⟩) (.int 0)) (.letin ⟨6, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .div (.var ⟨4, "x"⟩) (.int 2)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨3, "%loop"⟩) (.var ⟨6, "x"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨1, "x"⟩ (.var ⟨4, "x"⟩) (.var ⟨1, "x"⟩)))) (.app (.var ⟨3, "%loop"⟩) (.var ⟨0, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₀ : Int) («%result₈» : Int), arg0 = .int x₀ ∧ res = .int «%result₈» ∧ (isSInt32 «%result₈») ∧ («%result₈» ≤ 0)
      | _, _, _, _ => False }

/-- The contract on integers of a loop of `halve`, for the proof by `vc`: the values of
    the names that it reads, then its parameters. -/
def loop3_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀, .int x₄] => (isSInt32 x₀) ∧ (isSInt32 x₄)
    | _ => False
  post := fun
    | [.int x₀, .int x₄, .int «%result₈»] => (isSInt32 «%result₈») ∧ («%result₈» ≤ 0)
    | _ => False

/-- `loop3_ispec` says what the contract of the loop says. -/
theorem loop3_link :
    loop3_ispec.LocalLink loopContracts ⟨3, "%loop"⟩ [⟨0, "x"⟩] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [x₀], ⟨hx₀, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop3_ispec] at h
      generalize hvs : List.map Value.int [x₀] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, _, rfl, hx₀, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop3_ispec] at hp
      generalize hvs : List.map Value.int [x₀] ++ ns = vs at hp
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
        obtain ⟨x₄, x₀', harg0, hx₀', h⟩ := h
        rw [hx₀] at hx₀'
        cases hx₀'
        subst harg0
        exact ⟨[x₄], rfl, h⟩
      | [] => exact h.elim
      | _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop3_ispec] at hp
      generalize hvs : List.map Value.int [x₀] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨r, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `halve`. If the proof fails, write one by hand. -/
theorem halve₇_body : halve₇_fn.BodyOk loopContracts [halve₇_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "x"⟩] [] []
    (fun «%result₈» : Int => (isSInt32 «%result₈») ∧ («%result₈» ≤ 0))
    [(⟨7, "halve"⟩, none)] [none, some loop3_ispec] [(⟨3, "%loop"⟩, 1, [⟨0, "x"⟩])]
    (.and (.allTmp .tt (.imp (.app 3 [(.int (.var ⟨0, "x"⟩)), (.int (.tmp 0))]) (.and (.imp (.lt (.lit 0) (.tmp 0)) (.not (.eq (.lit 2) (.lit 0)))) (.allTmp (.imp (.lt (.lit 0) (.tmp 0)) (.eq (.tmp 1) (.div (.tmp 0) (.lit 2)))) (.allTmp (.imp (.lt (.lit 0) (.tmp 0)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 1)) (.iff (.not (.eq (.tmp 2) (.lit 0))) (.le (.tmp 1) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 1))) (.iff (.not (.eq (.tmp 2) (.lit 0))) .ff)))) (.and (.imp (.lt (.lit 0) (.tmp 0)) (.not (.eq (.tmp 2) (.lit 0)))) (.allTmp (.imp (.lt (.lit 0) (.tmp 0)) (.eq (.tmp 3) (.tmp 1))) (.and (.imp (.lt (.lit 0) (.tmp 0)) (.app 3 [(.int (.var ⟨0, "x"⟩)), (.int (.tmp 3))])) (.allTmp (.imp (.lt (.lit 0) (.tmp 0)) (.app 4 [(.int (.var ⟨0, "x"⟩)), (.int (.tmp 3)), (.int (.tmp 4))])) (.allTmp (.imp (.not (.lt (.lit 0) (.tmp 0))) (.eq (.tmp 5) (.tmp 0))) (.allTmp (.and (.imp (.lt (.lit 0) (.tmp 0)) (.eq (.tmp 6) (.tmp 4))) (.imp (.not (.lt (.lit 0) (.tmp 0))) (.eq (.tmp 6) (.tmp 5)))) (.app 4 [(.int (.var ⟨0, "x"⟩)), (.int (.tmp 0)), (.int (.tmp 6))])))))))))))) (.and (.app 3 [(.int (.var ⟨0, "x"⟩)), (.int (.var ⟨0, "x"⟩))]) (.allTmp (.app 4 [(.int (.var ⟨0, "x"⟩)), (.int (.var ⟨0, "x"⟩)), (.int (.tmp 0))]) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) (by exact ⟨⟨_, rfl, loop3_link⟩, trivial⟩)
    (fun r _ h => .intro x₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((∀ t0 : Int, True → (((isSInt32 x₀) ∧ (isSInt32 t0)) → ((((0 : Int) < t0) → (¬ ((2 : Int) = (0 : Int)))) ∧ (∀ t1 : Int, (((0 : Int) < t0) → (t1 = (Int.tdiv t0 (2 : Int)))) → (∀ t2 : Int, (((0 : Int) < t0) → ((((-2147483648 : Int) ≤ t1) → ((¬ (t2 = (0 : Int))) ↔ (t1 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t1)) → ((¬ (t2 = (0 : Int))) ↔ False)))) → ((((0 : Int) < t0) → (¬ (t2 = (0 : Int)))) ∧ (∀ t3 : Int, (((0 : Int) < t0) → (t3 = t1)) → ((((0 : Int) < t0) → ((isSInt32 x₀) ∧ (isSInt32 t3))) ∧ (∀ t4 : Int, (((0 : Int) < t0) → ((isSInt32 t4) ∧ (t4 ≤ 0))) → (∀ t5 : Int, ((¬ ((0 : Int) < t0)) → (t5 = t0)) → (∀ t6 : Int, ((((0 : Int) < t0) → (t6 = t4)) ∧ ((¬ ((0 : Int) < t0)) → (t6 = t5))) → ((isSInt32 t6) ∧ (t6 ≤ 0))))))))))))) ∧ (((isSInt32 x₀) ∧ (isSInt32 x₀)) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ (t0 ≤ 0)) → ((isSInt32 t0) ∧ (t0 ≤ 0))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `halve` meets its contract: every call of `halve` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem halve₇_correct : halve₇_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [halve₇_fn]) (.cons .nil halve₇_body) (by simp)

/-- `let grow x = ...`, with its contract. -/
def grow₁₆_fn : RecFun where
  name := ⟨16, "grow"⟩
  recursive := false
  x := ⟨9, "x"⟩
  body := (.letrec ⟨12, "%loop"⟩ ⟨13, "x"⟩ (.ite (.ite (.binop .gt (.var ⟨13, "x"⟩) (.int 0)) (.binop .lt (.var ⟨13, "x"⟩) (.int 1000)) (.bool false)) (.letin ⟨15, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨13, "x"⟩) (.int 2)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨15, "x"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨10, "x"⟩ (.var ⟨13, "x"⟩) (.var ⟨10, "x"⟩)))) (.app (.var ⟨12, "%loop"⟩) (.var ⟨9, "x"⟩)))
  ρ := [(⟨7, "halve"⟩, halve₇_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₉ : Int), arg0 = .int x₉ ∧ (isSInt32 x₉)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₉ : Int) («%result₁₇» : Int), arg0 = .int x₉ ∧ res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ ((«%result₁₇» ≤ 0) ∨ («%result₁₇» ≥ 1000))
      | _, _, _, _ => False }

/-- The contract on integers of a loop of `grow`, for the proof by `vc`: the values of
    the names that it reads, then its parameters. -/
def loop12_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₉, .int x₁₃] => (isSInt32 x₉) ∧ (isSInt32 x₁₃)
    | _ => False
  post := fun
    | [.int x₉, .int x₁₃, .int «%result₁₇»] => (isSInt32 «%result₁₇») ∧ ((«%result₁₇» ≤ 0) ∨ («%result₁₇» ≥ 1000))
    | _ => False

/-- `loop12_ispec` says what the contract of the loop says. -/
theorem loop12_link :
    loop12_ispec.LocalLink loopContracts ⟨12, "%loop"⟩ [⟨9, "x"⟩] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [x₉], ⟨hx₉, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop12_ispec] at h
      generalize hvs : List.map Value.int [x₉] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, _, rfl, hx₉, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop12_ispec] at hp
      generalize hvs : List.map Value.int [x₉] ++ ns = vs at hp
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
        obtain ⟨x₁₃, x₉', harg0, hx₉', h⟩ := h
        rw [hx₉] at hx₉'
        cases hx₉'
        subst harg0
        exact ⟨[x₁₃], rfl, h⟩
      | [] => exact h.elim
      | _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop12_ispec] at hp
      generalize hvs : List.map Value.int [x₉] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨r, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `grow`. If the proof fails, write one by hand. -/
theorem grow₁₆_body : grow₁₆_fn.BodyOk loopContracts [grow₁₆_fn, halve₇_fn] := by
  intro va μ ⟨x₉, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨9, "x"⟩] [] []
    (fun «%result₁₇» : Int => (isSInt32 «%result₁₇») ∧ ((«%result₁₇» ≤ 0) ∨ («%result₁₇» ≥ 1000)))
    [(⟨16, "grow"⟩, none), (⟨7, "halve"⟩, none)] [none, none, some loop12_ispec] [(⟨12, "%loop"⟩, 2, [⟨9, "x"⟩])]
    (.and (.allTmp .tt (.imp (.app 5 [(.int (.var ⟨9, "x"⟩)), (.int (.tmp 0))]) (.allTmp (.and (.imp (.lt (.lit 0) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.lt (.tmp 0) (.lit 1000)))) (.imp (.not (.lt (.lit 0) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.allTmp (.imp (.not (.eq (.tmp 1) (.lit 0))) (.eq (.tmp 2) (.mul (.tmp 0) (.lit 2)))) (.allTmp (.imp (.not (.eq (.tmp 1) (.lit 0))) (.and (.imp (.le (.lit (-2147483648)) (.tmp 2)) (.iff (.not (.eq (.tmp 3) (.lit 0))) (.le (.tmp 2) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 2))) (.iff (.not (.eq (.tmp 3) (.lit 0))) .ff)))) (.and (.imp (.not (.eq (.tmp 1) (.lit 0))) (.not (.eq (.tmp 3) (.lit 0)))) (.allTmp (.imp (.not (.eq (.tmp 1) (.lit 0))) (.eq (.tmp 4) (.tmp 2))) (.and (.imp (.not (.eq (.tmp 1) (.lit 0))) (.app 5 [(.int (.var ⟨9, "x"⟩)), (.int (.tmp 4))])) (.allTmp (.imp (.not (.eq (.tmp 1) (.lit 0))) (.app 6 [(.int (.var ⟨9, "x"⟩)), (.int (.tmp 4)), (.int (.tmp 5))])) (.allTmp (.imp (.not (.not (.eq (.tmp 1) (.lit 0)))) (.eq (.tmp 6) (.tmp 0))) (.allTmp (.and (.imp (.not (.eq (.tmp 1) (.lit 0))) (.eq (.tmp 7) (.tmp 5))) (.imp (.not (.not (.eq (.tmp 1) (.lit 0)))) (.eq (.tmp 7) (.tmp 6)))) (.app 6 [(.int (.var ⟨9, "x"⟩)), (.int (.tmp 0)), (.int (.tmp 7))])))))))))))) (.and (.app 5 [(.int (.var ⟨9, "x"⟩)), (.int (.var ⟨9, "x"⟩))]) (.allTmp (.app 6 [(.int (.var ⟨9, "x"⟩)), (.int (.var ⟨9, "x"⟩)), (.int (.tmp 0))]) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) (by exact ⟨⟨_, rfl, loop12_link⟩, trivial⟩)
    (fun r _ h => .intro x₉ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((∀ t0 : Int, True → (((isSInt32 x₉) ∧ (isSInt32 t0)) → (∀ t1 : Int, ((((0 : Int) < t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 < (1000 : Int)))) ∧ ((¬ ((0 : Int) < t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → (∀ t2 : Int, ((¬ (t1 = (0 : Int))) → (t2 = (t0 * (2 : Int)))) → (∀ t3 : Int, ((¬ (t1 = (0 : Int))) → ((((-2147483648 : Int) ≤ t2) → ((¬ (t3 = (0 : Int))) ↔ (t2 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t2)) → ((¬ (t3 = (0 : Int))) ↔ False)))) → (((¬ (t1 = (0 : Int))) → (¬ (t3 = (0 : Int)))) ∧ (∀ t4 : Int, ((¬ (t1 = (0 : Int))) → (t4 = t2)) → (((¬ (t1 = (0 : Int))) → ((isSInt32 x₉) ∧ (isSInt32 t4))) ∧ (∀ t5 : Int, ((¬ (t1 = (0 : Int))) → ((isSInt32 t5) ∧ ((t5 ≤ 0) ∨ (t5 ≥ 1000)))) → (∀ t6 : Int, ((¬ (¬ (t1 = (0 : Int)))) → (t6 = t0)) → (∀ t7 : Int, (((¬ (t1 = (0 : Int))) → (t7 = t5)) ∧ ((¬ (¬ (t1 = (0 : Int)))) → (t7 = t6))) → ((isSInt32 t7) ∧ ((t7 ≤ 0) ∨ (t7 ≥ 1000)))))))))))))) ∧ (((isSInt32 x₉) ∧ (isSInt32 x₉)) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ ((t0 ≤ 0) ∨ (t0 ≥ 1000))) → ((isSInt32 t0) ∧ ((t0 ≤ 0) ∨ (t0 ≥ 1000)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `grow` meets its contract: every call of `grow` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem grow₁₆_correct : grow₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [grow₁₆_fn, halve₇_fn]) (.cons (.cons .nil halve₇_body) grow₁₆_body) (by simp)

/-- The contract of `grow` on integers and lists, for the calls in the proofs by `vc`. -/
def grow₁₆_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₉] => (isSInt32 x₉)
    | _ => False
  post := fun
    | [.int x₉, .int «%result₁₇»] => (isSInt32 «%result₁₇») ∧ ((«%result₁₇» ≤ 0) ∨ («%result₁₇» ≥ 1000))
    | _ => False

/-- `grow₁₆_ispec` says what the contract of `grow` says. -/
theorem grow₁₆_link : grow₁₆_ispec.Link grow₁₆_fn.spec := by
  constructor
  · intro vs _ h
    simp only [grow₁₆_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [grow₁₆_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `halve` on integers and lists, for the calls in the proofs by `vc`. -/
def halve₇_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀] => (isSInt32 x₀)
    | _ => False
  post := fun
    | [.int x₀, .int «%result₈»] => (isSInt32 «%result₈») ∧ («%result₈» ≤ 0)
    | _ => False

/-- `halve₇_ispec` says what the contract of `halve` says. -/
theorem halve₇_link : halve₇_ispec.Link halve₇_fn.spec := by
  constructor
  · intro vs _ h
    simp only [halve₇_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [halve₇_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let _ = (halve 37) in (grow 3))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [grow₁₆_fn, halve₇_fn] (.letin ⟨18, "_"⟩ (.app (.var ⟨7, "halve"⟩) (.int 37)) (.app (.var ⟨16, "grow"⟩) (.int 3))) (fun _ _ => True) [(⟨16, "grow"⟩, grow₁₆_fn.clos), (⟨7, "halve"⟩, halve₇_fn.clos)] μ := by
  apply Vc.vc_top [(⟨16, "grow"⟩, some 1), (⟨7, "halve"⟩, some 1)] [some grow₁₆_ispec, some halve₇_ispec]
    (.and (.app 3 [(.int (.lit 37))]) (.allTmp (.app 4 [(.int (.lit 37)), (.int (.tmp 0))]) (.allTmp (.eq (.tmp 1) (.tmp 0)) (.app 1 [(.int (.lit 3))]))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨grow₁₆_link, halve₇_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isSInt32 (37 : Int))) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ (t0 ≤ 0)) → (∀ t1 : Int, (t1 = t0) → ((isSInt32 (3 : Int))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let _ = (halve 37) in (grow 3))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨18, "_"⟩ (.app (.var ⟨7, "halve"⟩) (.int 37)) (.app (.var ⟨16, "grow"⟩) (.int 3))) (fun _ _ => True) [(⟨16, "grow"⟩, grow₁₆_fn.clos), (⟨7, "halve"⟩, halve₇_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [grow₁₆_fn, halve₇_fn]) (.cons (.cons .nil halve₇_body) grow₁₆_body) (top1_wp μ)
