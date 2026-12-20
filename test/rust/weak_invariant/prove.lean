import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 6 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (i₇ : Int) (s₈ : Int) (n₀ : Int), arg0 = .int i₇ ∧ arg1 = .int s₈ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 i₇) ∧ (isSInt32 s₈) ∧ ((0 ≤ i₇) ∧ (i₇ ≤ n₀))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₀ : Int) («%result₁₂» : Int), ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ res = .int «%result₁₂» ∧ (isSInt32 «%result₁₂») ∧ («%result₁₂» = (2 * n₀)) }
  | _ => none

/-- `let twice n = ...`, with its contract. -/
def twice₁₁_fn : RecFun where
  name := ⟨11, "twice"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨4, "%start"⟩ (.int 0) (.letin ⟨5, "%end"⟩ (.var ⟨0, "n"⟩) (.letrec ⟨6, "%loop"⟩ ⟨7, "i"⟩ (.lam ⟨8, "s"⟩ (.ite (.binop .lt (.var ⟨7, "i"⟩) (.var ⟨5, "%end"⟩)) (.letin ⟨10, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "s"⟩) (.int 2)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨6, "%loop"⟩) (.binop .add (.var ⟨7, "i"⟩) (.int 1))) (.var ⟨10, "s"⟩))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨2, "s"⟩ (.var ⟨8, "s"⟩) (.var ⟨2, "s"⟩))))) (.app (.app (.var ⟨6, "%loop"⟩) (.var ⟨4, "%start"⟩)) (.var ⟨1, "s"⟩))))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) («%result₁₂» : Int), arg0 = .int n₀ ∧ res = .int «%result₁₂» ∧ (isSInt32 «%result₁₂») ∧ («%result₁₂» = (2 * n₀))
      | _, _, _, _ => False }

/-- The contract on integers of a loop of `twice`, for the proof by `vc`: the values of
    the names that it reads, then its parameters. -/
def loop6_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₀, .int i₇, .int s₈] => (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 i₇) ∧ (isSInt32 s₈) ∧ ((0 ≤ i₇) ∧ (i₇ ≤ n₀))
    | _ => False
  post := fun
    | [.int n₀, .int i₇, .int s₈, .int «%result₁₂»] => (isSInt32 «%result₁₂») ∧ («%result₁₂» = (2 * n₀))
    | _ => False

/-- `loop6_ispec` says what the contract of the loop says. -/
theorem loop6_link :
    loop6_ispec.LocalLink loopContracts ⟨6, "%loop"⟩ [⟨0, "n"⟩] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₀], ⟨hn₀, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop6_ispec] at h
      generalize hvs : List.map Value.int [n₀] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, _, _, rfl, rfl, hn₀, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop6_ispec] at hp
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
      | [arg0, arg1] =>
        obtain ⟨i₇, s₈, n₀', harg0, harg1, hn₀', h⟩ := h
        rw [hn₀] at hn₀'
        cases hn₀'
        subst harg0 harg1
        exact ⟨[i₇, s₈], rfl, h⟩
      | [] => exact h.elim
      | [_] => exact h.elim
      | _ :: _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop6_ispec] at hp
      generalize hvs : List.map Value.int [n₀] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, r, hn₀, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₁_body : twice₁₁_fn.BodyOk loopContracts [twice₁₁_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "n"⟩] [] []
    (fun «%result₁₂» : Int => (isSInt32 «%result₁₂») ∧ («%result₁₂» = (2 * n₀)))
    [(⟨11, "twice"⟩, none)] [none, some loop6_ispec] [(⟨6, "%loop"⟩, 1, [⟨0, "n"⟩])]
    (.allTmp (.eq (.tmp 0) (.lit 0)) (.allTmp (.eq (.tmp 1) (.lit 0)) (.allTmp (.eq (.tmp 2) (.var ⟨0, "n"⟩)) (.and (.allTmp .tt (.allTmp .tt (.imp (.app 3 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4))]) (.allTmp (.imp (.lt (.tmp 3) (.tmp 2)) (.eq (.tmp 5) (.add (.tmp 4) (.lit 2)))) (.allTmp (.imp (.lt (.tmp 3) (.tmp 2)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 5)) (.iff (.not (.eq (.tmp 6) (.lit 0))) (.le (.tmp 5) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 5))) (.iff (.not (.eq (.tmp 6) (.lit 0))) .ff)))) (.and (.imp (.lt (.tmp 3) (.tmp 2)) (.not (.eq (.tmp 6) (.lit 0)))) (.allTmp (.imp (.lt (.tmp 3) (.tmp 2)) (.eq (.tmp 7) (.tmp 5))) (.and (.imp (.lt (.tmp 3) (.tmp 2)) (.app 3 [(.int (.var ⟨0, "n"⟩)), (.int (.add (.tmp 3) (.lit 1))), (.int (.tmp 7))])) (.allTmp (.imp (.lt (.tmp 3) (.tmp 2)) (.app 4 [(.int (.var ⟨0, "n"⟩)), (.int (.add (.tmp 3) (.lit 1))), (.int (.tmp 7)), (.int (.tmp 8))])) (.allTmp (.imp (.not (.lt (.tmp 3) (.tmp 2))) (.eq (.tmp 9) (.tmp 4))) (.allTmp (.and (.imp (.lt (.tmp 3) (.tmp 2)) (.eq (.tmp 10) (.tmp 8))) (.imp (.not (.lt (.tmp 3) (.tmp 2))) (.eq (.tmp 10) (.tmp 9)))) (.app 4 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 3)), (.int (.tmp 4)), (.int (.tmp 10))])))))))))))) (.and (.app 3 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0))]) (.allTmp (.app 4 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 1)), (.int (.tmp 0)), (.int (.tmp 3))]) (.app 0 [(.int (.tmp 3))])))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) (by exact ⟨⟨_, rfl, loop6_link⟩, trivial⟩)
    (fun r _ h => .intro n₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → (∀ t2 : Int, (t2 = n₀) → ((∀ t3 : Int, True → (∀ t4 : Int, True → (((isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 t3) ∧ (isSInt32 t4) ∧ ((0 ≤ t3) ∧ (t3 ≤ n₀))) → (∀ t5 : Int, ((t3 < t2) → (t5 = (t4 + (2 : Int)))) → (∀ t6 : Int, ((t3 < t2) → ((((-2147483648 : Int) ≤ t5) → ((¬ (t6 = (0 : Int))) ↔ (t5 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t5)) → ((¬ (t6 = (0 : Int))) ↔ False)))) → (((t3 < t2) → (¬ (t6 = (0 : Int)))) ∧ (∀ t7 : Int, ((t3 < t2) → (t7 = t5)) → (((t3 < t2) → ((isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 (t3 + (1 : Int))) ∧ (isSInt32 t7) ∧ ((0 ≤ (t3 + (1 : Int))) ∧ ((t3 + (1 : Int)) ≤ n₀)))) ∧ (∀ t8 : Int, ((t3 < t2) → ((isSInt32 t8) ∧ (t8 = (2 * n₀)))) → (∀ t9 : Int, ((¬ (t3 < t2)) → (t9 = t4)) → (∀ t10 : Int, (((t3 < t2) → (t10 = t8)) ∧ ((¬ (t3 < t2)) → (t10 = t9))) → ((isSInt32 t10) ∧ (t10 = (2 * n₀)))))))))))))) ∧ (((isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 t1) ∧ (isSInt32 t0) ∧ ((0 ≤ t1) ∧ (t1 ≤ n₀))) ∧ (∀ t3 : Int, ((isSInt32 t3) ∧ (t3 = (2 * n₀))) → ((isSInt32 t3) ∧ (t3 = (2 * n₀))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₁_correct : twice₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₁_fn]) (.cons .nil twice₁₁_body) (by simp)

/-- The contract of `twice` on integers and lists, for the calls in the proofs by `vc`. -/
def twice₁₁_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₀] => (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₀, .int «%result₁₂»] => (isSInt32 «%result₁₂») ∧ («%result₁₂» = (2 * n₀))
    | _ => False

/-- `twice₁₁_ispec` says what the contract of `twice` says. -/
theorem twice₁₁_link : twice₁₁_ispec.Link twice₁₁_fn.spec := by
  constructor
  · intro vs _ h
    simp only [twice₁₁_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [twice₁₁_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(twice 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₁_fn] (.app (.var ⟨11, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨11, "twice"⟩, twice₁₁_fn.clos)] μ := by
  apply Vc.vc_top [(⟨11, "twice"⟩, some 1)] [some twice₁₁_ispec]
    (.app 1 [(.int (.lit 5))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨twice₁₁_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((isSInt32 (5 : Int)) ∧ ((0 ≤ (5 : Int)) ∧ ((5 : Int) ≤ 1000)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(twice 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨11, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨11, "twice"⟩, twice₁₁_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₁_fn]) (.cons .nil twice₁₁_body) (top1_wp μ)
