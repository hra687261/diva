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

/-- The contract of `count` on integers and lists, for the calls in the proofs by `vc`. -/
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

/-- The proof obligation of the top-level expression `(count 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [count₈_fn] (.app (.var ⟨8, "count"⟩) (.int 5)) (fun _ _ => True) [(⟨8, "count"⟩, count₈_fn.clos)] μ := by
  apply Vc.vc_top [(⟨8, "count"⟩, some 1)] [some count₈_ispec]
    (.app 1 [(.int (.lit 5))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨count₈_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((isSInt32 (5 : Int)) ∧ ((0 ≤ (5 : Int)) ∧ ((5 : Int) ≤ 1000)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(count 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨8, "count"⟩) (.int 5)) (fun _ _ => True) [(⟨8, "count"⟩, count₈_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [count₈_fn]) (.cons .nil count₈_body) (top1_wp μ)
