import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 5 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ («%i₆» : Int) (s₇ : Int) (n₀ : Int), arg0 = .int «%i₆» ∧ arg1 = .int s₇ ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 «%i₆») ∧ (isSInt32 s₇) ∧ (((0 ≤ «%i₆») ∧ («%i₆» ≤ n₀)) ∧ (s₇ = (2 * «%i₆»)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₀ : Int) («%result₁₄» : Int), ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ res = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») ∧ («%result₁₄» = (2 * n₀)) }
  | _ => none

/-- `let twice n = ...`, with its contract. -/
def twice₁₃_fn : RecFun where
  name := ⟨13, "twice"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "s"⟩ (.int 0) (.letin ⟨2, "%n"⟩ (.var ⟨0, "n"⟩) (.letrec ⟨5, "%loop"⟩ ⟨6, "%i"⟩ (.lam ⟨7, "s"⟩ (.ite (.binop .lt (.var ⟨6, "%i"⟩) (.var ⟨2, "%n"⟩)) (.letin ⟨8, "i"⟩ (.var ⟨6, "%i"⟩) (.letin ⟨10, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨7, "s"⟩) (.int 2)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨12, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨8, "i"⟩) (.int 100)) (.letin ⟨11, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨5, "%loop"⟩) (.binop .add (.var ⟨6, "%i"⟩) (.int 1))) (.var ⟨10, "s"⟩))))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨3, "s"⟩ (.var ⟨7, "s"⟩) (.var ⟨3, "s"⟩))))) (.app (.app (.var ⟨5, "%loop"⟩) (.int 0)) (.var ⟨1, "s"⟩)))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) («%result₁₄» : Int), arg0 = .int n₀ ∧ res = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») ∧ («%result₁₄» = (2 * n₀))
      | _, _, _, _ => False }

/-- The contract on integers of a loop of `twice`, for the proof by `vc`: the values of
    the names that it reads, then its parameters. -/
def loop5_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₀, .int «%i₆», .int s₇] => (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 «%i₆») ∧ (isSInt32 s₇) ∧ (((0 ≤ «%i₆») ∧ («%i₆» ≤ n₀)) ∧ (s₇ = (2 * «%i₆»)))
    | _ => False
  post := fun
    | [.int n₀, .int «%i₆», .int s₇, .int «%result₁₄»] => (isSInt32 «%result₁₄») ∧ («%result₁₄» = (2 * n₀))
    | _ => False

/-- `loop5_ispec` says what the contract of the loop says. -/
theorem loop5_link :
    loop5_ispec.LocalLink loopContracts ⟨5, "%loop"⟩ [⟨0, "n"⟩] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₀], ⟨hn₀, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop5_ispec] at h
      generalize hvs : List.map Value.int [n₀] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, _, _, rfl, rfl, hn₀, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop5_ispec] at hp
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
        obtain ⟨«%i₆», s₇, n₀', harg0, harg1, hn₀', h⟩ := h
        rw [hn₀] at hn₀'
        cases hn₀'
        subst harg0 harg1
        exact ⟨[«%i₆», s₇], rfl, h⟩
      | [] => exact h.elim
      | [_] => exact h.elim
      | _ :: _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop5_ispec] at hp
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
theorem twice₁₃_body : twice₁₃_fn.BodyOk loopContracts [twice₁₃_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "n"⟩] [] []
    (fun «%result₁₄» : Int => (isSInt32 «%result₁₄») ∧ («%result₁₄» = (2 * n₀)))
    [(⟨13, "twice"⟩, none)] [none, some loop5_ispec] [(⟨5, "%loop"⟩, 1, [⟨0, "n"⟩])]
    (.allTmp (.eq (.tmp 0) (.lit 0)) (.allTmp (.eq (.tmp 1) (.var ⟨0, "n"⟩)) (.and (.allTmp .tt (.allTmp .tt (.imp (.app 3 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 3))]) (.allTmp (.imp (.lt (.tmp 2) (.tmp 1)) (.eq (.tmp 4) (.tmp 2))) (.allTmp (.imp (.lt (.tmp 2) (.tmp 1)) (.eq (.tmp 5) (.add (.tmp 3) (.lit 2)))) (.allTmp (.imp (.lt (.tmp 2) (.tmp 1)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 5)) (.iff (.not (.eq (.tmp 6) (.lit 0))) (.le (.tmp 5) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 5))) (.iff (.not (.eq (.tmp 6) (.lit 0))) .ff)))) (.and (.imp (.lt (.tmp 2) (.tmp 1)) (.not (.eq (.tmp 6) (.lit 0)))) (.allTmp (.imp (.lt (.tmp 2) (.tmp 1)) (.eq (.tmp 7) (.tmp 5))) (.allTmp (.imp (.lt (.tmp 2) (.tmp 1)) (.eq (.tmp 8) (.add (.tmp 4) (.lit 100)))) (.allTmp (.imp (.lt (.tmp 2) (.tmp 1)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 8)) (.iff (.not (.eq (.tmp 9) (.lit 0))) (.le (.tmp 8) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 8))) (.iff (.not (.eq (.tmp 9) (.lit 0))) .ff)))) (.and (.imp (.lt (.tmp 2) (.tmp 1)) (.not (.eq (.tmp 9) (.lit 0)))) (.allTmp (.imp (.lt (.tmp 2) (.tmp 1)) (.eq (.tmp 10) (.tmp 8))) (.and (.imp (.lt (.tmp 2) (.tmp 1)) (.app 3 [(.int (.var ⟨0, "n"⟩)), (.int (.add (.tmp 2) (.lit 1))), (.int (.tmp 7))])) (.allTmp (.imp (.lt (.tmp 2) (.tmp 1)) (.app 4 [(.int (.var ⟨0, "n"⟩)), (.int (.add (.tmp 2) (.lit 1))), (.int (.tmp 7)), (.int (.tmp 11))])) (.allTmp (.imp (.not (.lt (.tmp 2) (.tmp 1))) (.eq (.tmp 12) (.tmp 3))) (.allTmp (.and (.imp (.lt (.tmp 2) (.tmp 1)) (.eq (.tmp 13) (.tmp 11))) (.imp (.not (.lt (.tmp 2) (.tmp 1))) (.eq (.tmp 13) (.tmp 12)))) (.app 4 [(.int (.var ⟨0, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 3)), (.int (.tmp 13))]))))))))))))))))) (.and (.app 3 [(.int (.var ⟨0, "n"⟩)), (.int (.lit 0)), (.int (.tmp 0))]) (.allTmp (.app 4 [(.int (.var ⟨0, "n"⟩)), (.int (.lit 0)), (.int (.tmp 0)), (.int (.tmp 2))]) (.app 0 [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) (by exact ⟨⟨_, rfl, loop5_link⟩, trivial⟩)
    (fun r _ h => .intro n₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = n₀) → ((∀ t2 : Int, True → (∀ t3 : Int, True → (((isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 t2) ∧ (isSInt32 t3) ∧ (((0 ≤ t2) ∧ (t2 ≤ n₀)) ∧ (t3 = (2 * t2)))) → (∀ t4 : Int, ((t2 < t1) → (t4 = t2)) → (∀ t5 : Int, ((t2 < t1) → (t5 = (t3 + (2 : Int)))) → (∀ t6 : Int, ((t2 < t1) → ((((-2147483648 : Int) ≤ t5) → ((¬ (t6 = (0 : Int))) ↔ (t5 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t5)) → ((¬ (t6 = (0 : Int))) ↔ False)))) → (((t2 < t1) → (¬ (t6 = (0 : Int)))) ∧ (∀ t7 : Int, ((t2 < t1) → (t7 = t5)) → (∀ t8 : Int, ((t2 < t1) → (t8 = (t4 + (100 : Int)))) → (∀ t9 : Int, ((t2 < t1) → ((((-2147483648 : Int) ≤ t8) → ((¬ (t9 = (0 : Int))) ↔ (t8 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t8)) → ((¬ (t9 = (0 : Int))) ↔ False)))) → (((t2 < t1) → (¬ (t9 = (0 : Int)))) ∧ (∀ t10 : Int, ((t2 < t1) → (t10 = t8)) → (((t2 < t1) → ((isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 (t2 + (1 : Int))) ∧ (isSInt32 t7) ∧ (((0 ≤ (t2 + (1 : Int))) ∧ ((t2 + (1 : Int)) ≤ n₀)) ∧ (t7 = (2 * (t2 + (1 : Int))))))) ∧ (∀ t11 : Int, ((t2 < t1) → ((isSInt32 t11) ∧ (t11 = (2 * n₀)))) → (∀ t12 : Int, ((¬ (t2 < t1)) → (t12 = t3)) → (∀ t13 : Int, (((t2 < t1) → (t13 = t11)) ∧ ((¬ (t2 < t1)) → (t13 = t12))) → ((isSInt32 t13) ∧ (t13 = (2 * n₀))))))))))))))))))) ∧ (((isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ (isSInt32 (0 : Int)) ∧ (isSInt32 t0) ∧ (((0 ≤ (0 : Int)) ∧ ((0 : Int) ≤ n₀)) ∧ (t0 = (2 * (0 : Int))))) ∧ (∀ t2 : Int, ((isSInt32 t2) ∧ (t2 = (2 * n₀))) → ((isSInt32 t2) ∧ (t2 = (2 * n₀)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₃_correct : twice₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₃_fn]) (.cons .nil twice₁₃_body) (by simp)

/-- The contract of `twice` on integers and lists, for the calls in the proofs by `vc`. -/
def twice₁₃_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₀] => (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₀, .int «%result₁₄»] => (isSInt32 «%result₁₄») ∧ («%result₁₄» = (2 * n₀))
    | _ => False

/-- `twice₁₃_ispec` says what the contract of `twice` says. -/
theorem twice₁₃_link : twice₁₃_ispec.Link twice₁₃_fn.spec := by
  constructor
  · intro vs _ h
    simp only [twice₁₃_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [twice₁₃_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(twice 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₃_fn] (.app (.var ⟨13, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨13, "twice"⟩, twice₁₃_fn.clos)] μ := by
  apply Vc.vc_top [(⟨13, "twice"⟩, some 1)] [some twice₁₃_ispec]
    (.app 1 [(.int (.lit 5))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨twice₁₃_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((isSInt32 (5 : Int)) ∧ ((0 ≤ (5 : Int)) ∧ ((5 : Int) ≤ 1000)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(twice 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨13, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨13, "twice"⟩, twice₁₃_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₃_fn]) (.cons .nil twice₁₃_body) (top1_wp μ)
