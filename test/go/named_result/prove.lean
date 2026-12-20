import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 13 => some <| fun ρ => {
      pre := fun
        | [arg0, arg1], _ => ∃ (r₁₄ : Int) (i₁₅ : Int) (n₇ : Int), arg0 = .int r₁₄ ∧ arg1 = .int i₁₅ ∧ ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 100)) ∧ (isSInt32 r₁₄) ∧ (isSInt32 i₁₅) ∧ (((0 ≤ i₁₅) ∧ (i₁₅ ≤ n₇)) ∧ (r₁₄ = (3 * i₁₅)))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₇ : Int) («%result₂₁» : Int), ρ.lookup ⟨7, "n"⟩ = some (.int n₇) ∧ res = .int «%result₂₁» ∧ (isSInt32 «%result₂₁») ∧ («%result₂₁» = (3 * n₇)) }
  | _ => none

/-- `let double n = ...`, with its contract. -/
def double₅_fn : RecFun where
  name := ⟨5, "double"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "r"⟩ (.int 0) (.letin ⟨2, "r"⟩ (.var ⟨0, "n"⟩) (.letin ⟨4, "r"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨2, "r"⟩) (.var ⟨0, "n"⟩)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨4, "r"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) («%result₆» : Int), arg0 = .int n₀ ∧ res = .int «%result₆» ∧ (isSInt32 «%result₆») ∧ («%result₆» = (2 * n₀))
      | _, _, _, _ => False }

/-- The proof obligation of `double`. If the proof fails, write one by hand. -/
theorem double₅_body : double₅_fn.BodyOk loopContracts [double₅_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "n"⟩] [] []
    (fun «%result₆» : Int => (isSInt32 «%result₆») ∧ («%result₆» = (2 * n₀)))
    [(⟨5, "double"⟩, none)] [none] [] []
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.var ⟨0, "n"⟩)) (.forallInt (.eq (.tmp 2) (.add (.tmp 1) (.var ⟨0, "n"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.forallInt (.eq (.tmp 3) (.tmp 2)) (.app 0 [(.int (.tmp 3))]))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro n₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = n₀) → (∀ t2 : Int, (t2 = (t1 + n₀)) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ (∀ t3 : Int, (t3 = t2) → ((isSInt32 t3) ∧ (t3 = (2 * n₀)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `double` meets its contract: every call of `double` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem double₅_correct : double₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [double₅_fn]) (.cons .nil double₅_body) (by simp)

/-- `let triple n = ...`, with its contract. -/
def triple₂₀_fn : RecFun where
  name := ⟨20, "triple"⟩
  recursive := false
  x := ⟨7, "n"⟩
  body := (.letin ⟨8, "r"⟩ (.int 0) (.letin ⟨9, "i"⟩ (.int 0) (.letrec ⟨13, "%loop"⟩ ⟨14, "r"⟩ (.lam ⟨15, "i"⟩ (.ite (.binop .lt (.var ⟨15, "i"⟩) (.var ⟨7, "n"⟩)) (.letin ⟨17, "r"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨14, "r"⟩) (.int 3)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨19, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨15, "i"⟩) (.int 1)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨13, "%loop"⟩) (.var ⟨17, "r"⟩)) (.var ⟨19, "i"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨10, "r"⟩ (.var ⟨14, "r"⟩) (.letin ⟨11, "i"⟩ (.var ⟨15, "i"⟩) (.var ⟨10, "r"⟩)))))) (.app (.app (.var ⟨13, "%loop"⟩) (.var ⟨8, "r"⟩)) (.var ⟨9, "i"⟩)))))
  ρ := [(⟨5, "double"⟩, double₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₇ : Int), arg0 = .int n₇ ∧ (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₇ : Int) («%result₂₁» : Int), arg0 = .int n₇ ∧ res = .int «%result₂₁» ∧ (isSInt32 «%result₂₁») ∧ («%result₂₁» = (3 * n₇))
      | _, _, _, _ => False }

/-- The contract on integers and records of a loop of `triple`, for the proof by `vc`:
    the values of the names that it reads, then its parameters. -/
def loop13_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₇, .int r₁₄, .int i₁₅] => (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 100)) ∧ (isSInt32 r₁₄) ∧ (isSInt32 i₁₅) ∧ (((0 ≤ i₁₅) ∧ (i₁₅ ≤ n₇)) ∧ (r₁₄ = (3 * i₁₅)))
    | _ => False
  post := fun
    | [.int n₇, .int r₁₄, .int i₁₅, .int «%result₂₁»] => (isSInt32 «%result₂₁») ∧ («%result₂₁» = (3 * n₇))
    | _ => False

/-- `loop13_ispec` says what the contract of the loop says. -/
theorem loop13_link :
    (Vc.LocalSpec.int loop13_ispec).LocalLink loopContracts ⟨13, "%loop"⟩ [⟨7, "n"⟩]
      [.int, .int] := by
  refine ⟨_, rfl, fun E os hl => ?_⟩
  match os, hl with
  | [n₇], ⟨hn₇, _⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ns _ h
      simp only [loop13_ispec] at h
      generalize hvs : List.map Value.int [n₇] ++ ns = vs at h
      split at h
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, _, _, rfl, rfl, hn₇, h⟩
      · exact h.elim
    · intro ns _ v _ hp h
      simp only [loop13_ispec] at hp
      generalize hvs : List.map Value.int [n₇] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        obtain ⟨n₇', r, hn₇', hv, h⟩ := h
        rw [hn₇] at hn₇'
        cases hn₇'
        exact ⟨r, hv, h⟩
      · exact hp.elim
    · intro vs _ h
      match vs with
      | [arg0, arg1] =>
        obtain ⟨r₁₄, i₁₅, n₇', harg0, harg1, hn₇', h⟩ := h
        rw [hn₇] at hn₇'
        cases hn₇'
        subst harg0 harg1
        exact ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩, h⟩
      | [] => exact h.elim
      | [_] => exact h.elim
      | _ :: _ :: _ :: _ => exact h.elim
    · intro ns _ r _ hp h
      simp only [loop13_ispec] at hp
      generalize hvs : List.map Value.int [n₇] ++ ns = vs at hp
      split at hp
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq, Value.int.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        exact ⟨_, r, hn₇, rfl, h⟩
      · exact hp.elim
  | [], h => exact absurd (Vc.Lookups.length h) (by simp)
  | _ :: _ :: _, h => exact absurd (Vc.Lookups.length h) (by simp)

/-- The proof obligation of `triple`. If the proof fails, write one by hand. -/
theorem triple₂₀_body : triple₂₀_fn.BodyOk loopContracts [triple₂₀_fn, double₅_fn] := by
  intro va μ ⟨n₇, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨7, "n"⟩] [] []
    (fun «%result₂₁» : Int => (isSInt32 «%result₂₁») ∧ («%result₂₁» = (3 * n₇)))
    [(⟨20, "triple"⟩, none), (⟨5, "double"⟩, none)] [none, none] [.int loop13_ispec] [(⟨13, "%loop"⟩, ⟨2, [⟨7, "n"⟩], [.int, .int], false⟩)]
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 0)) (.and (.forallInt .tt (.forallInt .tt (.imp (.app 5 [(.int (.var ⟨7, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 3))]) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.eq (.tmp 4) (.add (.tmp 2) (.lit 3)))) (.and (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.eq (.tmp 5) (.tmp 4))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.eq (.tmp 6) (.add (.tmp 3) (.lit 1)))) (.and (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.and (.le (.lit (-2147483648)) (.tmp 6)) (.le (.tmp 6) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.eq (.tmp 7) (.tmp 6))) (.and (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.app 5 [(.int (.var ⟨7, "n"⟩)), (.int (.tmp 5)), (.int (.tmp 7))])) (.forallInt (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.app 6 [(.int (.var ⟨7, "n"⟩)), (.int (.tmp 5)), (.int (.tmp 7)), (.int (.tmp 8))])) (.forallInt (.imp (.not (.lt (.tmp 3) (.var ⟨7, "n"⟩))) (.eq (.tmp 9) (.tmp 2))) (.forallInt (.imp (.not (.lt (.tmp 3) (.var ⟨7, "n"⟩))) (.eq (.tmp 10) (.tmp 3))) (.forallInt (.and (.imp (.lt (.tmp 3) (.var ⟨7, "n"⟩)) (.eq (.tmp 11) (.tmp 8))) (.imp (.not (.lt (.tmp 3) (.var ⟨7, "n"⟩))) (.eq (.tmp 11) (.tmp 9)))) (.app 6 [(.int (.var ⟨7, "n"⟩)), (.int (.tmp 2)), (.int (.tmp 3)), (.int (.tmp 11))]))))))))))))))) (.and (.app 5 [(.int (.var ⟨7, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1))]) (.forallInt (.app 6 [(.int (.var ⟨7, "n"⟩)), (.int (.tmp 0)), (.int (.tmp 1)), (.int (.tmp 2))]) (.app 0 [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial⟩) (by exact ⟨⟨by decide, _, rfl, rfl, loop13_link⟩, trivial⟩)
    (fun r _ h => .intro n₇ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (0 : Int)) → ((∀ t2 : Int, True → (∀ t3 : Int, True → (((isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 100)) ∧ (isSInt32 t2) ∧ (isSInt32 t3) ∧ (((0 ≤ t3) ∧ (t3 ≤ n₇)) ∧ (t2 = (3 * t3)))) → (∀ t4 : Int, ((t3 < n₇) → (t4 = (t2 + (3 : Int)))) → (((t3 < n₇) → (((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int)))) ∧ (∀ t5 : Int, ((t3 < n₇) → (t5 = t4)) → (∀ t6 : Int, ((t3 < n₇) → (t6 = (t3 + (1 : Int)))) → (((t3 < n₇) → (((-2147483648 : Int) ≤ t6) ∧ (t6 ≤ (2147483647 : Int)))) ∧ (∀ t7 : Int, ((t3 < n₇) → (t7 = t6)) → (((t3 < n₇) → ((isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 100)) ∧ (isSInt32 t5) ∧ (isSInt32 t7) ∧ (((0 ≤ t7) ∧ (t7 ≤ n₇)) ∧ (t5 = (3 * t7))))) ∧ (∀ t8 : Int, ((t3 < n₇) → ((isSInt32 t8) ∧ (t8 = (3 * n₇)))) → (∀ t9 : Int, ((¬ (t3 < n₇)) → (t9 = t2)) → (∀ t10 : Int, ((¬ (t3 < n₇)) → (t10 = t3)) → (∀ t11 : Int, (((t3 < n₇) → (t11 = t8)) ∧ ((¬ (t3 < n₇)) → (t11 = t9))) → ((isSInt32 t11) ∧ (t11 = (3 * n₇))))))))))))))))) ∧ (((isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 100)) ∧ (isSInt32 t0) ∧ (isSInt32 t1) ∧ (((0 ≤ t1) ∧ (t1 ≤ n₇)) ∧ (t0 = (3 * t1)))) ∧ (∀ t2 : Int, ((isSInt32 t2) ∧ (t2 = (3 * n₇))) → ((isSInt32 t2) ∧ (t2 = (3 * n₇)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `triple` meets its contract: every call of `triple` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem triple₂₀_correct : triple₂₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [triple₂₀_fn, double₅_fn]) (.cons (.cons .nil double₅_body) triple₂₀_body) (by simp)

/-- `let pick b = ...`, with its contract. -/
def pick₂₅_fn : RecFun where
  name := ⟨25, "pick"⟩
  recursive := false
  x := ⟨22, "b"⟩
  body := (.letin ⟨23, "r"⟩ (.int 0) (.letin ⟨24, "r"⟩ (.int 1) (.ite (.var ⟨22, "b"⟩) (.int 2) (.var ⟨24, "r"⟩))))
  ρ := [(⟨20, "triple"⟩, triple₂₀_fn.clos), (⟨5, "double"⟩, double₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (b₂₂ : Bool), arg0 = .bool b₂₂ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (b₂₂ : Bool) («%result₂₆» : Int), arg0 = .bool b₂₂ ∧ res = .int «%result₂₆» ∧ (isSInt32 «%result₂₆») ∧ ((«%result₂₆» = 1) ∨ («%result₂₆» = 2))
      | _, _, _, _ => False }

/-- The proof obligation of `pick`. If the proof fails, write one by hand. -/
theorem pick₂₅_body : pick₂₅_fn.BodyOk loopContracts [pick₂₅_fn, triple₂₀_fn, double₅_fn] := by
  intro va μ ⟨b₂₂_b, hva, hpre⟩
  subst hva
  apply Vc.vc_body [] [] [⟨22, "b"⟩]
    (fun «%result₂₆» : Int => (isSInt32 «%result₂₆») ∧ ((«%result₂₆» = 1) ∨ («%result₂₆» = 2)))
    [(⟨25, "pick"⟩, none), (⟨20, "triple"⟩, none), (⟨5, "double"⟩, none)] [none, none, none] [] []
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.forallInt (.eq (.tmp 1) (.lit 1)) (.forallInt (.and (.imp (.not (.eq (.var ⟨22, "b"⟩) (.lit 0))) (.eq (.tmp 2) (.lit 2))) (.imp (.not (.not (.eq (.var ⟨22, "b"⟩) (.lit 0)))) (.eq (.tmp 2) (.tmp 1)))) (.app 0 [(.int (.tmp 2))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro b₂₂_b (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (let b₂₂ : Int := (if b₂₂_b then 1 else 0); (∀ t0 : Int, (t0 = (0 : Int)) → (∀ t1 : Int, (t1 = (1 : Int)) → (∀ t2 : Int, (((¬ (b₂₂ = (0 : Int))) → (t2 = (2 : Int))) ∧ ((¬ (¬ (b₂₂ = (0 : Int)))) → (t2 = t1))) → ((isSInt32 t2) ∧ ((t2 = 1) ∨ (t2 = 2)))))))
  all_goals cases b₂₂_b
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hpre ⊢
  all_goals split_omega

/-- `pick` meets its contract: every call of `pick` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem pick₂₅_correct : pick₂₅_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [pick₂₅_fn, triple₂₀_fn, double₅_fn]) (.cons (.cons (.cons .nil double₅_body) triple₂₀_body) pick₂₅_body) (by simp)

/-- `let never _ = ...`, with its contract. -/
def never₂₉_fn : RecFun where
  name := ⟨29, "never"⟩
  recursive := false
  x := ⟨27, "_"⟩
  body := (.letin ⟨28, "ok"⟩ (.bool false) (.var ⟨28, "ok"⟩))
  ρ := [(⟨25, "pick"⟩, pick₂₅_fn.clos), (⟨20, "triple"⟩, triple₂₀_fn.clos), (⟨5, "double"⟩, double₅_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => arg0 = .unit ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ («%result₃₀» : Bool), arg0 = .unit ∧ res = .bool «%result₃₀» ∧ (¬ («%result₃₀» = true))
      | _, _, _, _ => False }

/-- The proof obligation of `never`. If the proof fails, write one by hand. -/
theorem never₂₉_body : never₂₉_fn.BodyOk loopContracts [never₂₉_fn, pick₂₅_fn, triple₂₀_fn, double₅_fn] := by
  intro va μ ⟨hva, hpre⟩
  subst hva
  apply Vc.vc_body_bool [] [] []
    (fun «%result₃₀» : Bool => (¬ («%result₃₀» = true)))
    [(⟨29, "never"⟩, none), (⟨25, "pick"⟩, none), (⟨20, "triple"⟩, none), (⟨5, "double"⟩, none)] [none, none, none, none] [] []
    (.forallInt (.iff (.not (.eq (.tmp 0) (.lit 0))) .ff) (.and (.imp (.not (.eq (.tmp 0) (.lit 0))) (.app 0 [(.int (.lit 1))])) (.imp (.not (.not (.eq (.tmp 0) (.lit 0)))) (.app 0 [(.int (.lit 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro r (⟨rfl, rfl, h⟩))
  kernel_show ((∀ t0 : Int, ((¬ (t0 = (0 : Int))) ↔ False) → (((¬ (t0 = (0 : Int))) → ((¬ ((decide ((1 : Int) ≠ 0)) = true)))) ∧ ((¬ (¬ (t0 = (0 : Int)))) → ((¬ ((decide ((0 : Int) ≠ 0)) = true)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hpre ⊢
  all_goals split_omega

/-- `never` meets its contract: every call of `never` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem never₂₉_correct : never₂₉_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [never₂₉_fn, pick₂₅_fn, triple₂₀_fn, double₅_fn]) (.cons (.cons (.cons (.cons .nil double₅_body) triple₂₀_body) pick₂₅_body) never₂₉_body) (by simp)

/-- The contract of `never` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def never₂₉_ispec : Vc.IntSpec where
  pre := fun
    | [.unit] => True
    | _ => False
  post := fun
    | [.unit, .bool «%result₃₀»] => (¬ («%result₃₀» = true))
    | _ => False
  res := .bool

/-- `never₂₉_ispec` says what the contract of `never` says. -/
theorem never₂₉_link : never₂₉_ispec.Link never₂₉_fn.spec := by
  constructor
  · intro vs _ h
    simp only [never₂₉_ispec] at h
    split at h
    · exact ⟨rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [never₂₉_ispec] at hp
    split at hp
    · obtain ⟨r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `pick` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def pick₂₅_ispec : Vc.IntSpec where
  pre := fun
    | [.bool b₂₂] => True
    | _ => False
  post := fun
    | [.bool b₂₂, .int «%result₂₆»] => (isSInt32 «%result₂₆») ∧ ((«%result₂₆» = 1) ∨ («%result₂₆» = 2))
    | _ => False

/-- `pick₂₅_ispec` says what the contract of `pick` says. -/
theorem pick₂₅_link : pick₂₅_ispec.Link pick₂₅_fn.spec := by
  constructor
  · intro vs _ h
    simp only [pick₂₅_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [pick₂₅_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `triple` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def triple₂₀_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₇] => (isSInt32 n₇) ∧ ((0 ≤ n₇) ∧ (n₇ ≤ 100))
    | _ => False
  post := fun
    | [.int n₇, .int «%result₂₁»] => (isSInt32 «%result₂₁») ∧ («%result₂₁» = (3 * n₇))
    | _ => False

/-- `triple₂₀_ispec` says what the contract of `triple` says. -/
theorem triple₂₀_link : triple₂₀_ispec.Link triple₂₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [triple₂₀_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [triple₂₀_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `double` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def double₅_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₀] => (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₀, .int «%result₆»] => (isSInt32 «%result₆») ∧ («%result₆» = (2 * n₀))
    | _ => False

/-- `double₅_ispec` says what the contract of `double` says. -/
theorem double₅_link : double₅_ispec.Link double₅_fn.spec := by
  constructor
  · intro vs _ h
    simp only [double₅_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [double₅_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let s = (let %r = ((let %r = ((let %r = ((double 3) + (triple 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick true)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick false)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (if (never ()) then (let s = 0 in (let %call = () in (let s = s in s))) else (let %call = () in (let s = s in s))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [never₂₉_fn, pick₂₅_fn, triple₂₀_fn, double₅_fn] (.letin ⟨34, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨5, "double"⟩) (.int 3)) (.app (.var ⟨20, "triple"⟩) (.int 4))) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨25, "pick"⟩) (.bool true))) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨25, "pick"⟩) (.bool false))) (.letin ⟨33, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.ite (.app (.var ⟨29, "never"⟩) .unit) (.letin ⟨37, "s"⟩ (.int 0) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨35, "s"⟩ (.var ⟨37, "s"⟩) (.var ⟨35, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨35, "s"⟩ (.var ⟨34, "s"⟩) (.var ⟨35, "s"⟩))))) (fun _ _ => True) [(⟨29, "never"⟩, never₂₉_fn.clos), (⟨25, "pick"⟩, pick₂₅_fn.clos), (⟨20, "triple"⟩, triple₂₀_fn.clos), (⟨5, "double"⟩, double₅_fn.clos)] μ := by
  apply Vc.vc_top [(⟨29, "never"⟩, some 1), (⟨25, "pick"⟩, some 1), (⟨20, "triple"⟩, some 1), (⟨5, "double"⟩, some 1)] [some never₂₉_ispec, some pick₂₅_ispec, some triple₂₀_ispec, some double₅_ispec]
    (.and (.app 7 [(.int (.lit 3))]) (.forallInt (.app 8 [(.int (.lit 3)), (.int (.tmp 0))]) (.and (.app 5 [(.int (.lit 4))]) (.forallInt (.app 6 [(.int (.lit 4)), (.int (.tmp 1))]) (.forallInt (.eq (.tmp 2) (.add (.tmp 0) (.tmp 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.and (.app 3 [(.bool (.lit 1))]) (.forallInt (.app 4 [(.bool (.lit 1)), (.int (.tmp 3))]) (.forallInt (.eq (.tmp 4) (.add (.tmp 2) (.tmp 3))) (.and (.and (.le (.lit (-2147483648)) (.tmp 4)) (.le (.tmp 4) (.lit 2147483647))) (.and (.app 3 [(.bool (.lit 0))]) (.forallInt (.app 4 [(.bool (.lit 0)), (.int (.tmp 5))]) (.forallInt (.eq (.tmp 6) (.add (.tmp 4) (.tmp 5))) (.and (.and (.le (.lit (-2147483648)) (.tmp 6)) (.le (.tmp 6) (.lit 2147483647))) (.forallInt (.eq (.tmp 7) (.tmp 6)) (.app 1 [.unit]))))))))))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨never₂₉_link, pick₂₅_link, triple₂₀_link, double₅_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isSInt32 (3 : Int)) ∧ ((0 ≤ (3 : Int)) ∧ ((3 : Int) ≤ 1000))) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ (t0 = (2 * (3 : Int)))) → (((isSInt32 (4 : Int)) ∧ ((0 ≤ (4 : Int)) ∧ ((4 : Int) ≤ 100))) ∧ (∀ t1 : Int, ((isSInt32 t1) ∧ (t1 = (3 * (4 : Int)))) → (∀ t2 : Int, (t2 = (t0 + t1)) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ ((True) ∧ (∀ t3 : Int, ((isSInt32 t3) ∧ ((t3 = 1) ∨ (t3 = 2))) → (∀ t4 : Int, (t4 = (t2 + t3)) → ((((-2147483648 : Int) ≤ t4) ∧ (t4 ≤ (2147483647 : Int))) ∧ ((True) ∧ (∀ t5 : Int, ((isSInt32 t5) ∧ ((t5 = 1) ∨ (t5 = 2))) → (∀ t6 : Int, (t6 = (t4 + t5)) → ((((-2147483648 : Int) ≤ t6) ∧ (t6 ≤ (2147483647 : Int))) ∧ (∀ t7 : Int, (t7 = t6) → (True))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, decide_eq_true_eq]
  all_goals split_omega

/-- The top-level expression `(let s = (let %r = ((let %r = ((let %r = ((double 3) + (triple 4)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick true)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (pick false)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (if (never ()) then (let s = 0 in (let %call = () in (let s = s in s))) else (let %call = () in (let s = s in s))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨34, "s"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨5, "double"⟩) (.int 3)) (.app (.var ⟨20, "triple"⟩) (.int 4))) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨25, "pick"⟩) (.bool true))) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨25, "pick"⟩) (.bool false))) (.letin ⟨33, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.ite (.app (.var ⟨29, "never"⟩) .unit) (.letin ⟨37, "s"⟩ (.int 0) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨35, "s"⟩ (.var ⟨37, "s"⟩) (.var ⟨35, "s"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨35, "s"⟩ (.var ⟨34, "s"⟩) (.var ⟨35, "s"⟩))))) (fun _ _ => True) [(⟨29, "never"⟩, never₂₉_fn.clos), (⟨25, "pick"⟩, pick₂₅_fn.clos), (⟨20, "triple"⟩, triple₂₀_fn.clos), (⟨5, "double"⟩, double₅_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [never₂₉_fn, pick₂₅_fn, triple₂₀_fn, double₅_fn]) (.cons (.cons (.cons (.cons .nil double₅_body) triple₂₀_body) pick₂₅_body) never₂₉_body) (top1_wp μ)
