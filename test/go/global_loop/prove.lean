import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 4 => some <| fun _ => {
      pre := fun
        | [arg0], μ => ∃ (i₅ : Int) (last₀ : Int), μ[0]? = some [.int last₀] ∧ arg0 = .int i₅ ∧ (isSInt32 i₅) ∧ ((0 ≤ i₅) ∧ (i₅ ≤ 3)) ∧ (isSInt32 last₀)
        | _, _ => False
      post := fun _ _ res μ' => ∃ (result : Int) (last₀ : Int), μ'[0]? = some [.int last₀] ∧ res = .int result ∧ (isSInt32 last₀) }
  | _ => none

/-- The contract on the store of a loop of a top-level expression, for the proof by `vc`: the contract
    in `loopContracts`. -/
def loop4_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract loopContracts ⟨4, "%loop"⟩ []

/-- `loop4_sspec` says what the contract of the loop says. -/
theorem loop4_link :
    (Vc.LocalSpec.store loop4_sspec).LocalLink loopContracts ⟨4, "%loop"⟩ [] [.int] .int := by
  refine Vc.StoreSpec.ofContract_link rfl (fun _ _ _ => rfl) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [arg0] =>
      obtain ⟨_, _, _, harg0, _⟩ := h
      exact ⟨⟨_, harg0⟩, trivial⟩
    | [] | _ :: _ :: _ => exact h.elim
  · intro _ vs μ v μ' h
    simp only [Vc.ResKind.Fits] at h ⊢
    grind


/-- The proof obligation of the top-level expression `(let i = 0 in (let rec %loop i = (if (i < 3) then (let _ = (last := 7) in (let i = (let %r = (i + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (%loop i))) else (let %call = () in (let i = i in !last))) in (%loop i)))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp loopContracts [] (.letin ⟨1, "i"⟩ (.int 0) (.letrec ⟨4, "%loop"⟩ ⟨5, "i"⟩ (.ite (.binop .lt (.var ⟨5, "i"⟩) (.int 3)) (.letin ⟨6, "_"⟩ (.assign (.var ⟨0, "last"⟩) (.int 7)) (.letin ⟨8, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨5, "i"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨8, "i"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨2, "i"⟩ (.var ⟨5, "i"⟩) (.deref (.var ⟨0, "last"⟩))))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨1, "i"⟩)))) (fun _ _ => True) [(⟨0, "last"⟩, (.ref 0))] [[(.int 0)]] := by
  generalize hμ : ([[(.int 0)]] : Store) = μ
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "last"⟩, 0)] (fun _ => True) [] [] [.store loop4_sspec] [(⟨4, "%loop"⟩, ⟨0, [], [.int], true, .int⟩)]
    (.forallInt (.eq (.tmp 0) (.lit 0)) (.and (.forallStore .tt (.forallInt .tt (.imp (.appS 1 [(.tmp 1)] [(.int (.tmp 2))]) (.and (.imp (.lt (.tmp 2) (.lit 3)) (.ok (.tmp 1) (.assign (.ref 0) (.int (.lit 7))))) (.forallInt (.imp (.lt (.tmp 2) (.lit 3)) (.eq (.tmp 3) (.add (.tmp 2) (.lit 1)))) (.and (.imp (.lt (.tmp 2) (.lit 3)) (.and (.le (.lit (-2147483648)) (.tmp 3)) (.le (.tmp 3) (.lit 2147483647)))) (.forallInt (.imp (.lt (.tmp 2) (.lit 3)) (.eq (.tmp 4) (.tmp 3))) (.and (.imp (.lt (.tmp 2) (.lit 3)) (.appS 1 [(.after (.tmp 1) (.assign (.ref 0) (.int (.lit 7))))] [(.int (.tmp 4))])) (.forallInt .tt (.forallStore (.imp (.lt (.tmp 2) (.lit 3)) (.appS 2 [(.after (.tmp 1) (.assign (.ref 0) (.int (.lit 7)))), (.tmp 6)] [(.int (.tmp 4)), (.int (.tmp 5))])) (.forallInt (.imp (.not (.lt (.tmp 2) (.lit 3))) (.eq (.tmp 7) (.tmp 2))) (.and (.imp (.not (.lt (.tmp 2) (.lit 3))) (.ok (.tmp 1) (.deref (.ref 0)))) (.forallVal (.imp (.not (.lt (.tmp 2) (.lit 3))) (.gives (.tmp 1) (.deref (.ref 0)) (.tmp 8))) (.and (.imp (.not (.lt (.tmp 2) (.lit 3))) (.isInt (.tmp 8))) (.forallInt (.imp (.not (.lt (.tmp 2) (.lit 3))) (.veq (.tmp 8) (.int (.tmp 9)))) (.forallInt (.and (.imp (.lt (.tmp 2) (.lit 3)) (.eq (.tmp 10) (.tmp 5))) (.imp (.not (.lt (.tmp 2) (.lit 3))) (.eq (.tmp 10) (.tmp 9)))) (.forallStore (.and (.imp (.lt (.tmp 2) (.lit 3)) (.seq (.tmp 11) (.tmp 6))) (.imp (.not (.lt (.tmp 2) (.lit 3))) (.seq (.tmp 11) (.tmp 1)))) (.appS 2 [(.tmp 1), (.tmp 11)] [(.int (.tmp 2)), (.int (.tmp 10))])))))))))))))))))) (.and (.appS 1 [.init] [(.int (.tmp 0))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 2)] [(.int (.tmp 0)), (.int (.tmp 1))]) (.appS 0 [(.tmp 2)] []))))))
    (by decide +kernel) rfl rfl rfl rfl (by trivial) (by trivial) (by exact ⟨⟨by decide, _, rfl, rfl, loop4_link⟩, trivial⟩) (fun _ _ _ => trivial)
  kernel_show (∀ t0 : Int, (t0 = (0 : Int)) → ((∀ t1 : Store, True → (∀ t2 : Int, True → ((loop4_sspec.pre (t1) [(Value.int t2)]) → (((t2 < (3 : Int)) → (Outcome.isOk (assignV t1 (Value.ref 0) (Value.int (7 : Int))).1 = true)) ∧ (∀ t3 : Int, ((t2 < (3 : Int)) → (t3 = (t2 + (1 : Int)))) → (((t2 < (3 : Int)) → (((-2147483648 : Int) ≤ t3) ∧ (t3 ≤ (2147483647 : Int)))) ∧ (∀ t4 : Int, ((t2 < (3 : Int)) → (t4 = t3)) → (((t2 < (3 : Int)) → (loop4_sspec.pre ((assignV t1 (Value.ref 0) (Value.int (7 : Int))).2) [(Value.int t4)])) ∧ (∀ t5 : Int, True → (∀ t6 : Store, ((t2 < (3 : Int)) → (loop4_sspec.post ((assignV t1 (Value.ref 0) (Value.int (7 : Int))).2) (t6) [(Value.int t4), (Value.int t5)])) → (∀ t7 : Int, ((¬ (t2 < (3 : Int))) → (t7 = t2)) → (((¬ (t2 < (3 : Int))) → (Outcome.isOk (derefV t1 (Value.ref 0)) = true)) ∧ (∀ t8 : Value, ((¬ (t2 < (3 : Int))) → ((derefV t1 (Value.ref 0)) = .ok t8)) → (((¬ (t2 < (3 : Int))) → (Value.isInt t8 = true)) ∧ (∀ t9 : Int, ((¬ (t2 < (3 : Int))) → (t8 = (Value.int t9))) → (∀ t10 : Int, (((t2 < (3 : Int)) → (t10 = t5)) ∧ ((¬ (t2 < (3 : Int))) → (t10 = t9))) → (∀ t11 : Store, (((t2 < (3 : Int)) → (t11 = t6)) ∧ ((¬ (t2 < (3 : Int))) → (t11 = t1))) → (loop4_sspec.post (t1) (t11) [(Value.int t2), (Value.int t10)])))))))))))))))))) ∧ ((loop4_sspec.pre (μ) [(Value.int t0)]) ∧ (∀ t1 : Int, True → (∀ t2 : Store, (loop4_sspec.post (μ) (t2) [(Value.int t0), (Value.int t1)]) → True)))))
  subst hμ
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, loop4_sspec, Vc.StoreSpec.ofContract, Vc.splitEnv, loopContracts, List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, beq_self_eq_true, Bool.and_self, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let i = 0 in (let rec %loop i = (if (i < 3) then (let _ = (last := 7) in (let i = (let %r = (i + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) in (%loop i))) else (let %call = () in (let i = i in !last))) in (%loop i)))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨1, "i"⟩ (.int 0) (.letrec ⟨4, "%loop"⟩ ⟨5, "i"⟩ (.ite (.binop .lt (.var ⟨5, "i"⟩) (.int 3)) (.letin ⟨6, "_"⟩ (.assign (.var ⟨0, "last"⟩) (.int 7)) (.letin ⟨8, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨5, "i"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨8, "i"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨2, "i"⟩ (.var ⟨5, "i"⟩) (.deref (.var ⟨0, "last"⟩))))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨1, "i"⟩)))) (fun _ _ => True) [(⟨0, "last"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := loopContracts) (Γ := []) .nil top1_wp
