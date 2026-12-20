import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def loopContracts : Contracts := fun f => match f.id with
  | 20 => some <| fun _ => {
      pre := fun
        | [arg0, arg1], μ => ∃ (total₂₁ : Int) (i₂₂ : Int) («mathx.Calls₀» : Int), μ[0]? = some [.int «mathx.Calls₀»] ∧ arg0 = .int total₂₁ ∧ arg1 = .int i₂₂ ∧ (isSInt64 total₂₁) ∧ (isSInt64 i₂₂) ∧ (isSInt64 «mathx.Calls₀»)
        | _, _ => False
      post := fun _ _ res μ' => ∃ (result : Int) («mathx.Calls₀» : Int), μ'[0]? = some [.int «mathx.Calls₀»] ∧ res = .int result ∧ (isSInt64 «mathx.Calls₀») }
  | _ => none

/-- `let mathx.Add a b = ...`, with its contract. -/
def mathx.Add₆_fn : RecFun where
  name := ⟨6, "mathx.Add"⟩
  recursive := false
  x := ⟨1, "a"⟩
  rest := [⟨2, "b"⟩]
  body := (.letin ⟨4, "_"⟩ (.assign (.var ⟨0, "mathx.Calls"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "mathx.Calls"⟩)) (.int 1)) (.letin ⟨3, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨1, "a"⟩) (.var ⟨2, "b"⟩)) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨0, "mathx.Calls"⟩, (.ref 0))]
  spec := {
    pre := fun
      | [arg0, arg1], μ => ∃ (a₁ : Int) (b₂ : Int) («mathx.Calls₀» : Int), μ[0]? = some [.int «mathx.Calls₀»] ∧ arg0 = .int a₁ ∧ arg1 = .int b₂ ∧ (isSInt64 «mathx.Calls₀») ∧ (isSInt64 a₁) ∧ (isSInt64 b₂) ∧ (a₁ ≥ 0) ∧ (b₂ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, μ' => ∃ (a₁ : Int) (b₂ : Int) («%result₇» : Int) («mathx.Calls₀» : Int), μ'[0]? = some [.int «mathx.Calls₀»] ∧ arg0 = .int a₁ ∧ arg1 = .int b₂ ∧ res = .int «%result₇» ∧ (isSInt64 «mathx.Calls₀») ∧ (isSInt64 «%result₇»)
      | _, _, _, _ => False }

/-- The proof obligation of `mathx.Add`. If the proof fails, write one by hand. -/
theorem mathx.Add₆_body : mathx.Add₆_fn.BodyOk loopContracts [mathx.Add₆_fn] := by
  intro va0 va1 μ ⟨a₁, b₂, «mathx.Calls₀», hg0, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body_st [⟨1, "a"⟩, ⟨2, "b"⟩] [] [] [(⟨0, "mathx.Calls"⟩, 0)]
    (fun («%result₇» : Int) (μ' : Store) => ∃ («mathx.Calls₀» : Int), μ'[0]? = some [.int «mathx.Calls₀»] ∧ (isSInt64 «mathx.Calls₀») ∧ (isSInt64 «%result₇»))
    [(⟨6, "mathx.Add"⟩, none)] [] []
    (.and (.ok .init (.deref (.ref 0))) (.forallVal (.gives .init (.deref (.ref 0)) (.tmp 0)) (.and (.isInt (.tmp 0)) (.forallInt (.veq (.tmp 0) (.int (.tmp 1))) (.forallInt (.eq (.tmp 2) (.add (.tmp 1) (.lit 1))) (.and (.and (.le (.lit (-9223372036854775808)) (.tmp 2)) (.le (.tmp 2) (.lit 9223372036854775807))) (.and (.ok .init (.assign (.ref 0) (.int (.tmp 2)))) (.forallInt (.eq (.tmp 3) (.add (.var ⟨1, "a"⟩) (.var ⟨2, "b"⟩))) (.and (.and (.le (.lit (-9223372036854775808)) (.tmp 3)) (.le (.tmp 3) (.lit 9223372036854775807))) (.appS 0 [(.after .init (.assign (.ref 0) (.int (.tmp 2))))] [(.int (.tmp 3))]))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun r _ ⟨w0, hc0, h⟩ => .intro a₁ (.intro b₂ (.intro r (.intro w0 (⟨hc0, rfl, rfl, rfl, h⟩)))))
  kernel_show (((Outcome.isOk (derefV μ (Value.ref 0)) = true) ∧ (∀ t0 : Value, ((derefV μ (Value.ref 0)) = .ok t0) → ((Value.isInt t0 = true) ∧ (∀ t1 : Int, (t0 = (Value.int t1)) → (∀ t2 : Int, (t2 = (t1 + (1 : Int))) → ((((-9223372036854775808 : Int) ≤ t2) ∧ (t2 ≤ (9223372036854775807 : Int))) ∧ ((Outcome.isOk (assignV μ (Value.ref 0) (Value.int t2)).1 = true) ∧ (∀ t3 : Int, (t3 = (a₁ + b₂)) → ((((-9223372036854775808 : Int) ≤ t3) ∧ (t3 ≤ (9223372036854775807 : Int))) ∧ (∃ («mathx.Calls₀» : Int), (assignV μ (Value.ref 0) (Value.int t2)).2[0]? = some [.int «mathx.Calls₀»] ∧ (isSInt64 «mathx.Calls₀») ∧ (isSInt64 t3))))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `mathx.Add` meets its contract: every call of `mathx.Add` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem mathx.Add₆_correct : mathx.Add₆_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [mathx.Add₆_fn]) (.cons .nil mathx.Add₆_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₁₀_val : Value := .clos [] ⟨8, "x"⟩ (.letin ⟨-5, "%r"⟩ (.binop .mul (.int 2) (.var ⟨8, "x"⟩)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) [(⟨6, "mathx.Add"⟩, mathx.Add₆_fn.clos), (⟨0, "mathx.Calls"⟩, (.ref 0))]

/-- The proof obligation of the top-level expression `(let total = 0 in (let i = 0 in (let rec %loop total = (fun i -> (if (i < 3) then (let total = ((mathx.Add total) (twice i)) in (let i = (let %r = (i + 1) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r)) in ((%loop total) i))) else (let %call = () in (let total = total in (let i = i in (let _ = (mathx.Calls := (let %r = (!mathx.Calls + 1) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))) in (if (total > 100) then (let _ = (assert false) in ()) else (let %r = (total + !mathx.Calls) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))))))))) in ((%loop total) i))))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp loopContracts [mathx.Add₆_fn] (.letin ⟨11, "total"⟩ (.int 0) (.letin ⟨12, "i"⟩ (.int 0) (.letrec ⟨20, "%loop"⟩ ⟨21, "total"⟩ (.lam ⟨22, "i"⟩ (.ite (.binop .lt (.var ⟨22, "i"⟩) (.int 3)) (.letin ⟨23, "total"⟩ (.app (.app (.var ⟨6, "mathx.Add"⟩) (.var ⟨21, "total"⟩)) (.app (.var ⟨10, "twice"⟩) (.var ⟨22, "i"⟩))) (.letin ⟨25, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨22, "i"⟩) (.int 1)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨20, "%loop"⟩) (.var ⟨23, "total"⟩)) (.var ⟨25, "i"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨13, "total"⟩ (.var ⟨21, "total"⟩) (.letin ⟨14, "i"⟩ (.var ⟨22, "i"⟩) (.letin ⟨16, "_"⟩ (.assign (.var ⟨0, "mathx.Calls"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "mathx.Calls"⟩)) (.int 1)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.ite (.binop .gt (.var ⟨13, "total"⟩) (.int 100)) (.letin ⟨17, "_"⟩ (.assert (.bool false)) .unit) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨13, "total"⟩) (.deref (.var ⟨0, "mathx.Calls"⟩))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))))) (.app (.app (.var ⟨20, "%loop"⟩) (.var ⟨11, "total"⟩)) (.var ⟨12, "i"⟩))))) (fun _ _ => True) [(⟨10, "twice"⟩, twice₁₀_val), (⟨6, "mathx.Add"⟩, mathx.Add₆_fn.clos), (⟨0, "mathx.Calls"⟩, (.ref 0))] [[(.int 0)]] := by
  simp [twice₁₀_val, mathx.Add₆_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams]
  all_goals split_subst_omega

/-- The top-level expression `(let total = 0 in (let i = 0 in (let rec %loop total = (fun i -> (if (i < 3) then (let total = ((mathx.Add total) (twice i)) in (let i = (let %r = (i + 1) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r)) in ((%loop total) i))) else (let %call = () in (let total = total in (let i = i in (let _ = (mathx.Calls := (let %r = (!mathx.Calls + 1) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))) in (if (total > 100) then (let _ = (assert false) in ()) else (let %r = (total + !mathx.Calls) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))))))))) in ((%loop total) i))))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨11, "total"⟩ (.int 0) (.letin ⟨12, "i"⟩ (.int 0) (.letrec ⟨20, "%loop"⟩ ⟨21, "total"⟩ (.lam ⟨22, "i"⟩ (.ite (.binop .lt (.var ⟨22, "i"⟩) (.int 3)) (.letin ⟨23, "total"⟩ (.app (.app (.var ⟨6, "mathx.Add"⟩) (.var ⟨21, "total"⟩)) (.app (.var ⟨10, "twice"⟩) (.var ⟨22, "i"⟩))) (.letin ⟨25, "i"⟩ (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨22, "i"⟩) (.int 1)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.app (.app (.var ⟨20, "%loop"⟩) (.var ⟨23, "total"⟩)) (.var ⟨25, "i"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨13, "total"⟩ (.var ⟨21, "total"⟩) (.letin ⟨14, "i"⟩ (.var ⟨22, "i"⟩) (.letin ⟨16, "_"⟩ (.assign (.var ⟨0, "mathx.Calls"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.deref (.var ⟨0, "mathx.Calls"⟩)) (.int 1)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.ite (.binop .gt (.var ⟨13, "total"⟩) (.int 100)) (.letin ⟨17, "_"⟩ (.assert (.bool false)) .unit) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨13, "total"⟩) (.deref (.var ⟨0, "mathx.Calls"⟩))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))))) (.app (.app (.var ⟨20, "%loop"⟩) (.var ⟨11, "total"⟩)) (.var ⟨12, "i"⟩))))) (fun _ _ => True) [(⟨10, "twice"⟩, twice₁₀_val), (⟨6, "mathx.Add"⟩, mathx.Add₆_fn.clos), (⟨0, "mathx.Calls"⟩, (.ref 0))] [[(.int 0)]] :=
  Holds.of_wp (S := loopContracts) (Γ := [mathx.Add₆_fn]) (.cons .nil mathx.Add₆_body) top1_wp
