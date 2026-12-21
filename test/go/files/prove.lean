import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `twice`. -/
def twice₃_spec : FunSpec := {
    pre := fun
      | [arg0], μ => ∃ (x₁ : Int) (Base₀ : Int), μ[0]? = some [.int Base₀] ∧ arg0 = .int x₁ ∧ (isSInt64 Base₀) ∧ (isSInt64 x₁) ∧ (x₁ ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁ : Int) («%result₄» : Int) (Base₀ : Int), μ'[0]? = some [.int Base₀] ∧ μ'[0]? = μ[0]? ∧ arg0 = .int x₁ ∧ res = .int «%result₄» ∧ (isSInt64 Base₀) ∧ (isSInt64 «%result₄»)
      | _, _, _, _ => False }

/-- `let twice x = ...`, with its contract. -/
def twice₃_fn : RecFun where
  name := ⟨3, "twice"⟩
  recursive := false
  x := ⟨1, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .mul (.int 2) (.var ⟨1, "x"⟩)) (.letin ⟨2, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨0, "Base"⟩, (.ref 0))]
  spec := twice₃_spec

/-- The result of `twice` is an integer. -/
theorem twice₃_gives : twice₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [twice₃_spec] at h
  split at h
  · obtain ⟨_, r, _, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₃_body : twice₃_fn.BodyOk .none [twice₃_fn] := by
  intro va μ ⟨x₁, Base₀, hg0, hva, hpre⟩
  subst hva
  apply Vc.vc_body_st [⟨1, "x"⟩] [] [] [(⟨0, "Base"⟩, 0)]
    (fun («%result₄_v» : Value) (μ' : Store) => ∃ («%result₄» : Int), «%result₄_v» = .int «%result₄» ∧ ∃ (Base₀ : Int), μ'[0]? = some [.int Base₀] ∧ μ'[0]? = μ[0]? ∧ (isSInt64 Base₀) ∧ (isSInt64 «%result₄»))
    [(⟨3, "twice"⟩, none)] [.value] [] [] true
    (.forallInt (.eq (.tmp 0) (.mul (.lit 2) (.var ⟨1, "x"⟩))) (.and (.and (.le (.lit (-9223372036854775808)) (.tmp 0)) (.le (.tmp 0) (.lit 9223372036854775807))) (.appS 0 [.init] [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₄», hres, w0, hc0, hf0, h⟩ => .intro x₁ (.intro «%result₄» (.intro w0 (⟨hc0, hf0, rfl, hres, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = ((2 : Int) * x₁)) → ((((-9223372036854775808 : Int) ≤ t0) ∧ (t0 ≤ (9223372036854775807 : Int))) ∧ (∃ («%result₄» : Int), (Value.int t0) = .int «%result₄» ∧ ∃ (Base₀ : Int), μ[0]? = some [.int Base₀] ∧ μ[0]? = μ[0]? ∧ (isSInt64 Base₀) ∧ (isSInt64 «%result₄»)))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₃_correct : twice₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₃_fn]) (.cons .nil twice₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = ((twice 5) + !Base) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. It runs from the store
    that the global variables make. If the proof fails, write one by hand. -/
theorem top1_wp :
    wp .none [twice₃_fn] (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨3, "twice"⟩) (.int 5)) (.deref (.var ⟨0, "Base"⟩))) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨3, "twice"⟩, twice₃_fn.clos), (⟨0, "Base"⟩, (.ref 0))] [[(.int 1)]] := by
  generalize hμ : ([[(.int 1)]] : Store) = μ
  apply Vc.vc_body_unit_st [] [] [] [(⟨0, "Base"⟩, 0)] (fun _ => True) [(⟨3, "twice"⟩, some 1)] [.int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 5))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 5)), (.int (.tmp 0))]) (.and (.ok (.tmp 1) (.deref (.ref 0))) (.forallVal (.gives (.tmp 1) (.deref (.ref 0)) (.tmp 2)) (.and (.isInt (.tmp 2)) (.forallInt (.veq (.tmp 2) (.int (.tmp 3))) (.forallInt (.eq (.tmp 4) (.add (.tmp 0) (.tmp 3))) (.and (.and (.le (.lit (-9223372036854775808)) (.tmp 4)) (.le (.tmp 4) (.lit 9223372036854775807))) (.appS 0 [(.tmp 1)] []))))))))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨twice₃_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((twice₃_spec.pre [(Value.int (5 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (twice₃_spec.post [(Value.int (5 : Int))] (μ) (Value.int t0) (t1)) → ((Outcome.isOk (derefV t1 (Value.ref 0)) = true) ∧ (∀ t2 : Value, ((derefV t1 (Value.ref 0)) = .ok t2) → ((Value.isInt t2 = true) ∧ (∀ t3 : Int, (t2 = (Value.int t3)) → (∀ t4 : Int, (t4 = (t0 + t3)) → ((((-9223372036854775808 : Int) ≤ t4) ∧ (t4 ≤ (9223372036854775807 : Int))) ∧ True)))))))))
  subst hμ
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, twice₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let %r = ((twice 5) + !Base) in (let _ = (assert (if (-9223372036854775808 <= %r) then (%r <= 9223372036854775807) else false)) in %r))` runs without error. -/
theorem top1_safe : Holds (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.var ⟨3, "twice"⟩) (.int 5)) (.deref (.var ⟨0, "Base"⟩))) (.letin ⟨5, "_"⟩ (.assert (.ite (.binop .le (.int (-9223372036854775808)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 9223372036854775807)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨3, "twice"⟩, twice₃_fn.clos), (⟨0, "Base"⟩, (.ref 0))] [[(.int 1)]] :=
  Holds.of_wp (S := .none) (Γ := [twice₃_fn]) (.cons .nil twice₃_body) top1_wp
