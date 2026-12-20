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
        | [arg0], _ => ∃ (c₅_0 : Int) (c₅_1 : Int) (n₀ : Int), arg0 = .record [.int c₅_0, .int c₅_1] ∧ ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ isSInt32 c₅_0 ∧ isSInt32 c₅_1 ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000)) ∧ ((0 ≤ c₅_0) ∧ (c₅_0 ≤ n₀)) ∧ (c₅_1 = (2 * c₅_0))
        | _, _ => False
      post := fun _ _ res _ => ∃ (n₀ : Int) (result₁₁ : Int), ρ.lookup ⟨0, "n"⟩ = some (.int n₀) ∧ res = .int result₁₁ ∧ (isSInt32 result₁₁) ∧ (result₁₁ = (2 * n₀)) }
  | _ => none

/-- `let twice n = ...`, with its contract. -/
def twice₁₀_fn : RecFun where
  name := ⟨10, "twice"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨1, "c"⟩ (.record [(.int 0), (.int 0)]) (.letrec ⟨4, "%loop"⟩ ⟨5, "c"⟩ (.ite (.binop .lt (.field (.var ⟨5, "c"⟩) 0) (.var ⟨0, "n"⟩)) (.letin ⟨7, "c"⟩ (.setField (.var ⟨5, "c"⟩) 1 (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨5, "c"⟩) 1) (.int 2)) (.letin ⟨6, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨9, "c"⟩ (.setField (.var ⟨7, "c"⟩) 0 (.letin ⟨-5, "%r"⟩ (.binop .add (.field (.var ⟨7, "c"⟩) 0) (.int 1)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨9, "c"⟩)))) (.letin ⟨-4, "%call"⟩ .unit (.letin ⟨2, "c"⟩ (.var ⟨5, "c"⟩) (.field (.var ⟨2, "c"⟩) 1)))) (.app (.var ⟨4, "%loop"⟩) (.var ⟨1, "c"⟩))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) (result₁₁ : Int), arg0 = .int n₀ ∧ res = .int result₁₁ ∧ (isSInt32 result₁₁) ∧ (result₁₁ = (2 * n₀))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₀_body : twice₁₀_fn.BodyOk loopContracts [twice₁₀_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  simp [twice₁₀_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc, loopContracts, wpFun, Expr.isLam, splitLams] at hpre ⊢
  all_goals split_subst_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₀_correct : twice₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := loopContracts) (Γ := [twice₁₀_fn]) (.cons .nil twice₁₀_body) (by simp)

/-- The contract of `twice` on integers, booleans, lists and records, for the calls in the proofs by `vc`. -/
def twice₁₀_ispec : Vc.IntSpec where
  pre := fun
    | [.int n₀] => (isSInt32 n₀) ∧ ((0 ≤ n₀) ∧ (n₀ ≤ 1000))
    | _ => False
  post := fun
    | [.int n₀, .int result₁₁] => (isSInt32 result₁₁) ∧ (result₁₁ = (2 * n₀))
    | _ => False

/-- `twice₁₀_ispec` says what the contract of `twice` says. -/
theorem twice₁₀_link : twice₁₀_ispec.Link twice₁₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [twice₁₀_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [twice₁₀_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(twice 5)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp loopContracts [twice₁₀_fn] (.app (.var ⟨10, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨10, "twice"⟩, twice₁₀_fn.clos)] μ := by
  apply Vc.vc_top [(⟨10, "twice"⟩, some 1)] [some twice₁₀_ispec]
    (.app 1 [(.int (.lit 5))])
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨twice₁₀_link, trivial⟩) (fun _ _ => trivial)
  kernel_show ((isSInt32 (5 : Int)) ∧ ((0 ≤ (5 : Int)) ∧ ((5 : Int) ≤ 1000)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(twice 5)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨10, "twice"⟩) (.int 5)) (fun _ _ => True) [(⟨10, "twice"⟩, twice₁₀_fn.clos)] μ :=
  Holds.of_wp (S := loopContracts) (Γ := [twice₁₀_fn]) (.cons .nil twice₁₀_body) (top1_wp μ)
