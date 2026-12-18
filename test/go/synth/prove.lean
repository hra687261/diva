import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let max a b = ...`, with its contract. -/
def max₂_fn : RecFun where
  name := ⟨2, "max"⟩
  recursive := false
  x := ⟨0, "a"⟩
  rest := [⟨1, "b"⟩]
  body := (.ite (.binop .gt (.var ⟨0, "a"⟩) (.var ⟨1, "b"⟩)) (.var ⟨0, "a"⟩) (.var ⟨1, "b"⟩))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₀ : Int) (b₁ : Int), arg0 = .int a₀ ∧ arg1 = .int b₁ ∧ (isSInt32 a₀) ∧ (isSInt32 b₁)
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (a₀ : Int) (b₁ : Int) («%result₃» : Int), arg0 = .int a₀ ∧ arg1 = .int b₁ ∧ res = .int «%result₃» ∧ (isSInt32 «%result₃») ∧ (((«%result₃» ≥ a₀) ∧ («%result₃» ≥ b₁)) ∧ ((«%result₃» = a₀) ∨ («%result₃» = b₁)))
      | _, _, _, _ => False }

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₂_body : max₂_fn.BodyOk .none [max₂_fn] := by
  intro va0 va1 μ ⟨a₀, b₁, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [⟨0, "a"⟩, ⟨1, "b"⟩] (fun «%result₃» : Int => (isSInt32 «%result₃») ∧ (((«%result₃» ≥ a₀) ∧ («%result₃» ≥ b₁)) ∧ ((«%result₃» = a₀) ∨ («%result₃» = b₁))))
    (.allTmp (.and (.imp (.lt (.var ⟨1, "b"⟩) (.var ⟨0, "a"⟩)) (.eq (.tmp 0) (.var ⟨0, "a"⟩))) (.imp (.not (.lt (.var ⟨1, "b"⟩) (.var ⟨0, "a"⟩))) (.eq (.tmp 0) (.var ⟨1, "b"⟩)))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.lt (.var ⟨1, "b"⟩) (.var ⟨0, "a"⟩)) .tt) (.imp (.not (.lt (.var ⟨1, "b"⟩) (.var ⟨0, "a"⟩))) .tt))) (.app 0 [(.tmp 0)])))
    (by decide +kernel) rfl (fun r h => .intro a₀ (.intro b₁ (.intro r (⟨rfl, rfl, rfl, h⟩))))
  kernel_show (∀ t0 : Int, (((b₁ < a₀) → (t0 = a₀)) ∧ ((¬ (b₁ < a₀)) → (t0 = b₁))) → (((True ∧ (True ∧ True)) ∧ (((b₁ < a₀) → True) ∧ ((¬ (b₁ < a₀)) → True))) ∧ (isSInt32 t0) ∧ (((t0 ≥ a₀) ∧ (t0 ≥ b₁)) ∧ ((t0 = a₀) ∨ (t0 = b₁)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₂_correct : max₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₂_fn]) (.cons .nil max₂_body) (by simp)

/-- The proof obligation of the top-level expression `((max 3) 4)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [max₂_fn] (.app (.app (.var ⟨2, "max"⟩) (.int 3)) (.int 4)) (fun _ _ => True) [(⟨2, "max"⟩, max₂_fn.clos)] μ := by
  simp [max₂_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `((max 3) 4)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨2, "max"⟩) (.int 3)) (.int 4)) (fun _ _ => True) [(⟨2, "max"⟩, max₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [max₂_fn]) (.cons .nil max₂_body) (top1_wp μ)
