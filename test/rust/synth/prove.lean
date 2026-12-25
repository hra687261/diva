import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `max`. -/
def max₂_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (a₀ : Int) (b₁ : Int), arg0 = .int a₀ ∧ arg1 = .int b₁ ∧ (isSInt32 a₀) ∧ (isSInt32 b₁)
      | _, _ => False
    post := fun
      | [arg0, arg1], μ, res, μ' => ∃ (a₀ : Int) (b₁ : Int) («%result₃» : Int), μ <+: μ' ∧ arg0 = .int a₀ ∧ arg1 = .int b₁ ∧ res = .int «%result₃» ∧ (isSInt32 «%result₃») ∧ (((«%result₃» ≥ a₀) ∧ («%result₃» ≥ b₁)) ∧ ((«%result₃» = a₀) ∨ («%result₃» = b₁)))
      | _, _, _, _ => False }

/-- `let max a b = ...`, with its contract. -/
def max₂_fn : RecFun where
  name := ⟨2, "max"⟩
  recursive := false
  x := ⟨0, "a"⟩
  rest := [⟨1, "b"⟩]
  body := (.ite (.binop .gt (.var ⟨0, "a"⟩) (.var ⟨1, "b"⟩)) (.var ⟨0, "a"⟩) (.var ⟨1, "b"⟩))
  ρ := []
  spec := max₂_spec

/-- The result of `max` is an integer. -/
theorem max₂_gives : max₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [max₂_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `max`. If the proof fails, write one by hand. -/
theorem max₂_body : max₂_fn.BodyOk .none [max₂_fn] := by
  intro va0 va1 μ ⟨a₀, b₁, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [(⟨0, "a"⟩, .int), (⟨1, "b"⟩, .int)] []
    (fun («%result₃_v» : Value) (μ' : Store) => ∃ («%result₃» : Int), «%result₃_v» = .int «%result₃» ∧ μ <+: μ' ∧ (isSInt32 «%result₃») ∧ (((«%result₃» ≥ a₀) ∧ («%result₃» ≥ b₁)) ∧ ((«%result₃» = a₀) ∨ («%result₃» = b₁))))
    [(⟨2, "max"⟩, none)] [] [] true
    (.forall_ .int (.and (.imp (.lt (.var ⟨1, "b"⟩) (.var ⟨0, "a"⟩)) (.eq (.tmp 0) (.var ⟨0, "a"⟩))) (.imp (.not (.lt (.var ⟨1, "b"⟩) (.var ⟨0, "a"⟩))) (.eq (.tmp 0) (.var ⟨1, "b"⟩)))) (.post .init [(.int (.tmp 0))]))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₃», hres, hf0, h⟩ => .intro a₀ (.intro b₁ (.intro «%result₃» (⟨hf0, rfl, rfl, hres, h⟩))))
  kernel_show ((∀ t0 : Int, (((b₁ < a₀) → (t0 = a₀)) ∧ ((¬ (b₁ < a₀)) → (t0 = b₁))) → (∃ («%result₃» : Int), (Value.int t0) = .int «%result₃» ∧ μ <+: μ ∧ (isSInt32 «%result₃») ∧ (((«%result₃» ≥ a₀) ∧ («%result₃» ≥ b₁)) ∧ ((«%result₃» = a₀) ∨ («%result₃» = b₁))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `max` meets its contract: every call of `max` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem max₂_correct : max₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [max₂_fn]) (.cons .nil max₂_body) (by simp)

/-- The proof obligation of the top-level expression `((max 3) 4)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [max₂_fn] (.app (.app (.var ⟨2, "max"⟩) (.int 3)) (.int 4)) (fun _ _ => True) [(⟨2, "max"⟩, max₂_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨2, "max"⟩, some ⟨2, [], .int⟩)] [] []
    (.and (.pre ⟨2, "max"⟩ [(.int (.lit 3)), (.int (.lit 4))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨2, "max"⟩ [(.int (.lit 3)), (.int (.lit 4))] .init (.int (.tmp 0)) (.tmp 1)) (.post (.tmp 1) []))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, max₂_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((max₂_spec.pre [(Value.int (3 : Int)), (Value.int (4 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (max₂_spec.post [(Value.int (3 : Int)), (Value.int (4 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, max₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `((max 3) 4)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.var ⟨2, "max"⟩) (.int 3)) (.int 4)) (fun _ _ => True) [(⟨2, "max"⟩, max₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [max₂_fn]) (.cons .nil max₂_body) (top1_wp μ)
