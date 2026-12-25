import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `to_i8`. -/
def to_i8₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (a₀ : Int), arg0 = .int a₀ ∧ (isSInt32 a₀) ∧ ((a₀ ≥ 128) ∧ (a₀ < 256))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (a₀ : Int) («%result₃» : Int), μ <+: μ' ∧ arg0 = .int a₀ ∧ res = .int «%result₃» ∧ (isSInt8 «%result₃») ∧ («%result₃» = (a₀ - 256))
      | _, _, _, _ => False }

/-- `let to_i8 a = ...`, with its contract. -/
def to_i8₂_fn : RecFun where
  name := ⟨2, "to_i8"⟩
  recursive := false
  x := ⟨0, "a"⟩
  body := (.letin ⟨1, "%c"⟩ (.binop .mod (.binop .add (.binop .mod (.var ⟨0, "a"⟩) (.int 256)) (.int 256)) (.int 256)) (.ite (.binop .le (.var ⟨1, "%c"⟩) (.int 127)) (.var ⟨1, "%c"⟩) (.binop .sub (.var ⟨1, "%c"⟩) (.int 256))))
  ρ := []
  spec := to_i8₂_spec

/-- The result of `to_i8` is an integer. -/
theorem to_i8₂_gives : to_i8₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [to_i8₂_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `to_i8`. If the proof fails, write one by hand. -/
theorem to_i8₂_body : to_i8₂_fn.BodyOk .none [to_i8₂_fn] := by
  intro va μ ⟨a₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨0, "a"⟩, .int)] []
    (fun («%result₃_v» : Value) (μ' : Store) => ∃ («%result₃» : Int), «%result₃_v» = .int «%result₃» ∧ μ <+: μ' ∧ (isSInt8 «%result₃») ∧ («%result₃» = (a₀ - 256)))
    [(⟨2, "to_i8"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.mod (.add (.mod (.var ⟨0, "a"⟩) (.lit 256)) (.lit 256)) (.lit 256))) (.forall_ .int (.and (.imp (.le (.tmp 0) (.lit 127)) (.eq (.tmp 1) (.tmp 0))) (.imp (.not (.le (.tmp 0) (.lit 127))) (.eq (.tmp 1) (.sub (.tmp 0) (.lit 256))))) (.post .init [(.int (.tmp 1))])))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₃», hres, hf0, h⟩ => .intro a₀ (.intro «%result₃» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (Int.tmod ((Int.tmod a₀ (256 : Int)) + (256 : Int)) (256 : Int))) → (∀ t1 : Int, (((t0 ≤ (127 : Int)) → (t1 = t0)) ∧ ((¬ (t0 ≤ (127 : Int))) → (t1 = (t0 - (256 : Int))))) → (∃ («%result₃» : Int), (Value.int t1) = .int «%result₃» ∧ μ <+: μ ∧ (isSInt8 «%result₃») ∧ («%result₃» = (a₀ - 256))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `to_i8` meets its contract: every call of `to_i8` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem to_i8₂_correct : to_i8₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [to_i8₂_fn]) (.cons .nil to_i8₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = (0 - (to_i8 200)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [to_i8₂_fn] (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.app (.var ⟨2, "to_i8"⟩) (.int 200))) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨2, "to_i8"⟩, to_i8₂_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨2, "to_i8"⟩, some ⟨1, [], .int⟩)] [] []
    (.and (.pre ⟨2, "to_i8"⟩ [(.int (.lit 200))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨2, "to_i8"⟩ [(.int (.lit 200))] .init (.int (.tmp 0)) (.tmp 1)) (.forall_ .int (.eq (.tmp 2) (.sub (.lit 0) (.tmp 0))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.post (.tmp 1) []))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, to_i8₂_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((to_i8₂_spec.pre [(Value.int (200 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (to_i8₂_spec.post [(Value.int (200 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = ((0 : Int) - t0)) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ True)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, to_i8₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let %r = (0 - (to_i8 200)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.app (.var ⟨2, "to_i8"⟩) (.int 200))) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (fun _ _ => True) [(⟨2, "to_i8"⟩, to_i8₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [to_i8₂_fn]) (.cons .nil to_i8₂_body) (top1_wp μ)
