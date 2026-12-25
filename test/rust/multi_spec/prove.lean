import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `lib::inc`. -/
def lib.inc₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isSInt32 x₀) ∧ ((0 ≤ x₀) ∧ (x₀ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₀ : Int) («%result₃» : Int), μ <+: μ' ∧ arg0 = .int x₀ ∧ res = .int «%result₃» ∧ (isSInt32 «%result₃») ∧ («%result₃» = (x₀ + 1))
      | _, _, _, _ => False }

/-- `let lib::inc x = ...`, with its contract. -/
def lib.inc₂_fn : RecFun where
  name := ⟨2, "lib::inc"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨0, "x"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := lib.inc₂_spec

/-- The result of `lib::inc` is an integer. -/
theorem lib.inc₂_gives : lib.inc₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [lib.inc₂_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `lib::inc`. If the proof fails, write one by hand. -/
theorem lib.inc₂_body : lib.inc₂_fn.BodyOk .none [lib.inc₂_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨0, "x"⟩, .int)] []
    (fun («%result₃_v» : Value) (μ' : Store) => ∃ («%result₃» : Int), «%result₃_v» = .int «%result₃» ∧ μ <+: μ' ∧ (isSInt32 «%result₃») ∧ («%result₃» = (x₀ + 1)))
    [(⟨2, "lib::inc"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.add (.var ⟨0, "x"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.post .init [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₃», hres, hf0, h⟩ => .intro x₀ (.intro «%result₃» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₀ + (1 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ («%result₃» : Int), (Value.int t0) = .int «%result₃» ∧ μ <+: μ ∧ (isSInt32 «%result₃») ∧ («%result₃» = (x₀ + 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `lib::inc` meets its contract: every call of `lib::inc` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem lib.inc₂_correct : lib.inc₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [lib.inc₂_fn]) (.cons .nil lib.inc₂_body) (by simp)

/-- The contract of `next`. -/
def next₅_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₄ : Int), arg0 = .int x₄ ∧ (isSInt32 x₄) ∧ ((0 ≤ x₄) ∧ (x₄ < 100))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₄ : Int) («%result₆» : Int), μ <+: μ' ∧ arg0 = .int x₄ ∧ res = .int «%result₆» ∧ (isSInt32 «%result₆») ∧ («%result₆» = (x₄ + 1))
      | _, _, _, _ => False }

/-- `let next x = ...`, with its contract. -/
def next₅_fn : RecFun where
  name := ⟨5, "next"⟩
  recursive := false
  x := ⟨4, "x"⟩
  body := (.app (.var ⟨2, "lib::inc"⟩) (.var ⟨4, "x"⟩))
  ρ := [(⟨2, "lib::inc"⟩, lib.inc₂_fn.clos)]
  spec := next₅_spec

/-- The result of `next` is an integer. -/
theorem next₅_gives : next₅_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [next₅_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₅_body : next₅_fn.BodyOk .none [next₅_fn, lib.inc₂_fn] := by
  intro va μ ⟨x₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨4, "x"⟩, .int)] []
    (fun («%result₆_v» : Value) (μ' : Store) => ∃ («%result₆» : Int), «%result₆_v» = .int «%result₆» ∧ μ <+: μ' ∧ (isSInt32 «%result₆») ∧ («%result₆» = (x₄ + 1)))
    [(⟨5, "next"⟩, none), (⟨2, "lib::inc"⟩, some ⟨1, [], .int⟩)] [] [] true
    (.and (.pre ⟨2, "lib::inc"⟩ [(.int (.var ⟨4, "x"⟩))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨2, "lib::inc"⟩ [(.int (.var ⟨4, "x"⟩))] .init (.int (.tmp 0)) (.tmp 1)) (.post (.tmp 1) [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl, rfl, lib.inc₂_gives⟩, trivial⟩) trivial
    (fun _ _ ⟨«%result₆», hres, hf0, h⟩ => .intro x₄ (.intro «%result₆» (⟨hf0, rfl, hres, h⟩)))
  kernel_show (((lib.inc₂_spec.pre [(Value.int x₄)] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (lib.inc₂_spec.post [(Value.int x₄)] (μ) (Value.int t0) (t1)) → (∃ («%result₆» : Int), (Value.int t0) = .int «%result₆» ∧ μ <+: t1 ∧ (isSInt32 «%result₆») ∧ («%result₆» = (x₄ + 1)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, lib.inc₂_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₅_correct : next₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₅_fn, lib.inc₂_fn]) (.cons (.cons .nil lib.inc₂_body) next₅_body) (by simp)

/-- The proof obligation of the top-level expression `(next 3)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [next₅_fn, lib.inc₂_fn] (.app (.var ⟨5, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨5, "next"⟩, next₅_fn.clos), (⟨2, "lib::inc"⟩, lib.inc₂_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨5, "next"⟩, some ⟨1, [], .int⟩), (⟨2, "lib::inc"⟩, none)] [] []
    (.and (.pre ⟨5, "next"⟩ [(.int (.lit 3))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨5, "next"⟩ [(.int (.lit 3))] .init (.int (.tmp 0)) (.tmp 1)) (.post (.tmp 1) []))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, next₅_gives⟩, rfl, trivial, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((next₅_spec.pre [(Value.int (3 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (next₅_spec.post [(Value.int (3 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, next₅_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(next 3)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨5, "next"⟩) (.int 3)) (fun _ _ => True) [(⟨5, "next"⟩, next₅_fn.clos), (⟨2, "lib::inc"⟩, lib.inc₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [next₅_fn, lib.inc₂_fn]) (.cons (.cons .nil lib.inc₂_body) next₅_body) (top1_wp μ)
