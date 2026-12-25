import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `digit`. -/
def digit₁_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₀ : Int), arg0 = .int x₀ ∧ (isUInt32 x₀)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₀ : Int) («%result₂» : Int), μ <+: μ' ∧ arg0 = .int x₀ ∧ res = .int «%result₂» ∧ (isUInt32 «%result₂») ∧ («%result₂» < 10)
      | _, _, _, _ => False }

/-- `let digit x = ...`, with its contract. -/
def digit₁_fn : RecFun where
  name := ⟨1, "digit"⟩
  recursive := false
  x := ⟨0, "x"⟩
  body := (.binop .mod (.var ⟨0, "x"⟩) (.int 10))
  ρ := []
  spec := digit₁_spec

/-- The result of `digit` is an integer. -/
theorem digit₁_gives : digit₁_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [digit₁_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `digit`. If the proof fails, write one by hand. -/
theorem digit₁_body : digit₁_fn.BodyOk .none [digit₁_fn] := by
  intro va μ ⟨x₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨0, "x"⟩, .int)] []
    (fun («%result₂_v» : Value) (μ' : Store) => ∃ («%result₂» : Int), «%result₂_v» = .int «%result₂» ∧ μ <+: μ' ∧ (isUInt32 «%result₂») ∧ («%result₂» < 10))
    [(⟨1, "digit"⟩, none)] [] [] true
    (.post .init [(.int (.mod (.var ⟨0, "x"⟩) (.lit 10)))])
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₂», hres, hf0, h⟩ => .intro x₀ (.intro «%result₂» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∃ («%result₂» : Int), (Value.int (Int.tmod x₀ (10 : Int))) = .int «%result₂» ∧ μ <+: μ ∧ (isUInt32 «%result₂») ∧ («%result₂» < 10)))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `digit` meets its contract: every call of `digit` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem digit₁_correct : digit₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [digit₁_fn]) (.cons .nil digit₁_body) (by simp)

/-- The contract of `dec`. -/
def dec₅_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₃ : Int), arg0 = .int x₃ ∧ (isUInt32 x₃) ∧ (x₃ > 0)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₃ : Int) («%result₆» : Int), μ <+: μ' ∧ arg0 = .int x₃ ∧ res = .int «%result₆» ∧ (isUInt32 «%result₆») ∧ («%result₆» = (x₃ - 1))
      | _, _, _, _ => False }

/-- `let dec x = ...`, with its contract. -/
def dec₅_fn : RecFun where
  name := ⟨5, "dec"⟩
  recursive := false
  x := ⟨3, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨3, "x"⟩) (.int 1)) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4294967295)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨1, "digit"⟩, digit₁_fn.clos)]
  spec := dec₅_spec

/-- The result of `dec` is an integer. -/
theorem dec₅_gives : dec₅_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [dec₅_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₅_body : dec₅_fn.BodyOk .none [dec₅_fn, digit₁_fn] := by
  intro va μ ⟨x₃, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨3, "x"⟩, .int)] []
    (fun («%result₆_v» : Value) (μ' : Store) => ∃ («%result₆» : Int), «%result₆_v» = .int «%result₆» ∧ μ <+: μ' ∧ (isUInt32 «%result₆») ∧ («%result₆» = (x₃ - 1)))
    [(⟨5, "dec"⟩, none), (⟨1, "digit"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.sub (.var ⟨3, "x"⟩) (.lit 1))) (.and (.and (.le (.lit 0) (.tmp 0)) (.le (.tmp 0) (.lit 4294967295))) (.post .init [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₆», hres, hf0, h⟩ => .intro x₃ (.intro «%result₆» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₃ - (1 : Int))) → ((((0 : Int) ≤ t0) ∧ (t0 ≤ (4294967295 : Int))) ∧ (∃ («%result₆» : Int), (Value.int t0) = .int «%result₆» ∧ μ <+: μ ∧ (isUInt32 «%result₆») ∧ («%result₆» = (x₃ - 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₅_correct : dec₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₅_fn, digit₁_fn]) (.cons (.cons .nil digit₁_body) dec₅_body) (by simp)

/-- The proof obligation of the top-level expression `(if ((digit (dec 0)) = 9) then 9 else ())`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [dec₅_fn, digit₁_fn] (.ite (.binop .eq (.app (.var ⟨1, "digit"⟩) (.app (.var ⟨5, "dec"⟩) (.int 0))) (.int 9)) (.int 9) .unit) (fun _ _ => True) [(⟨5, "dec"⟩, dec₅_fn.clos), (⟨1, "digit"⟩, digit₁_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨5, "dec"⟩, some ⟨1, [], .int⟩), (⟨1, "digit"⟩, some ⟨1, [], .int⟩)] [] []
    (.and (.pre ⟨5, "dec"⟩ [(.int (.lit 0))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨5, "dec"⟩ [(.int (.lit 0))] .init (.int (.tmp 0)) (.tmp 1)) (.and (.pre ⟨1, "digit"⟩ [(.int (.tmp 0))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨1, "digit"⟩ [(.int (.tmp 0))] (.tmp 1) (.int (.tmp 2)) (.tmp 3)) (.forall_ .val (.and (.imp (.eq (.tmp 2) (.lit 9)) (.veq (.tmp 4) (.int (.lit 9)))) (.imp (.not (.eq (.tmp 2) (.lit 9))) (.veq (.tmp 4) .unit))) (.post (.tmp 3) []))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, dec₅_gives⟩, rfl, ⟨rfl, rfl, rfl, digit₁_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((dec₅_spec.pre [(Value.int (0 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (dec₅_spec.post [(Value.int (0 : Int))] (μ) (Value.int t0) (t1)) → ((digit₁_spec.pre [(Value.int t0)] (t1)) ∧ (∀ t2 : Int, True → (∀ t3 : Store, (digit₁_spec.post [(Value.int t0)] (t1) (Value.int t2) (t3)) → (∀ t4 : Value, (((t2 = (9 : Int)) → (t4 = (Value.int (9 : Int)))) ∧ ((¬ (t2 = (9 : Int))) → (t4 = Value.unit))) → True)))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, dec₅_spec, digit₁_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(if ((digit (dec 0)) = 9) then 9 else ())` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.ite (.binop .eq (.app (.var ⟨1, "digit"⟩) (.app (.var ⟨5, "dec"⟩) (.int 0))) (.int 9)) (.int 9) .unit) (fun _ _ => True) [(⟨5, "dec"⟩, dec₅_fn.clos), (⟨1, "digit"⟩, digit₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [dec₅_fn, digit₁_fn]) (.cons (.cons .nil digit₁_body) dec₅_body) (top1_wp μ)
