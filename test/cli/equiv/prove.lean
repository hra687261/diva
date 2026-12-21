import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `clamp`. -/
def clamp₃_spec : FunSpec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (lo₁ ≤ hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int) (r₄ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ res = .int r₄ ∧ ((lo₁ ≤ r₄) ∧ (r₄ ≤ hi₂))
      | _, _, _, _ => False }

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₃_fn : RecFun where
  name := ⟨3, "clamp"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.var ⟨1, "lo"⟩) (.ite (.binop .gt (.var ⟨0, "x"⟩) (.var ⟨2, "hi"⟩)) (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩)))
  ρ := []
  spec := clamp₃_spec

/-- The result of `clamp` is an integer. -/
theorem clamp₃_gives : clamp₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [clamp₃_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₃_body : clamp₃_fn.BodyOk .none [clamp₃_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body_st [⟨0, "x"⟩, ⟨1, "lo"⟩, ⟨2, "hi"⟩] [] [] []
    (fun (r₄_v : Value) (μ' : Store) => ∃ (r₄ : Int), r₄_v = .int r₄ ∧ ((lo₁ ≤ r₄) ∧ (r₄ ≤ hi₂)))
    [(⟨3, "clamp"⟩, none)] [.value] [] [] true
    (.forallInt (.imp (.not (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩))) (.and (.imp (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩)) (.eq (.tmp 0) (.var ⟨2, "hi"⟩))) (.imp (.not (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩))) (.eq (.tmp 0) (.var ⟨0, "x"⟩))))) (.forallInt (.and (.imp (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.eq (.tmp 1) (.var ⟨1, "lo"⟩))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩))) (.eq (.tmp 1) (.tmp 0)))) (.appS 0 [.init] [(.int (.tmp 1))])))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun _ _ ⟨r₄, hres, h⟩ => .intro x₀ (.intro lo₁ (.intro hi₂ (.intro r₄ (⟨rfl, rfl, rfl, hres, h⟩)))))
  kernel_show ((∀ t0 : Int, ((¬ (x₀ < lo₁)) → (((hi₂ < x₀) → (t0 = hi₂)) ∧ ((¬ (hi₂ < x₀)) → (t0 = x₀)))) → (∀ t1 : Int, (((x₀ < lo₁) → (t1 = lo₁)) ∧ ((¬ (x₀ < lo₁)) → (t1 = t0))) → (∃ (r₄ : Int), (Value.int t1) = .int r₄ ∧ ((lo₁ ≤ r₄) ∧ (r₄ ≤ hi₂))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₃_correct : clamp₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₃_fn]) (.cons .nil clamp₃_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₆_val : Value := .clos [] ⟨5, "x"⟩ (.binop .add (.var ⟨5, "x"⟩) (.var ⟨5, "x"⟩)) [(⟨3, "clamp"⟩, clamp₃_fn.clos)]

/-- The proof obligation of the top-level expression `(((clamp 5) 0) 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [clamp₃_fn] (.app (.app (.app (.var ⟨3, "clamp"⟩) (.int 5)) (.int 0)) (.int 10)) (fun _ _ => True) [(⟨6, "twice"⟩, twice₆_val), (⟨3, "clamp"⟩, clamp₃_fn.clos)] μ := by
  apply Vc.vc_body_unit_st [] [] [] [] (fun _ => True) [(⟨3, "clamp"⟩, some 3)] [.int] [] []
    (.and (.appS 1 [.init] [(.int (.lit 5)), (.int (.lit 0)), (.int (.lit 10))]) (.forallInt .tt (.forallStore (.appS 2 [.init, (.tmp 1)] [(.int (.lit 5)), (.int (.lit 0)), (.int (.lit 10)), (.int (.tmp 0))]) (.appS 0 [(.tmp 1)] []))))
    (by decide +kernel) rfl rfl rfl rfl (by exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨clamp₃_gives, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((clamp₃_spec.pre [(Value.int (5 : Int)), (Value.int (0 : Int)), (Value.int (10 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (clamp₃_spec.post [(Value.int (5 : Int)), (Value.int (0 : Int)), (Value.int (10 : Int))] (μ) (Value.int t0) (t1)) → True)))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, clamp₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(((clamp 5) 0) 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.app (.var ⟨3, "clamp"⟩) (.int 5)) (.int 0)) (.int 10)) (fun _ _ => True) [(⟨6, "twice"⟩, twice₆_val), (⟨3, "clamp"⟩, clamp₃_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [clamp₃_fn]) (.cons .nil clamp₃_body) (top1_wp μ)
