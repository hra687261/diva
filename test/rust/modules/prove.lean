import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `util::clamp`. -/
def util.clamp₃_spec : FunSpec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂) ∧ (lo₁ ≤ hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], μ, res, μ' => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int) («%result₄» : Int), μ <+: μ' ∧ arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ res = .int «%result₄» ∧ (isSInt32 «%result₄») ∧ ((lo₁ ≤ «%result₄») ∧ («%result₄» ≤ hi₂))
      | _, _, _, _ => False }

/-- `let util::clamp x lo hi = ...`, with its contract. -/
def util.clamp₃_fn : RecFun where
  name := ⟨3, "util::clamp"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.var ⟨1, "lo"⟩) (.ite (.binop .gt (.var ⟨0, "x"⟩) (.var ⟨2, "hi"⟩)) (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩)))
  ρ := []
  spec := util.clamp₃_spec

/-- The result of `util::clamp` is an integer. -/
theorem util.clamp₃_gives : util.clamp₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [util.clamp₃_spec] at h
  split at h
  · obtain ⟨_, _, _, r, _, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `util::clamp`. If the proof fails, write one by hand. -/
theorem util.clamp₃_body : util.clamp₃_fn.BodyOk .none [util.clamp₃_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body [(⟨0, "x"⟩, .int), (⟨1, "lo"⟩, .int), (⟨2, "hi"⟩, .int)] []
    (fun («%result₄_v» : Value) (μ' : Store) => ∃ («%result₄» : Int), «%result₄_v» = .int «%result₄» ∧ μ <+: μ' ∧ (isSInt32 «%result₄») ∧ ((lo₁ ≤ «%result₄») ∧ («%result₄» ≤ hi₂)))
    [(⟨3, "util::clamp"⟩, none)] [] [] true
    (.forall_ .int (.imp (.not (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩))) (.and (.imp (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩)) (.eq (.tmp 0) (.var ⟨2, "hi"⟩))) (.imp (.not (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩))) (.eq (.tmp 0) (.var ⟨0, "x"⟩))))) (.forall_ .int (.and (.imp (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.eq (.tmp 1) (.var ⟨1, "lo"⟩))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩))) (.eq (.tmp 1) (.tmp 0)))) (.post .init [(.int (.tmp 1))])))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₄», hres, hf0, h⟩ => .intro x₀ (.intro lo₁ (.intro hi₂ (.intro «%result₄» (⟨hf0, rfl, rfl, rfl, hres, h⟩)))))
  kernel_show ((∀ t0 : Int, ((¬ (x₀ < lo₁)) → (((hi₂ < x₀) → (t0 = hi₂)) ∧ ((¬ (hi₂ < x₀)) → (t0 = x₀)))) → (∀ t1 : Int, (((x₀ < lo₁) → (t1 = lo₁)) ∧ ((¬ (x₀ < lo₁)) → (t1 = t0))) → (∃ («%result₄» : Int), (Value.int t1) = .int «%result₄» ∧ μ <+: μ ∧ (isSInt32 «%result₄») ∧ ((lo₁ ≤ «%result₄») ∧ («%result₄» ≤ hi₂))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `util::clamp` meets its contract: every call of `util::clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.clamp₃_correct : util.clamp₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.clamp₃_fn]) (.cons .nil util.clamp₃_body) (by simp)

/-- The contract of `geometry::shapes::side`. -/
def geometry.shapes.side₆_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₅ : Int), arg0 = .int x₅ ∧ (isSInt32 x₅)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₅ : Int) («%result₇» : Int), μ <+: μ' ∧ arg0 = .int x₅ ∧ res = .int «%result₇» ∧ (isSInt32 «%result₇») ∧ ((0 ≤ «%result₇») ∧ («%result₇» ≤ 1000))
      | _, _, _, _ => False }

/-- `let geometry::shapes::side x = ...`, with its contract. -/
def geometry.shapes.side₆_fn : RecFun where
  name := ⟨6, "geometry::shapes::side"⟩
  recursive := false
  x := ⟨5, "x"⟩
  body := (.app (.app (.app (.var ⟨3, "util::clamp"⟩) (.var ⟨5, "x"⟩)) (.int 0)) (.int 1000))
  ρ := [(⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)]
  spec := geometry.shapes.side₆_spec

/-- The result of `geometry::shapes::side` is an integer. -/
theorem geometry.shapes.side₆_gives : geometry.shapes.side₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [geometry.shapes.side₆_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `geometry::shapes::side`. If the proof fails, write one by hand. -/
theorem geometry.shapes.side₆_body : geometry.shapes.side₆_fn.BodyOk .none [geometry.shapes.side₆_fn, util.clamp₃_fn] := by
  intro va μ ⟨x₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨5, "x"⟩, .int)] []
    (fun («%result₇_v» : Value) (μ' : Store) => ∃ («%result₇» : Int), «%result₇_v» = .int «%result₇» ∧ μ <+: μ' ∧ (isSInt32 «%result₇») ∧ ((0 ≤ «%result₇») ∧ («%result₇» ≤ 1000)))
    [(⟨6, "geometry::shapes::side"⟩, none), (⟨3, "util::clamp"⟩, some ⟨3, [], .int⟩)] [] [] true
    (.and (.pre ⟨3, "util::clamp"⟩ [(.int (.var ⟨5, "x"⟩)), (.int (.lit 0)), (.int (.lit 1000))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨3, "util::clamp"⟩ [(.int (.var ⟨5, "x"⟩)), (.int (.lit 0)), (.int (.lit 1000))] .init (.int (.tmp 0)) (.tmp 1)) (.post (.tmp 1) [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl, rfl, util.clamp₃_gives⟩, trivial⟩) trivial
    (fun _ _ ⟨«%result₇», hres, hf0, h⟩ => .intro x₅ (.intro «%result₇» (⟨hf0, rfl, hres, h⟩)))
  kernel_show (((util.clamp₃_spec.pre [(Value.int x₅), (Value.int (0 : Int)), (Value.int (1000 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (util.clamp₃_spec.post [(Value.int x₅), (Value.int (0 : Int)), (Value.int (1000 : Int))] (μ) (Value.int t0) (t1)) → (∃ («%result₇» : Int), (Value.int t0) = .int «%result₇» ∧ μ <+: t1 ∧ (isSInt32 «%result₇») ∧ ((0 ≤ «%result₇») ∧ («%result₇» ≤ 1000)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, util.clamp₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `geometry::shapes::side` meets its contract: every call of `geometry::shapes::side` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.shapes.side₆_correct : geometry.shapes.side₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.shapes.side₆_fn, util.clamp₃_fn]) (.cons (.cons .nil util.clamp₃_body) geometry.shapes.side₆_body) (by simp)

/-- The contract of `geometry::doubled`. -/
def geometry.doubled₁₀_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (isSInt32 x₈) ∧ ((0 ≤ x₈) ∧ (x₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₈ : Int) («%result₁₁» : Int), μ <+: μ' ∧ arg0 = .int x₈ ∧ res = .int «%result₁₁» ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = (2 * x₈))
      | _, _, _, _ => False }

/-- `let geometry::doubled x = ...`, with its contract. -/
def geometry.doubled₁₀_fn : RecFun where
  name := ⟨10, "geometry::doubled"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨8, "x"⟩) (.int 2)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨6, "geometry::shapes::side"⟩, geometry.shapes.side₆_fn.clos), (⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)]
  spec := geometry.doubled₁₀_spec

/-- The result of `geometry::doubled` is an integer. -/
theorem geometry.doubled₁₀_gives : geometry.doubled₁₀_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [geometry.doubled₁₀_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `geometry::doubled`. If the proof fails, write one by hand. -/
theorem geometry.doubled₁₀_body : geometry.doubled₁₀_fn.BodyOk .none [geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨8, "x"⟩, .int)] []
    (fun («%result₁₁_v» : Value) (μ' : Store) => ∃ («%result₁₁» : Int), «%result₁₁_v» = .int «%result₁₁» ∧ μ <+: μ' ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = (2 * x₈)))
    [(⟨10, "geometry::doubled"⟩, none), (⟨6, "geometry::shapes::side"⟩, none), (⟨3, "util::clamp"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.mul (.var ⟨8, "x"⟩) (.lit 2))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.post .init [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₁₁», hres, hf0, h⟩ => .intro x₈ (.intro «%result₁₁» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₈ * (2 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ («%result₁₁» : Int), (Value.int t0) = .int «%result₁₁» ∧ μ <+: μ ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = (2 * x₈))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `geometry::doubled` meets its contract: every call of `geometry::doubled` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.doubled₁₀_correct : geometry.doubled₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn]) (.cons (.cons (.cons .nil util.clamp₃_body) geometry.shapes.side₆_body) geometry.doubled₁₀_body) (by simp)

/-- The contract of `geometry::shapes::perimeter`. -/
def geometry.shapes.perimeter₁₅_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (w₁₂ : Int) (h₁₃ : Int), arg0 = .int w₁₂ ∧ arg1 = .int h₁₃ ∧ (isSInt32 w₁₂) ∧ (isSInt32 h₁₃) ∧ ((((0 ≤ w₁₂) ∧ (w₁₂ ≤ 100)) ∧ (0 ≤ h₁₃)) ∧ (h₁₃ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0, arg1], μ, res, μ' => ∃ (w₁₂ : Int) (h₁₃ : Int) («%result₁₆» : Int), μ <+: μ' ∧ arg0 = .int w₁₂ ∧ arg1 = .int h₁₃ ∧ res = .int «%result₁₆» ∧ (isSInt32 «%result₁₆») ∧ («%result₁₆» = (2 * (w₁₂ + h₁₃)))
      | _, _, _, _ => False }

/-- `let geometry::shapes::perimeter w h = ...`, with its contract. -/
def geometry.shapes.perimeter₁₅_fn : RecFun where
  name := ⟨15, "geometry::shapes::perimeter"⟩
  recursive := false
  x := ⟨12, "w"⟩
  rest := [⟨13, "h"⟩]
  body := (.app (.var ⟨10, "geometry::doubled"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨12, "w"⟩) (.var ⟨13, "h"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨10, "geometry::doubled"⟩, geometry.doubled₁₀_fn.clos), (⟨6, "geometry::shapes::side"⟩, geometry.shapes.side₆_fn.clos), (⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)]
  spec := geometry.shapes.perimeter₁₅_spec

/-- The result of `geometry::shapes::perimeter` is an integer. -/
theorem geometry.shapes.perimeter₁₅_gives : geometry.shapes.perimeter₁₅_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [geometry.shapes.perimeter₁₅_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `geometry::shapes::perimeter`. If the proof fails, write one by hand. -/
theorem geometry.shapes.perimeter₁₅_body : geometry.shapes.perimeter₁₅_fn.BodyOk .none [geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn] := by
  intro va0 va1 μ ⟨w₁₂, h₁₃, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [(⟨12, "w"⟩, .int), (⟨13, "h"⟩, .int)] []
    (fun («%result₁₆_v» : Value) (μ' : Store) => ∃ («%result₁₆» : Int), «%result₁₆_v» = .int «%result₁₆» ∧ μ <+: μ' ∧ (isSInt32 «%result₁₆») ∧ («%result₁₆» = (2 * (w₁₂ + h₁₃))))
    [(⟨15, "geometry::shapes::perimeter"⟩, none), (⟨10, "geometry::doubled"⟩, some ⟨1, [], .int⟩), (⟨6, "geometry::shapes::side"⟩, none), (⟨3, "util::clamp"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.add (.var ⟨12, "w"⟩) (.var ⟨13, "h"⟩))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.and (.pre ⟨10, "geometry::doubled"⟩ [(.int (.tmp 0))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨10, "geometry::doubled"⟩ [(.int (.tmp 0))] .init (.int (.tmp 1)) (.tmp 2)) (.post (.tmp 2) [(.int (.tmp 1))]))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl, rfl, geometry.doubled₁₀_gives⟩, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₁₆», hres, hf0, h⟩ => .intro w₁₂ (.intro h₁₃ (.intro «%result₁₆» (⟨hf0, rfl, rfl, hres, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = (w₁₂ + h₁₃)) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ ((geometry.doubled₁₀_spec.pre [(Value.int t0)] (μ)) ∧ (∀ t1 : Int, True → (∀ t2 : Store, (geometry.doubled₁₀_spec.post [(Value.int t0)] (μ) (Value.int t1) (t2)) → (∃ («%result₁₆» : Int), (Value.int t1) = .int «%result₁₆» ∧ μ <+: t2 ∧ (isSInt32 «%result₁₆») ∧ («%result₁₆» = (2 * (w₁₂ + h₁₃))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, geometry.doubled₁₀_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `geometry::shapes::perimeter` meets its contract: every call of `geometry::shapes::perimeter` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.shapes.perimeter₁₅_correct : geometry.shapes.perimeter₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn]) (.cons (.cons (.cons (.cons .nil util.clamp₃_body) geometry.shapes.side₆_body) geometry.doubled₁₀_body) geometry.shapes.perimeter₁₅_body) (by simp)

/-- The contract of `util::inner::helper`. -/
def util.inner.helper₁₈_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₇ : Int), arg0 = .int x₁₇ ∧ (isSInt32 x₁₇)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₁₇ : Int) («%result₁₉» : Int), μ <+: μ' ∧ arg0 = .int x₁₇ ∧ res = .int «%result₁₉» ∧ (isSInt32 «%result₁₉») ∧ («%result₁₉» = x₁₇)
      | _, _, _, _ => False }

/-- `let util::inner::helper x = ...`, with its contract. -/
def util.inner.helper₁₈_fn : RecFun where
  name := ⟨18, "util::inner::helper"⟩
  recursive := false
  x := ⟨17, "x"⟩
  body := (.var ⟨17, "x"⟩)
  ρ := [(⟨15, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₁₅_fn.clos), (⟨10, "geometry::doubled"⟩, geometry.doubled₁₀_fn.clos), (⟨6, "geometry::shapes::side"⟩, geometry.shapes.side₆_fn.clos), (⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)]
  spec := util.inner.helper₁₈_spec

/-- The result of `util::inner::helper` is an integer. -/
theorem util.inner.helper₁₈_gives : util.inner.helper₁₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [util.inner.helper₁₈_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `util::inner::helper`. If the proof fails, write one by hand. -/
theorem util.inner.helper₁₈_body : util.inner.helper₁₈_fn.BodyOk .none [util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn] := by
  intro va μ ⟨x₁₇, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨17, "x"⟩, .int)] []
    (fun («%result₁₉_v» : Value) (μ' : Store) => ∃ («%result₁₉» : Int), «%result₁₉_v» = .int «%result₁₉» ∧ μ <+: μ' ∧ (isSInt32 «%result₁₉») ∧ («%result₁₉» = x₁₇))
    [(⟨18, "util::inner::helper"⟩, none), (⟨15, "geometry::shapes::perimeter"⟩, none), (⟨10, "geometry::doubled"⟩, none), (⟨6, "geometry::shapes::side"⟩, none), (⟨3, "util::clamp"⟩, none)] [] [] true
    (.post .init [(.int (.var ⟨17, "x"⟩))])
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₁₉», hres, hf0, h⟩ => .intro x₁₇ (.intro «%result₁₉» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∃ («%result₁₉» : Int), (Value.int x₁₇) = .int «%result₁₉» ∧ μ <+: μ ∧ (isSInt32 «%result₁₉») ∧ («%result₁₉» = x₁₇)))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `util::inner::helper` meets its contract: every call of `util::inner::helper` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.inner.helper₁₈_correct : util.inner.helper₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn]) (.cons (.cons (.cons (.cons (.cons .nil util.clamp₃_body) geometry.shapes.side₆_body) geometry.doubled₁₀_body) geometry.shapes.perimeter₁₅_body) util.inner.helper₁₈_body) (by simp)

/-- The contract of `util::inner::twice`. -/
def util.inner.twice₂₂_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₂₀ : Int), arg0 = .int x₂₀ ∧ (isSInt32 x₂₀) ∧ ((0 ≤ x₂₀) ∧ (x₂₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₂₀ : Int) («%result₂₃» : Int), μ <+: μ' ∧ arg0 = .int x₂₀ ∧ res = .int «%result₂₃» ∧ (isSInt32 «%result₂₃») ∧ («%result₂₃» = (2 * x₂₀))
      | _, _, _, _ => False }

/-- `let util::inner::twice x = ...`, with its contract. -/
def util.inner.twice₂₂_fn : RecFun where
  name := ⟨22, "util::inner::twice"⟩
  recursive := false
  x := ⟨20, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .mul (.app (.var ⟨18, "util::inner::helper"⟩) (.var ⟨20, "x"⟩)) (.int 2)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨18, "util::inner::helper"⟩, util.inner.helper₁₈_fn.clos), (⟨15, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₁₅_fn.clos), (⟨10, "geometry::doubled"⟩, geometry.doubled₁₀_fn.clos), (⟨6, "geometry::shapes::side"⟩, geometry.shapes.side₆_fn.clos), (⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)]
  spec := util.inner.twice₂₂_spec

/-- The result of `util::inner::twice` is an integer. -/
theorem util.inner.twice₂₂_gives : util.inner.twice₂₂_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [util.inner.twice₂₂_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `util::inner::twice`. If the proof fails, write one by hand. -/
theorem util.inner.twice₂₂_body : util.inner.twice₂₂_fn.BodyOk .none [util.inner.twice₂₂_fn, util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn] := by
  intro va μ ⟨x₂₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨20, "x"⟩, .int)] []
    (fun («%result₂₃_v» : Value) (μ' : Store) => ∃ («%result₂₃» : Int), «%result₂₃_v» = .int «%result₂₃» ∧ μ <+: μ' ∧ (isSInt32 «%result₂₃») ∧ («%result₂₃» = (2 * x₂₀)))
    [(⟨22, "util::inner::twice"⟩, none), (⟨18, "util::inner::helper"⟩, some ⟨1, [], .int⟩), (⟨15, "geometry::shapes::perimeter"⟩, none), (⟨10, "geometry::doubled"⟩, none), (⟨6, "geometry::shapes::side"⟩, none), (⟨3, "util::clamp"⟩, none)] [] [] true
    (.and (.pre ⟨18, "util::inner::helper"⟩ [(.int (.var ⟨20, "x"⟩))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨18, "util::inner::helper"⟩ [(.int (.var ⟨20, "x"⟩))] .init (.int (.tmp 0)) (.tmp 1)) (.forall_ .int (.eq (.tmp 2) (.mul (.tmp 0) (.lit 2))) (.and (.and (.le (.lit (-2147483648)) (.tmp 2)) (.le (.tmp 2) (.lit 2147483647))) (.post (.tmp 1) [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl, rfl, util.inner.helper₁₈_gives⟩, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₂₃», hres, hf0, h⟩ => .intro x₂₀ (.intro «%result₂₃» (⟨hf0, rfl, hres, h⟩)))
  kernel_show (((util.inner.helper₁₈_spec.pre [(Value.int x₂₀)] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (util.inner.helper₁₈_spec.post [(Value.int x₂₀)] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = (t0 * (2 : Int))) → ((((-2147483648 : Int) ≤ t2) ∧ (t2 ≤ (2147483647 : Int))) ∧ (∃ («%result₂₃» : Int), (Value.int t2) = .int «%result₂₃» ∧ μ <+: t1 ∧ (isSInt32 «%result₂₃») ∧ («%result₂₃» = (2 * x₂₀)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, util.inner.helper₁₈_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `util::inner::twice` meets its contract: every call of `util::inner::twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.inner.twice₂₂_correct : util.inner.twice₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.inner.twice₂₂_fn, util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn]) (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₃_body) geometry.shapes.side₆_body) geometry.doubled₁₀_body) geometry.shapes.perimeter₁₅_body) util.inner.helper₁₈_body) util.inner.twice₂₂_body) (by simp)

/-- The contract of `helper`. -/
def helper₂₆_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (x₂₄ : Int), arg0 = .int x₂₄ ∧ (isSInt32 x₂₄) ∧ (x₂₄ ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (x₂₄ : Int) («%result₂₇» : Int), μ <+: μ' ∧ arg0 = .int x₂₄ ∧ res = .int «%result₂₇» ∧ (isSInt32 «%result₂₇») ∧ («%result₂₇» = (x₂₄ + 1))
      | _, _, _, _ => False }

/-- `let helper x = ...`, with its contract. -/
def helper₂₆_fn : RecFun where
  name := ⟨26, "helper"⟩
  recursive := false
  x := ⟨24, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨24, "x"⟩) (.int 1)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨22, "util::inner::twice"⟩, util.inner.twice₂₂_fn.clos), (⟨18, "util::inner::helper"⟩, util.inner.helper₁₈_fn.clos), (⟨15, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₁₅_fn.clos), (⟨10, "geometry::doubled"⟩, geometry.doubled₁₀_fn.clos), (⟨6, "geometry::shapes::side"⟩, geometry.shapes.side₆_fn.clos), (⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)]
  spec := helper₂₆_spec

/-- The result of `helper` is an integer. -/
theorem helper₂₆_gives : helper₂₆_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [helper₂₆_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `helper`. If the proof fails, write one by hand. -/
theorem helper₂₆_body : helper₂₆_fn.BodyOk .none [helper₂₆_fn, util.inner.twice₂₂_fn, util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn] := by
  intro va μ ⟨x₂₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [(⟨24, "x"⟩, .int)] []
    (fun («%result₂₇_v» : Value) (μ' : Store) => ∃ («%result₂₇» : Int), «%result₂₇_v» = .int «%result₂₇» ∧ μ <+: μ' ∧ (isSInt32 «%result₂₇») ∧ («%result₂₇» = (x₂₄ + 1)))
    [(⟨26, "helper"⟩, none), (⟨22, "util::inner::twice"⟩, none), (⟨18, "util::inner::helper"⟩, none), (⟨15, "geometry::shapes::perimeter"⟩, none), (⟨10, "geometry::doubled"⟩, none), (⟨6, "geometry::shapes::side"⟩, none), (⟨3, "util::clamp"⟩, none)] [] [] true
    (.forall_ .int (.eq (.tmp 0) (.add (.var ⟨24, "x"⟩) (.lit 1))) (.and (.and (.le (.lit (-2147483648)) (.tmp 0)) (.le (.tmp 0) (.lit 2147483647))) (.post .init [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) trivial
    (fun _ _ ⟨«%result₂₇», hres, hf0, h⟩ => .intro x₂₄ (.intro «%result₂₇» (⟨hf0, rfl, hres, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₂₄ + (1 : Int))) → ((((-2147483648 : Int) ≤ t0) ∧ (t0 ≤ (2147483647 : Int))) ∧ (∃ («%result₂₇» : Int), (Value.int t0) = .int «%result₂₇» ∧ μ <+: μ ∧ (isSInt32 «%result₂₇») ∧ («%result₂₇» = (x₂₄ + 1))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true] at hpre ⊢
  all_goals split_omega

/-- `helper` meets its contract: every call of `helper` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem helper₂₆_correct : helper₂₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [helper₂₆_fn, util.inner.twice₂₂_fn, util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₃_body) geometry.shapes.side₆_body) geometry.doubled₁₀_body) geometry.shapes.perimeter₁₅_body) util.inner.helper₁₈_body) util.inner.twice₂₂_body) helper₂₆_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (geometry::shapes::side 12) in (let p = ((geometry::shapes::perimeter 3) 4) in (let s = (geometry::doubled a) in (let %r = ((((util::clamp (let %r = ((let %r = (a + p) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) 0) 100) + (util::inner::twice (helper 1))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [helper₂₆_fn, util.inner.twice₂₂_fn, util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn] (.letin ⟨28, "a"⟩ (.app (.var ⟨6, "geometry::shapes::side"⟩) (.int 12)) (.letin ⟨29, "p"⟩ (.app (.app (.var ⟨15, "geometry::shapes::perimeter"⟩) (.int 3)) (.int 4)) (.letin ⟨30, "s"⟩ (.app (.var ⟨10, "geometry::doubled"⟩) (.var ⟨28, "a"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.app (.app (.var ⟨3, "util::clamp"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨28, "a"⟩) (.var ⟨29, "p"⟩)) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨30, "s"⟩)) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.int 0)) (.int 100)) (.app (.var ⟨22, "util::inner::twice"⟩) (.app (.var ⟨26, "helper"⟩) (.int 1)))) (.letin ⟨33, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))) (fun _ _ => True) [(⟨26, "helper"⟩, helper₂₆_fn.clos), (⟨22, "util::inner::twice"⟩, util.inner.twice₂₂_fn.clos), (⟨18, "util::inner::helper"⟩, util.inner.helper₁₈_fn.clos), (⟨15, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₁₅_fn.clos), (⟨10, "geometry::doubled"⟩, geometry.doubled₁₀_fn.clos), (⟨6, "geometry::shapes::side"⟩, geometry.shapes.side₆_fn.clos), (⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)] μ := by
  apply Vc.vc_body_unit [] [] (fun _ => True) [(⟨26, "helper"⟩, some ⟨1, [], .int⟩), (⟨22, "util::inner::twice"⟩, some ⟨1, [], .int⟩), (⟨18, "util::inner::helper"⟩, none), (⟨15, "geometry::shapes::perimeter"⟩, some ⟨2, [], .int⟩), (⟨10, "geometry::doubled"⟩, some ⟨1, [], .int⟩), (⟨6, "geometry::shapes::side"⟩, some ⟨1, [], .int⟩), (⟨3, "util::clamp"⟩, some ⟨3, [], .int⟩)] [] []
    (.and (.pre ⟨6, "geometry::shapes::side"⟩ [(.int (.lit 12))] .init) (.forall_ .int .tt (.forall_ .store (.postOf ⟨6, "geometry::shapes::side"⟩ [(.int (.lit 12))] .init (.int (.tmp 0)) (.tmp 1)) (.forall_ .int (.eq (.tmp 2) (.tmp 0)) (.and (.pre ⟨15, "geometry::shapes::perimeter"⟩ [(.int (.lit 3)), (.int (.lit 4))] (.tmp 1)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨15, "geometry::shapes::perimeter"⟩ [(.int (.lit 3)), (.int (.lit 4))] (.tmp 1) (.int (.tmp 3)) (.tmp 4)) (.forall_ .int (.eq (.tmp 5) (.tmp 3)) (.and (.pre ⟨10, "geometry::doubled"⟩ [(.int (.tmp 2))] (.tmp 4)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨10, "geometry::doubled"⟩ [(.int (.tmp 2))] (.tmp 4) (.int (.tmp 6)) (.tmp 7)) (.forall_ .int (.eq (.tmp 8) (.tmp 6)) (.forall_ .int (.eq (.tmp 9) (.add (.tmp 2) (.tmp 5))) (.and (.and (.le (.lit (-2147483648)) (.tmp 9)) (.le (.tmp 9) (.lit 2147483647))) (.forall_ .int (.eq (.tmp 10) (.add (.tmp 9) (.tmp 8))) (.and (.and (.le (.lit (-2147483648)) (.tmp 10)) (.le (.tmp 10) (.lit 2147483647))) (.and (.pre ⟨3, "util::clamp"⟩ [(.int (.tmp 10)), (.int (.lit 0)), (.int (.lit 100))] (.tmp 7)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨3, "util::clamp"⟩ [(.int (.tmp 10)), (.int (.lit 0)), (.int (.lit 100))] (.tmp 7) (.int (.tmp 11)) (.tmp 12)) (.and (.pre ⟨26, "helper"⟩ [(.int (.lit 1))] (.tmp 12)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨26, "helper"⟩ [(.int (.lit 1))] (.tmp 12) (.int (.tmp 13)) (.tmp 14)) (.and (.pre ⟨22, "util::inner::twice"⟩ [(.int (.tmp 13))] (.tmp 14)) (.forall_ .int .tt (.forall_ .store (.postOf ⟨22, "util::inner::twice"⟩ [(.int (.tmp 13))] (.tmp 14) (.int (.tmp 15)) (.tmp 16)) (.forall_ .int (.eq (.tmp 17) (.add (.tmp 11) (.tmp 15))) (.and (.and (.le (.lit (-2147483648)) (.tmp 17)) (.le (.tmp 17) (.lit 2147483647))) (.post (.tmp 16) []))))))))))))))))))))))))))))
    (by decide +kernel) rfl rfl (by exact ⟨rfl, ⟨rfl, rfl, rfl, helper₂₆_gives⟩, rfl, ⟨rfl, rfl, rfl, util.inner.twice₂₂_gives⟩, rfl, trivial, rfl, ⟨rfl, rfl, rfl, geometry.shapes.perimeter₁₅_gives⟩, rfl, ⟨rfl, rfl, rfl, geometry.doubled₁₀_gives⟩, rfl, ⟨rfl, rfl, rfl, geometry.shapes.side₆_gives⟩, rfl, ⟨rfl, rfl, rfl, util.clamp₃_gives⟩, trivial⟩) trivial (fun _ _ _ => trivial)
  kernel_show ((geometry.shapes.side₆_spec.pre [(Value.int (12 : Int))] (μ)) ∧ (∀ t0 : Int, True → (∀ t1 : Store, (geometry.shapes.side₆_spec.post [(Value.int (12 : Int))] (μ) (Value.int t0) (t1)) → (∀ t2 : Int, (t2 = t0) → ((geometry.shapes.perimeter₁₅_spec.pre [(Value.int (3 : Int)), (Value.int (4 : Int))] (t1)) ∧ (∀ t3 : Int, True → (∀ t4 : Store, (geometry.shapes.perimeter₁₅_spec.post [(Value.int (3 : Int)), (Value.int (4 : Int))] (t1) (Value.int t3) (t4)) → (∀ t5 : Int, (t5 = t3) → ((geometry.doubled₁₀_spec.pre [(Value.int t2)] (t4)) ∧ (∀ t6 : Int, True → (∀ t7 : Store, (geometry.doubled₁₀_spec.post [(Value.int t2)] (t4) (Value.int t6) (t7)) → (∀ t8 : Int, (t8 = t6) → (∀ t9 : Int, (t9 = (t2 + t5)) → ((((-2147483648 : Int) ≤ t9) ∧ (t9 ≤ (2147483647 : Int))) ∧ (∀ t10 : Int, (t10 = (t9 + t8)) → ((((-2147483648 : Int) ≤ t10) ∧ (t10 ≤ (2147483647 : Int))) ∧ ((util.clamp₃_spec.pre [(Value.int t10), (Value.int (0 : Int)), (Value.int (100 : Int))] (t7)) ∧ (∀ t11 : Int, True → (∀ t12 : Store, (util.clamp₃_spec.post [(Value.int t10), (Value.int (0 : Int)), (Value.int (100 : Int))] (t7) (Value.int t11) (t12)) → ((helper₂₆_spec.pre [(Value.int (1 : Int))] (t12)) ∧ (∀ t13 : Int, True → (∀ t14 : Store, (helper₂₆_spec.post [(Value.int (1 : Int))] (t12) (Value.int t13) (t14)) → ((util.inner.twice₂₂_spec.pre [(Value.int t13)] (t14)) ∧ (∀ t15 : Int, True → (∀ t16 : Store, (util.inner.twice₂₂_spec.post [(Value.int t13)] (t14) (Value.int t15) (t16)) → (∀ t17 : Int, (t17 = (t11 + t15)) → ((((-2147483648 : Int) ≤ t17) ∧ (t17 ≤ (2147483647 : Int))) ∧ True)))))))))))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat, helper₂₆_spec, util.inner.twice₂₂_spec, geometry.shapes.perimeter₁₅_spec, geometry.doubled₁₀_spec, geometry.shapes.side₆_spec, util.clamp₃_spec, Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true]
  all_goals split_omega

/-- The top-level expression `(let a = (geometry::shapes::side 12) in (let p = ((geometry::shapes::perimeter 3) 4) in (let s = (geometry::doubled a) in (let %r = ((((util::clamp (let %r = ((let %r = (a + p) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) 0) 100) + (util::inner::twice (helper 1))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨28, "a"⟩ (.app (.var ⟨6, "geometry::shapes::side"⟩) (.int 12)) (.letin ⟨29, "p"⟩ (.app (.app (.var ⟨15, "geometry::shapes::perimeter"⟩) (.int 3)) (.int 4)) (.letin ⟨30, "s"⟩ (.app (.var ⟨10, "geometry::doubled"⟩) (.var ⟨28, "a"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.app (.app (.var ⟨3, "util::clamp"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨28, "a"⟩) (.var ⟨29, "p"⟩)) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨30, "s"⟩)) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.int 0)) (.int 100)) (.app (.var ⟨22, "util::inner::twice"⟩) (.app (.var ⟨26, "helper"⟩) (.int 1)))) (.letin ⟨33, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))) (fun _ _ => True) [(⟨26, "helper"⟩, helper₂₆_fn.clos), (⟨22, "util::inner::twice"⟩, util.inner.twice₂₂_fn.clos), (⟨18, "util::inner::helper"⟩, util.inner.helper₁₈_fn.clos), (⟨15, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₁₅_fn.clos), (⟨10, "geometry::doubled"⟩, geometry.doubled₁₀_fn.clos), (⟨6, "geometry::shapes::side"⟩, geometry.shapes.side₆_fn.clos), (⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [helper₂₆_fn, util.inner.twice₂₂_fn, util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₃_body) geometry.shapes.side₆_body) geometry.doubled₁₀_body) geometry.shapes.perimeter₁₅_body) util.inner.helper₁₈_body) util.inner.twice₂₂_body) helper₂₆_body) (top1_wp μ)
