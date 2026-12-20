import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let util::clamp x lo hi = ...`, with its contract. -/
def util.clamp₃_fn : RecFun where
  name := ⟨3, "util::clamp"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "lo"⟩, ⟨2, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.var ⟨1, "lo"⟩) (.ite (.binop .gt (.var ⟨0, "x"⟩) (.var ⟨2, "hi"⟩)) (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂) ∧ (lo₁ ≤ hi₂)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₀ : Int) (lo₁ : Int) (hi₂ : Int) («%result₄» : Int), arg0 = .int x₀ ∧ arg1 = .int lo₁ ∧ arg2 = .int hi₂ ∧ res = .int «%result₄» ∧ (isSInt32 «%result₄») ∧ ((lo₁ ≤ «%result₄») ∧ («%result₄» ≤ hi₂))
      | _, _, _, _ => False }

/-- The proof obligation of `util::clamp`. If the proof fails, write one by hand. -/
theorem util.clamp₃_body : util.clamp₃_fn.BodyOk .none [util.clamp₃_fn] := by
  intro va0 va1 va2 μ ⟨x₀, lo₁, hi₂, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  apply Vc.vc_body [⟨0, "x"⟩, ⟨1, "lo"⟩, ⟨2, "hi"⟩] [] []
    (fun «%result₄» : Int => (isSInt32 «%result₄») ∧ ((lo₁ ≤ «%result₄») ∧ («%result₄» ≤ hi₂)))
    [(⟨3, "util::clamp"⟩, none)] [none] []
    (.allTmp (.imp (.not (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩))) (.and (.imp (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩)) (.eq (.tmp 0) (.var ⟨2, "hi"⟩))) (.imp (.not (.lt (.var ⟨2, "hi"⟩) (.var ⟨0, "x"⟩))) (.eq (.tmp 0) (.var ⟨0, "x"⟩))))) (.allTmp (.and (.imp (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩)) (.eq (.tmp 1) (.var ⟨1, "lo"⟩))) (.imp (.not (.lt (.var ⟨0, "x"⟩) (.var ⟨1, "lo"⟩))) (.eq (.tmp 1) (.tmp 0)))) (.app 0 [(.int (.tmp 1))])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial⟩) trivial
    (fun r _ h => .intro x₀ (.intro lo₁ (.intro hi₂ (.intro r (⟨rfl, rfl, rfl, rfl, h⟩)))))
  kernel_show ((∀ t0 : Int, ((¬ (x₀ < lo₁)) → (((hi₂ < x₀) → (t0 = hi₂)) ∧ ((¬ (hi₂ < x₀)) → (t0 = x₀)))) → (∀ t1 : Int, (((x₀ < lo₁) → (t1 = lo₁)) ∧ ((¬ (x₀ < lo₁)) → (t1 = t0))) → ((isSInt32 t1) ∧ ((lo₁ ≤ t1) ∧ (t1 ≤ hi₂))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `util::clamp` meets its contract: every call of `util::clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.clamp₃_correct : util.clamp₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.clamp₃_fn]) (.cons .nil util.clamp₃_body) (by simp)

/-- `let geometry::shapes::side x = ...`, with its contract. -/
def geometry.shapes.side₆_fn : RecFun where
  name := ⟨6, "geometry::shapes::side"⟩
  recursive := false
  x := ⟨5, "x"⟩
  body := (.app (.app (.app (.var ⟨3, "util::clamp"⟩) (.var ⟨5, "x"⟩)) (.int 0)) (.int 1000))
  ρ := [(⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₅ : Int), arg0 = .int x₅ ∧ (isSInt32 x₅)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₅ : Int) («%result₇» : Int), arg0 = .int x₅ ∧ res = .int «%result₇» ∧ (isSInt32 «%result₇») ∧ ((0 ≤ «%result₇») ∧ («%result₇» ≤ 1000))
      | _, _, _, _ => False }

/-- The contract of `util::clamp` on integers and lists, for the calls in the proofs by `vc`. -/
def util.clamp₃_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₀, .int lo₁, .int hi₂] => (isSInt32 x₀) ∧ (isSInt32 lo₁) ∧ (isSInt32 hi₂) ∧ (lo₁ ≤ hi₂)
    | _ => False
  post := fun
    | [.int x₀, .int lo₁, .int hi₂, .int «%result₄»] => (isSInt32 «%result₄») ∧ ((lo₁ ≤ «%result₄») ∧ («%result₄» ≤ hi₂))
    | _ => False

/-- `util.clamp₃_ispec` says what the contract of `util::clamp` says. -/
theorem util.clamp₃_link : util.clamp₃_ispec.Link util.clamp₃_fn.spec := by
  constructor
  · intro vs _ h
    simp only [util.clamp₃_ispec] at h
    split at h
    · exact ⟨_, _, _, rfl, rfl, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [util.clamp₃_ispec] at hp
    split at hp
    · obtain ⟨_, _, _, r, h0, h1, h2, hv, h⟩ := h
      cases h0
      cases h1
      cases h2
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `geometry::shapes::side`. If the proof fails, write one by hand. -/
theorem geometry.shapes.side₆_body : geometry.shapes.side₆_fn.BodyOk .none [geometry.shapes.side₆_fn, util.clamp₃_fn] := by
  intro va μ ⟨x₅, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨5, "x"⟩] [] []
    (fun «%result₇» : Int => (isSInt32 «%result₇») ∧ ((0 ≤ «%result₇») ∧ («%result₇» ≤ 1000)))
    [(⟨6, "geometry::shapes::side"⟩, none), (⟨3, "util::clamp"⟩, some 3)] [none, some util.clamp₃_ispec] []
    (.and (.app 3 [(.int (.var ⟨5, "x"⟩)), (.int (.lit 0)), (.int (.lit 1000))]) (.allTmp (.app 4 [(.int (.var ⟨5, "x"⟩)), (.int (.lit 0)), (.int (.lit 1000)), (.int (.tmp 0))]) (.app 0 [(.int (.tmp 0))])))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨trivial, util.clamp₃_link, trivial⟩) trivial
    (fun r _ h => .intro x₅ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((((isSInt32 x₅) ∧ (isSInt32 (0 : Int)) ∧ (isSInt32 (1000 : Int)) ∧ ((0 : Int) ≤ (1000 : Int))) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ (((0 : Int) ≤ t0) ∧ (t0 ≤ (1000 : Int)))) → ((isSInt32 t0) ∧ ((0 ≤ t0) ∧ (t0 ≤ 1000))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `geometry::shapes::side` meets its contract: every call of `geometry::shapes::side` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.shapes.side₆_correct : geometry.shapes.side₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.shapes.side₆_fn, util.clamp₃_fn]) (.cons (.cons .nil util.clamp₃_body) geometry.shapes.side₆_body) (by simp)

/-- `let geometry::doubled x = ...`, with its contract. -/
def geometry.doubled₁₀_fn : RecFun where
  name := ⟨10, "geometry::doubled"⟩
  recursive := false
  x := ⟨8, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .mul (.var ⟨8, "x"⟩) (.int 2)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨6, "geometry::shapes::side"⟩, geometry.shapes.side₆_fn.clos), (⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₈ : Int), arg0 = .int x₈ ∧ (isSInt32 x₈) ∧ ((0 ≤ x₈) ∧ (x₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₈ : Int) («%result₁₁» : Int), arg0 = .int x₈ ∧ res = .int «%result₁₁» ∧ (isSInt32 «%result₁₁») ∧ («%result₁₁» = (2 * x₈))
      | _, _, _, _ => False }

/-- The proof obligation of `geometry::doubled`. If the proof fails, write one by hand. -/
theorem geometry.doubled₁₀_body : geometry.doubled₁₀_fn.BodyOk .none [geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn] := by
  intro va μ ⟨x₈, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨8, "x"⟩] [] []
    (fun «%result₁₁» : Int => (isSInt32 «%result₁₁») ∧ («%result₁₁» = (2 * x₈)))
    [(⟨10, "geometry::doubled"⟩, none), (⟨6, "geometry::shapes::side"⟩, none), (⟨3, "util::clamp"⟩, none)] [none, none, none] []
    (.allTmp (.eq (.tmp 0) (.mul (.var ⟨8, "x"⟩) (.lit 2))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₈ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₈ * (2 : Int))) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ ((isSInt32 t0) ∧ (t0 = (2 * x₈)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `geometry::doubled` meets its contract: every call of `geometry::doubled` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.doubled₁₀_correct : geometry.doubled₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn]) (.cons (.cons (.cons .nil util.clamp₃_body) geometry.shapes.side₆_body) geometry.doubled₁₀_body) (by simp)

/-- `let geometry::shapes::perimeter w h = ...`, with its contract. -/
def geometry.shapes.perimeter₁₅_fn : RecFun where
  name := ⟨15, "geometry::shapes::perimeter"⟩
  recursive := false
  x := ⟨12, "w"⟩
  rest := [⟨13, "h"⟩]
  body := (.app (.var ⟨10, "geometry::doubled"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨12, "w"⟩) (.var ⟨13, "h"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))
  ρ := [(⟨10, "geometry::doubled"⟩, geometry.doubled₁₀_fn.clos), (⟨6, "geometry::shapes::side"⟩, geometry.shapes.side₆_fn.clos), (⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (w₁₂ : Int) (h₁₃ : Int), arg0 = .int w₁₂ ∧ arg1 = .int h₁₃ ∧ (isSInt32 w₁₂) ∧ (isSInt32 h₁₃) ∧ ((((0 ≤ w₁₂) ∧ (w₁₂ ≤ 100)) ∧ (0 ≤ h₁₃)) ∧ (h₁₃ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (w₁₂ : Int) (h₁₃ : Int) («%result₁₆» : Int), arg0 = .int w₁₂ ∧ arg1 = .int h₁₃ ∧ res = .int «%result₁₆» ∧ (isSInt32 «%result₁₆») ∧ («%result₁₆» = (2 * (w₁₂ + h₁₃)))
      | _, _, _, _ => False }

/-- The contract of `geometry::doubled` on integers and lists, for the calls in the proofs by `vc`. -/
def geometry.doubled₁₀_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₈] => (isSInt32 x₈) ∧ ((0 ≤ x₈) ∧ (x₈ ≤ 1000))
    | _ => False
  post := fun
    | [.int x₈, .int «%result₁₁»] => (isSInt32 «%result₁₁») ∧ («%result₁₁» = (2 * x₈))
    | _ => False

/-- `geometry.doubled₁₀_ispec` says what the contract of `geometry::doubled` says. -/
theorem geometry.doubled₁₀_link : geometry.doubled₁₀_ispec.Link geometry.doubled₁₀_fn.spec := by
  constructor
  · intro vs _ h
    simp only [geometry.doubled₁₀_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [geometry.doubled₁₀_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `geometry::shapes::perimeter`. If the proof fails, write one by hand. -/
theorem geometry.shapes.perimeter₁₅_body : geometry.shapes.perimeter₁₅_fn.BodyOk .none [geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn] := by
  intro va0 va1 μ ⟨w₁₂, h₁₃, hva0, hva1, hpre⟩
  subst hva0 hva1
  apply Vc.vc_body [⟨12, "w"⟩, ⟨13, "h"⟩] [] []
    (fun «%result₁₆» : Int => (isSInt32 «%result₁₆») ∧ («%result₁₆» = (2 * (w₁₂ + h₁₃))))
    [(⟨15, "geometry::shapes::perimeter"⟩, none), (⟨10, "geometry::doubled"⟩, some 1), (⟨6, "geometry::shapes::side"⟩, none), (⟨3, "util::clamp"⟩, none)] [none, some geometry.doubled₁₀_ispec, none, none] []
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨12, "w"⟩) (.var ⟨13, "h"⟩))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.and (.app 3 [(.int (.tmp 0))]) (.allTmp (.app 4 [(.int (.tmp 0)), (.int (.tmp 2))]) (.app 0 [(.int (.tmp 2))]))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, geometry.doubled₁₀_link, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro w₁₂ (.intro h₁₃ (.intro r (⟨rfl, rfl, rfl, h⟩))))
  kernel_show ((∀ t0 : Int, (t0 = (w₁₂ + h₁₃)) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ (((isSInt32 t0) ∧ ((0 ≤ t0) ∧ (t0 ≤ 1000))) ∧ (∀ t2 : Int, ((isSInt32 t2) ∧ (t2 = (2 * t0))) → ((isSInt32 t2) ∧ (t2 = (2 * (w₁₂ + h₁₃))))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `geometry::shapes::perimeter` meets its contract: every call of `geometry::shapes::perimeter` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.shapes.perimeter₁₅_correct : geometry.shapes.perimeter₁₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn]) (.cons (.cons (.cons (.cons .nil util.clamp₃_body) geometry.shapes.side₆_body) geometry.doubled₁₀_body) geometry.shapes.perimeter₁₅_body) (by simp)

/-- `let util::inner::helper x = ...`, with its contract. -/
def util.inner.helper₁₈_fn : RecFun where
  name := ⟨18, "util::inner::helper"⟩
  recursive := false
  x := ⟨17, "x"⟩
  body := (.var ⟨17, "x"⟩)
  ρ := [(⟨15, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₁₅_fn.clos), (⟨10, "geometry::doubled"⟩, geometry.doubled₁₀_fn.clos), (⟨6, "geometry::shapes::side"⟩, geometry.shapes.side₆_fn.clos), (⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₇ : Int), arg0 = .int x₁₇ ∧ (isSInt32 x₁₇)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₇ : Int) («%result₁₉» : Int), arg0 = .int x₁₇ ∧ res = .int «%result₁₉» ∧ (isSInt32 «%result₁₉») ∧ («%result₁₉» = x₁₇)
      | _, _, _, _ => False }

/-- The proof obligation of `util::inner::helper`. If the proof fails, write one by hand. -/
theorem util.inner.helper₁₈_body : util.inner.helper₁₈_fn.BodyOk .none [util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn] := by
  intro va μ ⟨x₁₇, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨17, "x"⟩] [] []
    (fun «%result₁₉» : Int => (isSInt32 «%result₁₉») ∧ («%result₁₉» = x₁₇))
    [(⟨18, "util::inner::helper"⟩, none), (⟨15, "geometry::shapes::perimeter"⟩, none), (⟨10, "geometry::doubled"⟩, none), (⟨6, "geometry::shapes::side"⟩, none), (⟨3, "util::clamp"⟩, none)] [none, none, none, none, none] []
    (.app 0 [(.int (.var ⟨17, "x"⟩))])
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₁₇ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (((isSInt32 x₁₇) ∧ (x₁₇ = x₁₇)))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `util::inner::helper` meets its contract: every call of `util::inner::helper` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.inner.helper₁₈_correct : util.inner.helper₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn]) (.cons (.cons (.cons (.cons (.cons .nil util.clamp₃_body) geometry.shapes.side₆_body) geometry.doubled₁₀_body) geometry.shapes.perimeter₁₅_body) util.inner.helper₁₈_body) (by simp)

/-- `let util::inner::twice x = ...`, with its contract. -/
def util.inner.twice₂₂_fn : RecFun where
  name := ⟨22, "util::inner::twice"⟩
  recursive := false
  x := ⟨20, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .mul (.app (.var ⟨18, "util::inner::helper"⟩) (.var ⟨20, "x"⟩)) (.int 2)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨18, "util::inner::helper"⟩, util.inner.helper₁₈_fn.clos), (⟨15, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₁₅_fn.clos), (⟨10, "geometry::doubled"⟩, geometry.doubled₁₀_fn.clos), (⟨6, "geometry::shapes::side"⟩, geometry.shapes.side₆_fn.clos), (⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₂₀ : Int), arg0 = .int x₂₀ ∧ (isSInt32 x₂₀) ∧ ((0 ≤ x₂₀) ∧ (x₂₀ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₂₀ : Int) («%result₂₃» : Int), arg0 = .int x₂₀ ∧ res = .int «%result₂₃» ∧ (isSInt32 «%result₂₃») ∧ («%result₂₃» = (2 * x₂₀))
      | _, _, _, _ => False }

/-- The contract of `util::inner::helper` on integers and lists, for the calls in the proofs by `vc`. -/
def util.inner.helper₁₈_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₁₇] => (isSInt32 x₁₇)
    | _ => False
  post := fun
    | [.int x₁₇, .int «%result₁₉»] => (isSInt32 «%result₁₉») ∧ («%result₁₉» = x₁₇)
    | _ => False

/-- `util.inner.helper₁₈_ispec` says what the contract of `util::inner::helper` says. -/
theorem util.inner.helper₁₈_link : util.inner.helper₁₈_ispec.Link util.inner.helper₁₈_fn.spec := by
  constructor
  · intro vs _ h
    simp only [util.inner.helper₁₈_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [util.inner.helper₁₈_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of `util::inner::twice`. If the proof fails, write one by hand. -/
theorem util.inner.twice₂₂_body : util.inner.twice₂₂_fn.BodyOk .none [util.inner.twice₂₂_fn, util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn] := by
  intro va μ ⟨x₂₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨20, "x"⟩] [] []
    (fun «%result₂₃» : Int => (isSInt32 «%result₂₃») ∧ («%result₂₃» = (2 * x₂₀)))
    [(⟨22, "util::inner::twice"⟩, none), (⟨18, "util::inner::helper"⟩, some 1), (⟨15, "geometry::shapes::perimeter"⟩, none), (⟨10, "geometry::doubled"⟩, none), (⟨6, "geometry::shapes::side"⟩, none), (⟨3, "util::clamp"⟩, none)] [none, some util.inner.helper₁₈_ispec, none, none, none, none] []
    (.and (.app 3 [(.int (.var ⟨20, "x"⟩))]) (.allTmp (.app 4 [(.int (.var ⟨20, "x"⟩)), (.int (.tmp 0))]) (.allTmp (.eq (.tmp 1) (.mul (.tmp 0) (.lit 2))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 1)) (.iff (.not (.eq (.tmp 2) (.lit 0))) (.le (.tmp 1) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 1))) (.iff (.not (.eq (.tmp 2) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 2) (.lit 0))) (.app 0 [(.int (.tmp 1))]))))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, util.inner.helper₁₈_link, trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₂₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((((isSInt32 x₂₀)) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ (t0 = x₂₀)) → (∀ t1 : Int, (t1 = (t0 * (2 : Int))) → (∀ t2 : Int, ((((-2147483648 : Int) ≤ t1) → ((¬ (t2 = (0 : Int))) ↔ (t1 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t1)) → ((¬ (t2 = (0 : Int))) ↔ False))) → ((¬ (t2 = (0 : Int))) ∧ ((isSInt32 t1) ∧ (t1 = (2 * x₂₀)))))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `util::inner::twice` meets its contract: every call of `util::inner::twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.inner.twice₂₂_correct : util.inner.twice₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.inner.twice₂₂_fn, util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn]) (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₃_body) geometry.shapes.side₆_body) geometry.doubled₁₀_body) geometry.shapes.perimeter₁₅_body) util.inner.helper₁₈_body) util.inner.twice₂₂_body) (by simp)

/-- `let helper x = ...`, with its contract. -/
def helper₂₆_fn : RecFun where
  name := ⟨26, "helper"⟩
  recursive := false
  x := ⟨24, "x"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨24, "x"⟩) (.int 1)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := [(⟨22, "util::inner::twice"⟩, util.inner.twice₂₂_fn.clos), (⟨18, "util::inner::helper"⟩, util.inner.helper₁₈_fn.clos), (⟨15, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₁₅_fn.clos), (⟨10, "geometry::doubled"⟩, geometry.doubled₁₀_fn.clos), (⟨6, "geometry::shapes::side"⟩, geometry.shapes.side₆_fn.clos), (⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₂₄ : Int), arg0 = .int x₂₄ ∧ (isSInt32 x₂₄) ∧ (x₂₄ ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₂₄ : Int) («%result₂₇» : Int), arg0 = .int x₂₄ ∧ res = .int «%result₂₇» ∧ (isSInt32 «%result₂₇») ∧ («%result₂₇» = (x₂₄ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `helper`. If the proof fails, write one by hand. -/
theorem helper₂₆_body : helper₂₆_fn.BodyOk .none [helper₂₆_fn, util.inner.twice₂₂_fn, util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn] := by
  intro va μ ⟨x₂₄, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨24, "x"⟩] [] []
    (fun «%result₂₇» : Int => (isSInt32 «%result₂₇») ∧ («%result₂₇» = (x₂₄ + 1)))
    [(⟨26, "helper"⟩, none), (⟨22, "util::inner::twice"⟩, none), (⟨18, "util::inner::helper"⟩, none), (⟨15, "geometry::shapes::perimeter"⟩, none), (⟨10, "geometry::doubled"⟩, none), (⟨6, "geometry::shapes::side"⟩, none), (⟨3, "util::clamp"⟩, none)] [none, none, none, none, none, none, none] []
    (.allTmp (.eq (.tmp 0) (.add (.var ⟨24, "x"⟩) (.lit 1))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 1) (.lit 0))) (.app 0 [(.int (.tmp 0))]))))
    (by decide +kernel) rfl rfl rfl (by exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩) (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) trivial
    (fun r _ h => .intro x₂₄ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show ((∀ t0 : Int, (t0 = (x₂₄ + (1 : Int))) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → ((¬ (t1 = (0 : Int))) ∧ ((isSInt32 t0) ∧ (t0 = (x₂₄ + 1)))))))
  all_goals try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat] at hpre ⊢
  all_goals split_omega

/-- `helper` meets its contract: every call of `helper` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem helper₂₆_correct : helper₂₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [helper₂₆_fn, util.inner.twice₂₂_fn, util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₃_body) geometry.shapes.side₆_body) geometry.doubled₁₀_body) geometry.shapes.perimeter₁₅_body) util.inner.helper₁₈_body) util.inner.twice₂₂_body) helper₂₆_body) (by simp)

/-- The contract of `helper` on integers and lists, for the calls in the proofs by `vc`. -/
def helper₂₆_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₂₄] => (isSInt32 x₂₄) ∧ (x₂₄ ≤ 100)
    | _ => False
  post := fun
    | [.int x₂₄, .int «%result₂₇»] => (isSInt32 «%result₂₇») ∧ («%result₂₇» = (x₂₄ + 1))
    | _ => False

/-- `helper₂₆_ispec` says what the contract of `helper` says. -/
theorem helper₂₆_link : helper₂₆_ispec.Link helper₂₆_fn.spec := by
  constructor
  · intro vs _ h
    simp only [helper₂₆_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [helper₂₆_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `util::inner::twice` on integers and lists, for the calls in the proofs by `vc`. -/
def util.inner.twice₂₂_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₂₀] => (isSInt32 x₂₀) ∧ ((0 ≤ x₂₀) ∧ (x₂₀ ≤ 1000))
    | _ => False
  post := fun
    | [.int x₂₀, .int «%result₂₃»] => (isSInt32 «%result₂₃») ∧ («%result₂₃» = (2 * x₂₀))
    | _ => False

/-- `util.inner.twice₂₂_ispec` says what the contract of `util::inner::twice` says. -/
theorem util.inner.twice₂₂_link : util.inner.twice₂₂_ispec.Link util.inner.twice₂₂_fn.spec := by
  constructor
  · intro vs _ h
    simp only [util.inner.twice₂₂_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [util.inner.twice₂₂_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `geometry::shapes::perimeter` on integers and lists, for the calls in the proofs by `vc`. -/
def geometry.shapes.perimeter₁₅_ispec : Vc.IntSpec where
  pre := fun
    | [.int w₁₂, .int h₁₃] => (isSInt32 w₁₂) ∧ (isSInt32 h₁₃) ∧ ((((0 ≤ w₁₂) ∧ (w₁₂ ≤ 100)) ∧ (0 ≤ h₁₃)) ∧ (h₁₃ ≤ 100))
    | _ => False
  post := fun
    | [.int w₁₂, .int h₁₃, .int «%result₁₆»] => (isSInt32 «%result₁₆») ∧ («%result₁₆» = (2 * (w₁₂ + h₁₃)))
    | _ => False

/-- `geometry.shapes.perimeter₁₅_ispec` says what the contract of `geometry::shapes::perimeter` says. -/
theorem geometry.shapes.perimeter₁₅_link : geometry.shapes.perimeter₁₅_ispec.Link geometry.shapes.perimeter₁₅_fn.spec := by
  constructor
  · intro vs _ h
    simp only [geometry.shapes.perimeter₁₅_ispec] at h
    split at h
    · exact ⟨_, _, rfl, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [geometry.shapes.perimeter₁₅_ispec] at hp
    split at hp
    · obtain ⟨_, _, r, h0, h1, hv, h⟩ := h
      cases h0
      cases h1
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The contract of `geometry::shapes::side` on integers and lists, for the calls in the proofs by `vc`. -/
def geometry.shapes.side₆_ispec : Vc.IntSpec where
  pre := fun
    | [.int x₅] => (isSInt32 x₅)
    | _ => False
  post := fun
    | [.int x₅, .int «%result₇»] => (isSInt32 «%result₇») ∧ ((0 ≤ «%result₇») ∧ («%result₇» ≤ 1000))
    | _ => False

/-- `geometry.shapes.side₆_ispec` says what the contract of `geometry::shapes::side` says. -/
theorem geometry.shapes.side₆_link : geometry.shapes.side₆_ispec.Link geometry.shapes.side₆_fn.spec := by
  constructor
  · intro vs _ h
    simp only [geometry.shapes.side₆_ispec] at h
    split at h
    · exact ⟨_, rfl, h⟩
    · exact h.elim
  · intro vs _ v _ hp h
    simp only [geometry.shapes.side₆_ispec] at hp
    split at hp
    · obtain ⟨_, r, h0, hv, h⟩ := h
      cases h0
      exact ⟨r, hv, h⟩
    · exact hp.elim

/-- The proof obligation of the top-level expression `(let a = (geometry::shapes::side 12) in (let p = ((geometry::shapes::perimeter 3) 4) in (let s = (geometry::doubled a) in (let %r = ((((util::clamp (let %r = ((let %r = (a + p) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) 0) 100) + (util::inner::twice (helper 1))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [helper₂₆_fn, util.inner.twice₂₂_fn, util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn] (.letin ⟨28, "a"⟩ (.app (.var ⟨6, "geometry::shapes::side"⟩) (.int 12)) (.letin ⟨29, "p"⟩ (.app (.app (.var ⟨15, "geometry::shapes::perimeter"⟩) (.int 3)) (.int 4)) (.letin ⟨30, "s"⟩ (.app (.var ⟨10, "geometry::doubled"⟩) (.var ⟨28, "a"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.app (.app (.var ⟨3, "util::clamp"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨28, "a"⟩) (.var ⟨29, "p"⟩)) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨30, "s"⟩)) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.int 0)) (.int 100)) (.app (.var ⟨22, "util::inner::twice"⟩) (.app (.var ⟨26, "helper"⟩) (.int 1)))) (.letin ⟨33, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))) (fun _ _ => True) [(⟨26, "helper"⟩, helper₂₆_fn.clos), (⟨22, "util::inner::twice"⟩, util.inner.twice₂₂_fn.clos), (⟨18, "util::inner::helper"⟩, util.inner.helper₁₈_fn.clos), (⟨15, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₁₅_fn.clos), (⟨10, "geometry::doubled"⟩, geometry.doubled₁₀_fn.clos), (⟨6, "geometry::shapes::side"⟩, geometry.shapes.side₆_fn.clos), (⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)] μ := by
  apply Vc.vc_top [(⟨26, "helper"⟩, some 1), (⟨22, "util::inner::twice"⟩, some 1), (⟨18, "util::inner::helper"⟩, none), (⟨15, "geometry::shapes::perimeter"⟩, some 2), (⟨10, "geometry::doubled"⟩, some 1), (⟨6, "geometry::shapes::side"⟩, some 1), (⟨3, "util::clamp"⟩, some 3)] [some helper₂₆_ispec, some util.inner.twice₂₂_ispec, none, some geometry.shapes.perimeter₁₅_ispec, some geometry.doubled₁₀_ispec, some geometry.shapes.side₆_ispec, some util.clamp₃_ispec]
    (.and (.app 11 [(.int (.lit 12))]) (.allTmp (.app 12 [(.int (.lit 12)), (.int (.tmp 0))]) (.allTmp (.eq (.tmp 1) (.tmp 0)) (.and (.app 7 [(.int (.lit 3)), (.int (.lit 4))]) (.allTmp (.app 8 [(.int (.lit 3)), (.int (.lit 4)), (.int (.tmp 2))]) (.allTmp (.eq (.tmp 3) (.tmp 2)) (.and (.app 9 [(.int (.tmp 1))]) (.allTmp (.app 10 [(.int (.tmp 1)), (.int (.tmp 4))]) (.allTmp (.eq (.tmp 5) (.tmp 4)) (.allTmp (.eq (.tmp 6) (.add (.tmp 1) (.tmp 3))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 6)) (.iff (.not (.eq (.tmp 7) (.lit 0))) (.le (.tmp 6) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 6))) (.iff (.not (.eq (.tmp 7) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 7) (.lit 0))) (.allTmp (.eq (.tmp 8) (.add (.tmp 6) (.tmp 5))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 8)) (.iff (.not (.eq (.tmp 9) (.lit 0))) (.le (.tmp 8) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 8))) (.iff (.not (.eq (.tmp 9) (.lit 0))) .ff))) (.and (.not (.eq (.tmp 9) (.lit 0))) (.and (.app 13 [(.int (.tmp 8)), (.int (.lit 0)), (.int (.lit 100))]) (.allTmp (.app 14 [(.int (.tmp 8)), (.int (.lit 0)), (.int (.lit 100)), (.int (.tmp 10))]) (.and (.app 1 [(.int (.lit 1))]) (.allTmp (.app 2 [(.int (.lit 1)), (.int (.tmp 11))]) (.and (.app 3 [(.int (.tmp 11))]) (.allTmp (.app 4 [(.int (.tmp 11)), (.int (.tmp 12))]) (.allTmp (.eq (.tmp 13) (.add (.tmp 10) (.tmp 12))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 13)) (.iff (.not (.eq (.tmp 14) (.lit 0))) (.le (.tmp 13) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 13))) (.iff (.not (.eq (.tmp 14) (.lit 0))) .ff))) (.not (.eq (.tmp 14) (.lit 0))))))))))))))))))))))))))
    (by decide +kernel) (by exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, trivial⟩) (by exact ⟨helper₂₆_link, util.inner.twice₂₂_link, trivial, geometry.shapes.perimeter₁₅_link, geometry.doubled₁₀_link, geometry.shapes.side₆_link, util.clamp₃_link, trivial⟩) (fun _ _ => trivial)
  kernel_show (((isSInt32 (12 : Int))) ∧ (∀ t0 : Int, ((isSInt32 t0) ∧ ((0 ≤ t0) ∧ (t0 ≤ 1000))) → (∀ t1 : Int, (t1 = t0) → (((isSInt32 (3 : Int)) ∧ (isSInt32 (4 : Int)) ∧ ((((0 ≤ (3 : Int)) ∧ ((3 : Int) ≤ 100)) ∧ (0 ≤ (4 : Int))) ∧ ((4 : Int) ≤ 100))) ∧ (∀ t2 : Int, ((isSInt32 t2) ∧ (t2 = (2 * ((3 : Int) + (4 : Int))))) → (∀ t3 : Int, (t3 = t2) → (((isSInt32 t1) ∧ ((0 ≤ t1) ∧ (t1 ≤ 1000))) ∧ (∀ t4 : Int, ((isSInt32 t4) ∧ (t4 = (2 * t1))) → (∀ t5 : Int, (t5 = t4) → (∀ t6 : Int, (t6 = (t1 + t3)) → (∀ t7 : Int, ((((-2147483648 : Int) ≤ t6) → ((¬ (t7 = (0 : Int))) ↔ (t6 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t6)) → ((¬ (t7 = (0 : Int))) ↔ False))) → ((¬ (t7 = (0 : Int))) ∧ (∀ t8 : Int, (t8 = (t6 + t5)) → (∀ t9 : Int, ((((-2147483648 : Int) ≤ t8) → ((¬ (t9 = (0 : Int))) ↔ (t8 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t8)) → ((¬ (t9 = (0 : Int))) ↔ False))) → ((¬ (t9 = (0 : Int))) ∧ (((isSInt32 t8) ∧ (isSInt32 (0 : Int)) ∧ (isSInt32 (100 : Int)) ∧ ((0 : Int) ≤ (100 : Int))) ∧ (∀ t10 : Int, ((isSInt32 t10) ∧ (((0 : Int) ≤ t10) ∧ (t10 ≤ (100 : Int)))) → (((isSInt32 (1 : Int)) ∧ ((1 : Int) ≤ 100)) ∧ (∀ t11 : Int, ((isSInt32 t11) ∧ (t11 = ((1 : Int) + 1))) → (((isSInt32 t11) ∧ ((0 ≤ t11) ∧ (t11 ≤ 1000))) ∧ (∀ t12 : Int, ((isSInt32 t12) ∧ (t12 = (2 * t11))) → (∀ t13 : Int, (t13 = (t10 + t12)) → (∀ t14 : Int, ((((-2147483648 : Int) ≤ t13) → ((¬ (t14 = (0 : Int))) ↔ (t13 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t13)) → ((¬ (t14 = (0 : Int))) ↔ False))) → (¬ (t14 = (0 : Int))))))))))))))))))))))))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64, Value.length, Value.lengthNat]
  all_goals split_omega

/-- The top-level expression `(let a = (geometry::shapes::side 12) in (let p = ((geometry::shapes::perimeter 3) 4) in (let s = (geometry::doubled a) in (let %r = ((((util::clamp (let %r = ((let %r = (a + p) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) 0) 100) + (util::inner::twice (helper 1))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨28, "a"⟩ (.app (.var ⟨6, "geometry::shapes::side"⟩) (.int 12)) (.letin ⟨29, "p"⟩ (.app (.app (.var ⟨15, "geometry::shapes::perimeter"⟩) (.int 3)) (.int 4)) (.letin ⟨30, "s"⟩ (.app (.var ⟨10, "geometry::doubled"⟩) (.var ⟨28, "a"⟩)) (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.app (.app (.var ⟨3, "util::clamp"⟩) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨28, "a"⟩) (.var ⟨29, "p"⟩)) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨30, "s"⟩)) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.int 0)) (.int 100)) (.app (.var ⟨22, "util::inner::twice"⟩) (.app (.var ⟨26, "helper"⟩) (.int 1)))) (.letin ⟨33, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))) (fun _ _ => True) [(⟨26, "helper"⟩, helper₂₆_fn.clos), (⟨22, "util::inner::twice"⟩, util.inner.twice₂₂_fn.clos), (⟨18, "util::inner::helper"⟩, util.inner.helper₁₈_fn.clos), (⟨15, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₁₅_fn.clos), (⟨10, "geometry::doubled"⟩, geometry.doubled₁₀_fn.clos), (⟨6, "geometry::shapes::side"⟩, geometry.shapes.side₆_fn.clos), (⟨3, "util::clamp"⟩, util.clamp₃_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [helper₂₆_fn, util.inner.twice₂₂_fn, util.inner.helper₁₈_fn, geometry.shapes.perimeter₁₅_fn, geometry.doubled₁₀_fn, geometry.shapes.side₆_fn, util.clamp₃_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₃_body) geometry.shapes.side₆_body) geometry.doubled₁₀_body) geometry.shapes.perimeter₁₅_body) util.inner.helper₁₈_body) util.inner.twice₂₂_body) helper₂₆_body) (top1_wp μ)
