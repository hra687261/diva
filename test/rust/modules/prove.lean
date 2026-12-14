import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let util::clamp x lo hi = ...`, with its contract. -/
def util.clamp₁₀_fn : RecFun where
  name := ⟨10, "util::clamp"⟩
  recursive := false
  x := ⟨7, "x"⟩
  rest := [⟨8, "lo"⟩, ⟨9, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨7, "x"⟩) (.var ⟨8, "lo"⟩)) (.var ⟨8, "lo"⟩) (.ite (.binop .gt (.var ⟨7, "x"⟩) (.var ⟨9, "hi"⟩)) (.var ⟨9, "hi"⟩) (.var ⟨7, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₇ : Int) (lo₈ : Int) (hi₉ : Int), arg0 = .int x₇ ∧ arg1 = .int lo₈ ∧ arg2 = .int hi₉ ∧ (isSInt32 x₇) ∧ (isSInt32 lo₈) ∧ (isSInt32 hi₉) ∧ (lo₈ ≤ hi₉)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₇ : Int) (lo₈ : Int) (hi₉ : Int) («%result₁₁» : Int), arg0 = .int x₇ ∧ arg1 = .int lo₈ ∧ arg2 = .int hi₉ ∧ res = .int «%result₁₁» ∧ (isSInt32 «%result₁₁») ∧ ((lo₈ ≤ «%result₁₁») ∧ («%result₁₁» ≤ hi₉))
      | _, _, _, _ => False }

/-- The proof obligation of `util::clamp`. If the proof fails, write one by hand. -/
theorem util.clamp₁₀_body : util.clamp₁₀_fn.BodyOk .none [util.clamp₁₀_fn] := by
  intro va0 va1 va2 μ ⟨x₇, lo₈, hi₉, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [util.clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `util::clamp` meets its contract: every call of `util::clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.clamp₁₀_correct : util.clamp₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.clamp₁₀_fn]) (.cons .nil util.clamp₁₀_body) (by simp)

/-- `let geometry::shapes::side x = ...`, with its contract. -/
def geometry.shapes.side₁₃_fn : RecFun where
  name := ⟨13, "geometry::shapes::side"⟩
  recursive := false
  x := ⟨12, "x"⟩
  body := (.app (.app (.app (.var ⟨10, "util::clamp"⟩) (.var ⟨12, "x"⟩)) (.int 0)) (.int 1000))
  ρ := [(⟨10, "util::clamp"⟩, util.clamp₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₂ : Int), arg0 = .int x₁₂ ∧ (isSInt32 x₁₂)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₂ : Int) («%result₁₄» : Int), arg0 = .int x₁₂ ∧ res = .int «%result₁₄» ∧ (isSInt32 «%result₁₄») ∧ ((0 ≤ «%result₁₄») ∧ («%result₁₄» ≤ 1000))
      | _, _, _, _ => False }

/-- The proof obligation of `geometry::shapes::side`. If the proof fails, write one by hand. -/
theorem geometry.shapes.side₁₃_body : geometry.shapes.side₁₃_fn.BodyOk .none [geometry.shapes.side₁₃_fn, util.clamp₁₀_fn] := by
  intro va μ ⟨x₁₂, hva, hpre⟩
  subst hva
  simp [geometry.shapes.side₁₃_fn, util.clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `geometry::shapes::side` meets its contract: every call of `geometry::shapes::side` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.shapes.side₁₃_correct : geometry.shapes.side₁₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.shapes.side₁₃_fn, util.clamp₁₀_fn]) (.cons (.cons .nil util.clamp₁₀_body) geometry.shapes.side₁₃_body) (by simp)

/-- `let geometry::doubled x = ...`, with its contract. -/
def geometry.doubled₁₇_fn : RecFun where
  name := ⟨17, "geometry::doubled"⟩
  recursive := false
  x := ⟨15, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨15, "x"⟩) (.int 2)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨13, "geometry::shapes::side"⟩, geometry.shapes.side₁₃_fn.clos), (⟨10, "util::clamp"⟩, util.clamp₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₅ : Int), arg0 = .int x₁₅ ∧ (isSInt32 x₁₅) ∧ ((0 ≤ x₁₅) ∧ (x₁₅ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₅ : Int) («%result₁₈» : Int), arg0 = .int x₁₅ ∧ res = .int «%result₁₈» ∧ (isSInt32 «%result₁₈») ∧ («%result₁₈» = (2 * x₁₅))
      | _, _, _, _ => False }

/-- The proof obligation of `geometry::doubled`. If the proof fails, write one by hand. -/
theorem geometry.doubled₁₇_body : geometry.doubled₁₇_fn.BodyOk .none [geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn] := by
  intro va μ ⟨x₁₅, hva, hpre⟩
  subst hva
  simp [geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `geometry::doubled` meets its contract: every call of `geometry::doubled` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.doubled₁₇_correct : geometry.doubled₁₇_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn]) (.cons (.cons (.cons .nil util.clamp₁₀_body) geometry.shapes.side₁₃_body) geometry.doubled₁₇_body) (by simp)

/-- `let geometry::shapes::perimeter w h = ...`, with its contract. -/
def geometry.shapes.perimeter₂₂_fn : RecFun where
  name := ⟨22, "geometry::shapes::perimeter"⟩
  recursive := false
  x := ⟨19, "w"⟩
  rest := [⟨20, "h"⟩]
  body := (.app (.var ⟨17, "geometry::doubled"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨19, "w"⟩) (.var ⟨20, "h"⟩)) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨17, "geometry::doubled"⟩, geometry.doubled₁₇_fn.clos), (⟨13, "geometry::shapes::side"⟩, geometry.shapes.side₁₃_fn.clos), (⟨10, "util::clamp"⟩, util.clamp₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (w₁₉ : Int) (h₂₀ : Int), arg0 = .int w₁₉ ∧ arg1 = .int h₂₀ ∧ (isSInt32 w₁₉) ∧ (isSInt32 h₂₀) ∧ ((((0 ≤ w₁₉) ∧ (w₁₉ ≤ 100)) ∧ (0 ≤ h₂₀)) ∧ (h₂₀ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (w₁₉ : Int) (h₂₀ : Int) («%result₂₃» : Int), arg0 = .int w₁₉ ∧ arg1 = .int h₂₀ ∧ res = .int «%result₂₃» ∧ (isSInt32 «%result₂₃») ∧ («%result₂₃» = (2 * (w₁₉ + h₂₀)))
      | _, _, _, _ => False }

/-- The proof obligation of `geometry::shapes::perimeter`. If the proof fails, write one by hand. -/
theorem geometry.shapes.perimeter₂₂_body : geometry.shapes.perimeter₂₂_fn.BodyOk .none [geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn] := by
  intro va0 va1 μ ⟨w₁₉, h₂₀, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `geometry::shapes::perimeter` meets its contract: every call of `geometry::shapes::perimeter` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.shapes.perimeter₂₂_correct : geometry.shapes.perimeter₂₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn]) (.cons (.cons (.cons (.cons .nil util.clamp₁₀_body) geometry.shapes.side₁₃_body) geometry.doubled₁₇_body) geometry.shapes.perimeter₂₂_body) (by simp)

/-- `let util::inner::helper x = ...`, with its contract. -/
def util.inner.helper₂₅_fn : RecFun where
  name := ⟨25, "util::inner::helper"⟩
  recursive := false
  x := ⟨24, "x"⟩
  body := (.var ⟨24, "x"⟩)
  ρ := [(⟨22, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₂_fn.clos), (⟨17, "geometry::doubled"⟩, geometry.doubled₁₇_fn.clos), (⟨13, "geometry::shapes::side"⟩, geometry.shapes.side₁₃_fn.clos), (⟨10, "util::clamp"⟩, util.clamp₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₂₄ : Int), arg0 = .int x₂₄ ∧ (isSInt32 x₂₄)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₂₄ : Int) («%result₂₆» : Int), arg0 = .int x₂₄ ∧ res = .int «%result₂₆» ∧ (isSInt32 «%result₂₆») ∧ («%result₂₆» = x₂₄)
      | _, _, _, _ => False }

/-- The proof obligation of `util::inner::helper`. If the proof fails, write one by hand. -/
theorem util.inner.helper₂₅_body : util.inner.helper₂₅_fn.BodyOk .none [util.inner.helper₂₅_fn, geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn] := by
  intro va μ ⟨x₂₄, hva, hpre⟩
  subst hva
  simp [util.inner.helper₂₅_fn, geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `util::inner::helper` meets its contract: every call of `util::inner::helper` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.inner.helper₂₅_correct : util.inner.helper₂₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.inner.helper₂₅_fn, geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn]) (.cons (.cons (.cons (.cons (.cons .nil util.clamp₁₀_body) geometry.shapes.side₁₃_body) geometry.doubled₁₇_body) geometry.shapes.perimeter₂₂_body) util.inner.helper₂₅_body) (by simp)

/-- `let util::inner::twice x = ...`, with its contract. -/
def util.inner.twice₂₉_fn : RecFun where
  name := ⟨29, "util::inner::twice"⟩
  recursive := false
  x := ⟨27, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .mul (.app (.var ⟨25, "util::inner::helper"⟩) (.var ⟨27, "x"⟩)) (.int 2)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨25, "util::inner::helper"⟩, util.inner.helper₂₅_fn.clos), (⟨22, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₂_fn.clos), (⟨17, "geometry::doubled"⟩, geometry.doubled₁₇_fn.clos), (⟨13, "geometry::shapes::side"⟩, geometry.shapes.side₁₃_fn.clos), (⟨10, "util::clamp"⟩, util.clamp₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₂₇ : Int), arg0 = .int x₂₇ ∧ (isSInt32 x₂₇) ∧ ((0 ≤ x₂₇) ∧ (x₂₇ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₂₇ : Int) («%result₃₀» : Int), arg0 = .int x₂₇ ∧ res = .int «%result₃₀» ∧ (isSInt32 «%result₃₀») ∧ («%result₃₀» = (2 * x₂₇))
      | _, _, _, _ => False }

/-- The proof obligation of `util::inner::twice`. If the proof fails, write one by hand. -/
theorem util.inner.twice₂₉_body : util.inner.twice₂₉_fn.BodyOk .none [util.inner.twice₂₉_fn, util.inner.helper₂₅_fn, geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn] := by
  intro va μ ⟨x₂₇, hva, hpre⟩
  subst hva
  simp [util.inner.twice₂₉_fn, util.inner.helper₂₅_fn, geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `util::inner::twice` meets its contract: every call of `util::inner::twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.inner.twice₂₉_correct : util.inner.twice₂₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.inner.twice₂₉_fn, util.inner.helper₂₅_fn, geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn]) (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₁₀_body) geometry.shapes.side₁₃_body) geometry.doubled₁₇_body) geometry.shapes.perimeter₂₂_body) util.inner.helper₂₅_body) util.inner.twice₂₉_body) (by simp)

/-- `let helper x = ...`, with its contract. -/
def helper₃₃_fn : RecFun where
  name := ⟨33, "helper"⟩
  recursive := false
  x := ⟨31, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨31, "x"⟩) (.int 1)) (.letin ⟨32, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨29, "util::inner::twice"⟩, util.inner.twice₂₉_fn.clos), (⟨25, "util::inner::helper"⟩, util.inner.helper₂₅_fn.clos), (⟨22, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₂_fn.clos), (⟨17, "geometry::doubled"⟩, geometry.doubled₁₇_fn.clos), (⟨13, "geometry::shapes::side"⟩, geometry.shapes.side₁₃_fn.clos), (⟨10, "util::clamp"⟩, util.clamp₁₀_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₃₁ : Int), arg0 = .int x₃₁ ∧ (isSInt32 x₃₁) ∧ (x₃₁ ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₃₁ : Int) («%result₃₄» : Int), arg0 = .int x₃₁ ∧ res = .int «%result₃₄» ∧ (isSInt32 «%result₃₄») ∧ («%result₃₄» = (x₃₁ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `helper`. If the proof fails, write one by hand. -/
theorem helper₃₃_body : helper₃₃_fn.BodyOk .none [helper₃₃_fn, util.inner.twice₂₉_fn, util.inner.helper₂₅_fn, geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn] := by
  intro va μ ⟨x₃₁, hva, hpre⟩
  subst hva
  simp [helper₃₃_fn, util.inner.twice₂₉_fn, util.inner.helper₂₅_fn, geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `helper` meets its contract: every call of `helper` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem helper₃₃_correct : helper₃₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [helper₃₃_fn, util.inner.twice₂₉_fn, util.inner.helper₂₅_fn, geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₁₀_body) geometry.shapes.side₁₃_body) geometry.doubled₁₇_body) geometry.shapes.perimeter₂₂_body) util.inner.helper₂₅_body) util.inner.twice₂₉_body) helper₃₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (geometry::shapes::side 12) in (let p = ((geometry::shapes::perimeter 3) 4) in (let s = (geometry::doubled a) in (let %r = ((((util::clamp (let %r = ((let %r = (a + p) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) 0) 100) + (util::inner::twice (helper 1))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [helper₃₃_fn, util.inner.twice₂₉_fn, util.inner.helper₂₅_fn, geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn] (.letin ⟨35, "a"⟩ (.app (.var ⟨13, "geometry::shapes::side"⟩) (.int 12)) (.letin ⟨36, "p"⟩ (.app (.app (.var ⟨22, "geometry::shapes::perimeter"⟩) (.int 3)) (.int 4)) (.letin ⟨37, "s"⟩ (.app (.var ⟨17, "geometry::doubled"⟩) (.var ⟨35, "a"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.app (.app (.app (.var ⟨10, "util::clamp"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨35, "a"⟩) (.var ⟨36, "p"⟩)) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨37, "s"⟩)) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.int 0)) (.int 100)) (.app (.var ⟨29, "util::inner::twice"⟩) (.app (.var ⟨33, "helper"⟩) (.int 1)))) (.letin ⟨40, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))) (fun _ _ => True) [(⟨33, "helper"⟩, helper₃₃_fn.clos), (⟨29, "util::inner::twice"⟩, util.inner.twice₂₉_fn.clos), (⟨25, "util::inner::helper"⟩, util.inner.helper₂₅_fn.clos), (⟨22, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₂_fn.clos), (⟨17, "geometry::doubled"⟩, geometry.doubled₁₇_fn.clos), (⟨13, "geometry::shapes::side"⟩, geometry.shapes.side₁₃_fn.clos), (⟨10, "util::clamp"⟩, util.clamp₁₀_fn.clos)] μ := by
  simp [helper₃₃_fn, util.inner.twice₂₉_fn, util.inner.helper₂₅_fn, geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let a = (geometry::shapes::side 12) in (let p = ((geometry::shapes::perimeter 3) 4) in (let s = (geometry::doubled a) in (let %r = ((((util::clamp (let %r = ((let %r = (a + p) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) 0) 100) + (util::inner::twice (helper 1))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨35, "a"⟩ (.app (.var ⟨13, "geometry::shapes::side"⟩) (.int 12)) (.letin ⟨36, "p"⟩ (.app (.app (.var ⟨22, "geometry::shapes::perimeter"⟩) (.int 3)) (.int 4)) (.letin ⟨37, "s"⟩ (.app (.var ⟨17, "geometry::doubled"⟩) (.var ⟨35, "a"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.app (.app (.app (.var ⟨10, "util::clamp"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨35, "a"⟩) (.var ⟨36, "p"⟩)) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨37, "s"⟩)) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.int 0)) (.int 100)) (.app (.var ⟨29, "util::inner::twice"⟩) (.app (.var ⟨33, "helper"⟩) (.int 1)))) (.letin ⟨40, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))) (fun _ _ => True) [(⟨33, "helper"⟩, helper₃₃_fn.clos), (⟨29, "util::inner::twice"⟩, util.inner.twice₂₉_fn.clos), (⟨25, "util::inner::helper"⟩, util.inner.helper₂₅_fn.clos), (⟨22, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₂_fn.clos), (⟨17, "geometry::doubled"⟩, geometry.doubled₁₇_fn.clos), (⟨13, "geometry::shapes::side"⟩, geometry.shapes.side₁₃_fn.clos), (⟨10, "util::clamp"⟩, util.clamp₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [helper₃₃_fn, util.inner.twice₂₉_fn, util.inner.helper₂₅_fn, geometry.shapes.perimeter₂₂_fn, geometry.doubled₁₇_fn, geometry.shapes.side₁₃_fn, util.clamp₁₀_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₁₀_body) geometry.shapes.side₁₃_body) geometry.doubled₁₇_body) geometry.shapes.perimeter₂₂_body) util.inner.helper₂₅_body) util.inner.twice₂₉_body) helper₃₃_body) (top1_wp μ)
