import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let util::clamp x lo hi = ...`, with its contract. -/
def util.clamp₉_fn : RecFun where
  name := ⟨9, "util::clamp"⟩
  recursive := false
  x := ⟨6, "x"⟩
  rest := [⟨7, "lo"⟩, ⟨8, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨6, "x"⟩) (.var ⟨7, "lo"⟩)) (.var ⟨7, "lo"⟩) (.ite (.binop .gt (.var ⟨6, "x"⟩) (.var ⟨8, "hi"⟩)) (.var ⟨8, "hi"⟩) (.var ⟨6, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ (isSInt32 x₆) ∧ (isSInt32 lo₇) ∧ (isSInt32 hi₈) ∧ (lo₇ ≤ hi₈)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int) («%result₁₀» : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ res = .int «%result₁₀» ∧ (isSInt32 «%result₁₀») ∧ ((lo₇ ≤ «%result₁₀») ∧ («%result₁₀» ≤ hi₈))
      | _, _, _, _ => False }

/-- The proof obligation of `util::clamp`. If the proof fails, write one by hand. -/
theorem util.clamp₉_body : util.clamp₉_fn.BodyOk .none [util.clamp₉_fn] := by
  intro va0 va1 va2 μ ⟨x₆, lo₇, hi₈, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [util.clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `util::clamp` meets its contract: every call of `util::clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.clamp₉_correct : util.clamp₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.clamp₉_fn]) (.cons .nil util.clamp₉_body) (by simp)

/-- `let geometry::shapes::side x = ...`, with its contract. -/
def geometry.shapes.side₁₂_fn : RecFun where
  name := ⟨12, "geometry::shapes::side"⟩
  recursive := false
  x := ⟨11, "x"⟩
  body := (.app (.app (.app (.var ⟨9, "util::clamp"⟩) (.var ⟨11, "x"⟩)) (.int 0)) (.int 1000))
  ρ := [(⟨9, "util::clamp"⟩, util.clamp₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₁ : Int), arg0 = .int x₁₁ ∧ (isSInt32 x₁₁)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₁ : Int) («%result₁₃» : Int), arg0 = .int x₁₁ ∧ res = .int «%result₁₃» ∧ (isSInt32 «%result₁₃») ∧ ((0 ≤ «%result₁₃») ∧ («%result₁₃» ≤ 1000))
      | _, _, _, _ => False }

/-- The proof obligation of `geometry::shapes::side`. If the proof fails, write one by hand. -/
theorem geometry.shapes.side₁₂_body : geometry.shapes.side₁₂_fn.BodyOk .none [geometry.shapes.side₁₂_fn, util.clamp₉_fn] := by
  intro va μ ⟨x₁₁, hva, hpre⟩
  subst hva
  simp [geometry.shapes.side₁₂_fn, util.clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `geometry::shapes::side` meets its contract: every call of `geometry::shapes::side` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.shapes.side₁₂_correct : geometry.shapes.side₁₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.shapes.side₁₂_fn, util.clamp₉_fn]) (.cons (.cons .nil util.clamp₉_body) geometry.shapes.side₁₂_body) (by simp)

/-- `let geometry::doubled x = ...`, with its contract. -/
def geometry.doubled₁₆_fn : RecFun where
  name := ⟨16, "geometry::doubled"⟩
  recursive := false
  x := ⟨14, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨14, "x"⟩) (.int 2)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨12, "geometry::shapes::side"⟩, geometry.shapes.side₁₂_fn.clos), (⟨9, "util::clamp"⟩, util.clamp₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₄ : Int), arg0 = .int x₁₄ ∧ (isSInt32 x₁₄) ∧ ((0 ≤ x₁₄) ∧ (x₁₄ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₄ : Int) («%result₁₇» : Int), arg0 = .int x₁₄ ∧ res = .int «%result₁₇» ∧ (isSInt32 «%result₁₇») ∧ («%result₁₇» = (2 * x₁₄))
      | _, _, _, _ => False }

/-- The proof obligation of `geometry::doubled`. If the proof fails, write one by hand. -/
theorem geometry.doubled₁₆_body : geometry.doubled₁₆_fn.BodyOk .none [geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn] := by
  intro va μ ⟨x₁₄, hva, hpre⟩
  subst hva
  simp [geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `geometry::doubled` meets its contract: every call of `geometry::doubled` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.doubled₁₆_correct : geometry.doubled₁₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn]) (.cons (.cons (.cons .nil util.clamp₉_body) geometry.shapes.side₁₂_body) geometry.doubled₁₆_body) (by simp)

/-- `let geometry::shapes::perimeter w h = ...`, with its contract. -/
def geometry.shapes.perimeter₂₁_fn : RecFun where
  name := ⟨21, "geometry::shapes::perimeter"⟩
  recursive := false
  x := ⟨18, "w"⟩
  rest := [⟨19, "h"⟩]
  body := (.app (.var ⟨16, "geometry::doubled"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨18, "w"⟩) (.var ⟨19, "h"⟩)) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨16, "geometry::doubled"⟩, geometry.doubled₁₆_fn.clos), (⟨12, "geometry::shapes::side"⟩, geometry.shapes.side₁₂_fn.clos), (⟨9, "util::clamp"⟩, util.clamp₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (w₁₈ : Int) (h₁₉ : Int), arg0 = .int w₁₈ ∧ arg1 = .int h₁₉ ∧ (isSInt32 w₁₈) ∧ (isSInt32 h₁₉) ∧ ((((0 ≤ w₁₈) ∧ (w₁₈ ≤ 100)) ∧ (0 ≤ h₁₉)) ∧ (h₁₉ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (w₁₈ : Int) (h₁₉ : Int) («%result₂₂» : Int), arg0 = .int w₁₈ ∧ arg1 = .int h₁₉ ∧ res = .int «%result₂₂» ∧ (isSInt32 «%result₂₂») ∧ («%result₂₂» = (2 * (w₁₈ + h₁₉)))
      | _, _, _, _ => False }

/-- The proof obligation of `geometry::shapes::perimeter`. If the proof fails, write one by hand. -/
theorem geometry.shapes.perimeter₂₁_body : geometry.shapes.perimeter₂₁_fn.BodyOk .none [geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn] := by
  intro va0 va1 μ ⟨w₁₈, h₁₉, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `geometry::shapes::perimeter` meets its contract: every call of `geometry::shapes::perimeter` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.shapes.perimeter₂₁_correct : geometry.shapes.perimeter₂₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn]) (.cons (.cons (.cons (.cons .nil util.clamp₉_body) geometry.shapes.side₁₂_body) geometry.doubled₁₆_body) geometry.shapes.perimeter₂₁_body) (by simp)

/-- `let util::inner::helper x = ...`, with its contract. -/
def util.inner.helper₂₄_fn : RecFun where
  name := ⟨24, "util::inner::helper"⟩
  recursive := false
  x := ⟨23, "x"⟩
  body := (.var ⟨23, "x"⟩)
  ρ := [(⟨21, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₁_fn.clos), (⟨16, "geometry::doubled"⟩, geometry.doubled₁₆_fn.clos), (⟨12, "geometry::shapes::side"⟩, geometry.shapes.side₁₂_fn.clos), (⟨9, "util::clamp"⟩, util.clamp₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₂₃ : Int), arg0 = .int x₂₃ ∧ (isSInt32 x₂₃)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₂₃ : Int) («%result₂₅» : Int), arg0 = .int x₂₃ ∧ res = .int «%result₂₅» ∧ (isSInt32 «%result₂₅») ∧ («%result₂₅» = x₂₃)
      | _, _, _, _ => False }

/-- The proof obligation of `util::inner::helper`. If the proof fails, write one by hand. -/
theorem util.inner.helper₂₄_body : util.inner.helper₂₄_fn.BodyOk .none [util.inner.helper₂₄_fn, geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn] := by
  intro va μ ⟨x₂₃, hva, hpre⟩
  subst hva
  simp [util.inner.helper₂₄_fn, geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `util::inner::helper` meets its contract: every call of `util::inner::helper` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.inner.helper₂₄_correct : util.inner.helper₂₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.inner.helper₂₄_fn, geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn]) (.cons (.cons (.cons (.cons (.cons .nil util.clamp₉_body) geometry.shapes.side₁₂_body) geometry.doubled₁₆_body) geometry.shapes.perimeter₂₁_body) util.inner.helper₂₄_body) (by simp)

/-- `let util::inner::twice x = ...`, with its contract. -/
def util.inner.twice₂₈_fn : RecFun where
  name := ⟨28, "util::inner::twice"⟩
  recursive := false
  x := ⟨26, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .mul (.app (.var ⟨24, "util::inner::helper"⟩) (.var ⟨26, "x"⟩)) (.int 2)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨24, "util::inner::helper"⟩, util.inner.helper₂₄_fn.clos), (⟨21, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₁_fn.clos), (⟨16, "geometry::doubled"⟩, geometry.doubled₁₆_fn.clos), (⟨12, "geometry::shapes::side"⟩, geometry.shapes.side₁₂_fn.clos), (⟨9, "util::clamp"⟩, util.clamp₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₂₆ : Int), arg0 = .int x₂₆ ∧ (isSInt32 x₂₆) ∧ ((0 ≤ x₂₆) ∧ (x₂₆ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₂₆ : Int) («%result₂₉» : Int), arg0 = .int x₂₆ ∧ res = .int «%result₂₉» ∧ (isSInt32 «%result₂₉») ∧ («%result₂₉» = (2 * x₂₆))
      | _, _, _, _ => False }

/-- The proof obligation of `util::inner::twice`. If the proof fails, write one by hand. -/
theorem util.inner.twice₂₈_body : util.inner.twice₂₈_fn.BodyOk .none [util.inner.twice₂₈_fn, util.inner.helper₂₄_fn, geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn] := by
  intro va μ ⟨x₂₆, hva, hpre⟩
  subst hva
  simp [util.inner.twice₂₈_fn, util.inner.helper₂₄_fn, geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `util::inner::twice` meets its contract: every call of `util::inner::twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.inner.twice₂₈_correct : util.inner.twice₂₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.inner.twice₂₈_fn, util.inner.helper₂₄_fn, geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn]) (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₉_body) geometry.shapes.side₁₂_body) geometry.doubled₁₆_body) geometry.shapes.perimeter₂₁_body) util.inner.helper₂₄_body) util.inner.twice₂₈_body) (by simp)

/-- `let helper x = ...`, with its contract. -/
def helper₃₂_fn : RecFun where
  name := ⟨32, "helper"⟩
  recursive := false
  x := ⟨30, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨30, "x"⟩) (.int 1)) (.letin ⟨31, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨28, "util::inner::twice"⟩, util.inner.twice₂₈_fn.clos), (⟨24, "util::inner::helper"⟩, util.inner.helper₂₄_fn.clos), (⟨21, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₁_fn.clos), (⟨16, "geometry::doubled"⟩, geometry.doubled₁₆_fn.clos), (⟨12, "geometry::shapes::side"⟩, geometry.shapes.side₁₂_fn.clos), (⟨9, "util::clamp"⟩, util.clamp₉_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₃₀ : Int), arg0 = .int x₃₀ ∧ (isSInt32 x₃₀) ∧ (x₃₀ ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₃₀ : Int) («%result₃₃» : Int), arg0 = .int x₃₀ ∧ res = .int «%result₃₃» ∧ (isSInt32 «%result₃₃») ∧ («%result₃₃» = (x₃₀ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `helper`. If the proof fails, write one by hand. -/
theorem helper₃₂_body : helper₃₂_fn.BodyOk .none [helper₃₂_fn, util.inner.twice₂₈_fn, util.inner.helper₂₄_fn, geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn] := by
  intro va μ ⟨x₃₀, hva, hpre⟩
  subst hva
  simp [helper₃₂_fn, util.inner.twice₂₈_fn, util.inner.helper₂₄_fn, geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `helper` meets its contract: every call of `helper` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem helper₃₂_correct : helper₃₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [helper₃₂_fn, util.inner.twice₂₈_fn, util.inner.helper₂₄_fn, geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₉_body) geometry.shapes.side₁₂_body) geometry.doubled₁₆_body) geometry.shapes.perimeter₂₁_body) util.inner.helper₂₄_body) util.inner.twice₂₈_body) helper₃₂_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (geometry::shapes::side 12) in (let p = ((geometry::shapes::perimeter 3) 4) in (let s = (geometry::doubled a) in (let %r = ((((util::clamp (let %r = ((let %r = (a + p) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) 0) 100) + (util::inner::twice (helper 1))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [helper₃₂_fn, util.inner.twice₂₈_fn, util.inner.helper₂₄_fn, geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn] (.letin ⟨34, "a"⟩ (.app (.var ⟨12, "geometry::shapes::side"⟩) (.int 12)) (.letin ⟨35, "p"⟩ (.app (.app (.var ⟨21, "geometry::shapes::perimeter"⟩) (.int 3)) (.int 4)) (.letin ⟨36, "s"⟩ (.app (.var ⟨16, "geometry::doubled"⟩) (.var ⟨34, "a"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.app (.app (.app (.var ⟨9, "util::clamp"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨34, "a"⟩) (.var ⟨35, "p"⟩)) (.letin ⟨37, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨36, "s"⟩)) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.int 0)) (.int 100)) (.app (.var ⟨28, "util::inner::twice"⟩) (.app (.var ⟨32, "helper"⟩) (.int 1)))) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))) (fun _ _ => True) [(⟨32, "helper"⟩, helper₃₂_fn.clos), (⟨28, "util::inner::twice"⟩, util.inner.twice₂₈_fn.clos), (⟨24, "util::inner::helper"⟩, util.inner.helper₂₄_fn.clos), (⟨21, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₁_fn.clos), (⟨16, "geometry::doubled"⟩, geometry.doubled₁₆_fn.clos), (⟨12, "geometry::shapes::side"⟩, geometry.shapes.side₁₂_fn.clos), (⟨9, "util::clamp"⟩, util.clamp₉_fn.clos)] μ := by
  simp [helper₃₂_fn, util.inner.twice₂₈_fn, util.inner.helper₂₄_fn, geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let a = (geometry::shapes::side 12) in (let p = ((geometry::shapes::perimeter 3) 4) in (let s = (geometry::doubled a) in (let %r = ((((util::clamp (let %r = ((let %r = (a + p) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) 0) 100) + (util::inner::twice (helper 1))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨34, "a"⟩ (.app (.var ⟨12, "geometry::shapes::side"⟩) (.int 12)) (.letin ⟨35, "p"⟩ (.app (.app (.var ⟨21, "geometry::shapes::perimeter"⟩) (.int 3)) (.int 4)) (.letin ⟨36, "s"⟩ (.app (.var ⟨16, "geometry::doubled"⟩) (.var ⟨34, "a"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.app (.app (.app (.var ⟨9, "util::clamp"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨34, "a"⟩) (.var ⟨35, "p"⟩)) (.letin ⟨37, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨36, "s"⟩)) (.letin ⟨38, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.int 0)) (.int 100)) (.app (.var ⟨28, "util::inner::twice"⟩) (.app (.var ⟨32, "helper"⟩) (.int 1)))) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))) (fun _ _ => True) [(⟨32, "helper"⟩, helper₃₂_fn.clos), (⟨28, "util::inner::twice"⟩, util.inner.twice₂₈_fn.clos), (⟨24, "util::inner::helper"⟩, util.inner.helper₂₄_fn.clos), (⟨21, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₁_fn.clos), (⟨16, "geometry::doubled"⟩, geometry.doubled₁₆_fn.clos), (⟨12, "geometry::shapes::side"⟩, geometry.shapes.side₁₂_fn.clos), (⟨9, "util::clamp"⟩, util.clamp₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [helper₃₂_fn, util.inner.twice₂₈_fn, util.inner.helper₂₄_fn, geometry.shapes.perimeter₂₁_fn, geometry.doubled₁₆_fn, geometry.shapes.side₁₂_fn, util.clamp₉_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₉_body) geometry.shapes.side₁₂_body) geometry.doubled₁₆_body) geometry.shapes.perimeter₂₁_body) util.inner.helper₂₄_body) util.inner.twice₂₈_body) helper₃₂_body) (top1_wp μ)
