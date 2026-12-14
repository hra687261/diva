import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let util::clamp x lo hi = ...`, with its contract. -/
def util.clamp₁₁_fn : RecFun where
  name := ⟨11, "util::clamp"⟩
  recursive := false
  x := ⟨8, "x"⟩
  rest := [⟨9, "lo"⟩, ⟨10, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨8, "x"⟩) (.var ⟨9, "lo"⟩)) (.var ⟨9, "lo"⟩) (.ite (.binop .gt (.var ⟨8, "x"⟩) (.var ⟨10, "hi"⟩)) (.var ⟨10, "hi"⟩) (.var ⟨8, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (isSInt32 x₈) ∧ (isSInt32 lo₉) ∧ (isSInt32 hi₁₀) ∧ (lo₉ ≤ hi₁₀)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int) («%result₁₂» : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ res = .int «%result₁₂» ∧ (isSInt32 «%result₁₂») ∧ ((lo₉ ≤ «%result₁₂») ∧ («%result₁₂» ≤ hi₁₀))
      | _, _, _, _ => False }

/-- The proof obligation of `util::clamp`. If the proof fails, write one by hand. -/
theorem util.clamp₁₁_body : util.clamp₁₁_fn.BodyOk .none [util.clamp₁₁_fn] := by
  intro va0 va1 va2 μ ⟨x₈, lo₉, hi₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [util.clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `util::clamp` meets its contract: every call of `util::clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.clamp₁₁_correct : util.clamp₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.clamp₁₁_fn]) (.cons .nil util.clamp₁₁_body) (by simp)

/-- `let geometry::shapes::side x = ...`, with its contract. -/
def geometry.shapes.side₁₄_fn : RecFun where
  name := ⟨14, "geometry::shapes::side"⟩
  recursive := false
  x := ⟨13, "x"⟩
  body := (.app (.app (.app (.var ⟨11, "util::clamp"⟩) (.var ⟨13, "x"⟩)) (.int 0)) (.int 1000))
  ρ := [(⟨11, "util::clamp"⟩, util.clamp₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₃ : Int), arg0 = .int x₁₃ ∧ (isSInt32 x₁₃)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₃ : Int) («%result₁₅» : Int), arg0 = .int x₁₃ ∧ res = .int «%result₁₅» ∧ (isSInt32 «%result₁₅») ∧ ((0 ≤ «%result₁₅») ∧ («%result₁₅» ≤ 1000))
      | _, _, _, _ => False }

/-- The proof obligation of `geometry::shapes::side`. If the proof fails, write one by hand. -/
theorem geometry.shapes.side₁₄_body : geometry.shapes.side₁₄_fn.BodyOk .none [geometry.shapes.side₁₄_fn, util.clamp₁₁_fn] := by
  intro va μ ⟨x₁₃, hva, hpre⟩
  subst hva
  simp [geometry.shapes.side₁₄_fn, util.clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `geometry::shapes::side` meets its contract: every call of `geometry::shapes::side` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.shapes.side₁₄_correct : geometry.shapes.side₁₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.shapes.side₁₄_fn, util.clamp₁₁_fn]) (.cons (.cons .nil util.clamp₁₁_body) geometry.shapes.side₁₄_body) (by simp)

/-- `let geometry::doubled x = ...`, with its contract. -/
def geometry.doubled₁₈_fn : RecFun where
  name := ⟨18, "geometry::doubled"⟩
  recursive := false
  x := ⟨16, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .mul (.var ⟨16, "x"⟩) (.int 2)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨14, "geometry::shapes::side"⟩, geometry.shapes.side₁₄_fn.clos), (⟨11, "util::clamp"⟩, util.clamp₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₁₆ : Int), arg0 = .int x₁₆ ∧ (isSInt32 x₁₆) ∧ ((0 ≤ x₁₆) ∧ (x₁₆ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₁₆ : Int) («%result₁₉» : Int), arg0 = .int x₁₆ ∧ res = .int «%result₁₉» ∧ (isSInt32 «%result₁₉») ∧ («%result₁₉» = (2 * x₁₆))
      | _, _, _, _ => False }

/-- The proof obligation of `geometry::doubled`. If the proof fails, write one by hand. -/
theorem geometry.doubled₁₈_body : geometry.doubled₁₈_fn.BodyOk .none [geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn] := by
  intro va μ ⟨x₁₆, hva, hpre⟩
  subst hva
  simp [geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `geometry::doubled` meets its contract: every call of `geometry::doubled` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.doubled₁₈_correct : geometry.doubled₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn]) (.cons (.cons (.cons .nil util.clamp₁₁_body) geometry.shapes.side₁₄_body) geometry.doubled₁₈_body) (by simp)

/-- `let geometry::shapes::perimeter w h = ...`, with its contract. -/
def geometry.shapes.perimeter₂₃_fn : RecFun where
  name := ⟨23, "geometry::shapes::perimeter"⟩
  recursive := false
  x := ⟨20, "w"⟩
  rest := [⟨21, "h"⟩]
  body := (.app (.var ⟨18, "geometry::doubled"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨20, "w"⟩) (.var ⟨21, "h"⟩)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))
  ρ := [(⟨18, "geometry::doubled"⟩, geometry.doubled₁₈_fn.clos), (⟨14, "geometry::shapes::side"⟩, geometry.shapes.side₁₄_fn.clos), (⟨11, "util::clamp"⟩, util.clamp₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (w₂₀ : Int) (h₂₁ : Int), arg0 = .int w₂₀ ∧ arg1 = .int h₂₁ ∧ (isSInt32 w₂₀) ∧ (isSInt32 h₂₁) ∧ ((((0 ≤ w₂₀) ∧ (w₂₀ ≤ 100)) ∧ (0 ≤ h₂₁)) ∧ (h₂₁ ≤ 100))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (w₂₀ : Int) (h₂₁ : Int) («%result₂₄» : Int), arg0 = .int w₂₀ ∧ arg1 = .int h₂₁ ∧ res = .int «%result₂₄» ∧ (isSInt32 «%result₂₄») ∧ («%result₂₄» = (2 * (w₂₀ + h₂₁)))
      | _, _, _, _ => False }

/-- The proof obligation of `geometry::shapes::perimeter`. If the proof fails, write one by hand. -/
theorem geometry.shapes.perimeter₂₃_body : geometry.shapes.perimeter₂₃_fn.BodyOk .none [geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn] := by
  intro va0 va1 μ ⟨w₂₀, h₂₁, hva0, hva1, hpre⟩
  subst hva0 hva1
  simp [geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `geometry::shapes::perimeter` meets its contract: every call of `geometry::shapes::perimeter` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem geometry.shapes.perimeter₂₃_correct : geometry.shapes.perimeter₂₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn]) (.cons (.cons (.cons (.cons .nil util.clamp₁₁_body) geometry.shapes.side₁₄_body) geometry.doubled₁₈_body) geometry.shapes.perimeter₂₃_body) (by simp)

/-- `let util::inner::helper x = ...`, with its contract. -/
def util.inner.helper₂₆_fn : RecFun where
  name := ⟨26, "util::inner::helper"⟩
  recursive := false
  x := ⟨25, "x"⟩
  body := (.var ⟨25, "x"⟩)
  ρ := [(⟨23, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₃_fn.clos), (⟨18, "geometry::doubled"⟩, geometry.doubled₁₈_fn.clos), (⟨14, "geometry::shapes::side"⟩, geometry.shapes.side₁₄_fn.clos), (⟨11, "util::clamp"⟩, util.clamp₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₂₅ : Int), arg0 = .int x₂₅ ∧ (isSInt32 x₂₅)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₂₅ : Int) («%result₂₇» : Int), arg0 = .int x₂₅ ∧ res = .int «%result₂₇» ∧ (isSInt32 «%result₂₇») ∧ («%result₂₇» = x₂₅)
      | _, _, _, _ => False }

/-- The proof obligation of `util::inner::helper`. If the proof fails, write one by hand. -/
theorem util.inner.helper₂₆_body : util.inner.helper₂₆_fn.BodyOk .none [util.inner.helper₂₆_fn, geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn] := by
  intro va μ ⟨x₂₅, hva, hpre⟩
  subst hva
  simp [util.inner.helper₂₆_fn, geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `util::inner::helper` meets its contract: every call of `util::inner::helper` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.inner.helper₂₆_correct : util.inner.helper₂₆_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.inner.helper₂₆_fn, geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn]) (.cons (.cons (.cons (.cons (.cons .nil util.clamp₁₁_body) geometry.shapes.side₁₄_body) geometry.doubled₁₈_body) geometry.shapes.perimeter₂₃_body) util.inner.helper₂₆_body) (by simp)

/-- `let util::inner::twice x = ...`, with its contract. -/
def util.inner.twice₃₀_fn : RecFun where
  name := ⟨30, "util::inner::twice"⟩
  recursive := false
  x := ⟨28, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .mul (.app (.var ⟨26, "util::inner::helper"⟩) (.var ⟨28, "x"⟩)) (.int 2)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨26, "util::inner::helper"⟩, util.inner.helper₂₆_fn.clos), (⟨23, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₃_fn.clos), (⟨18, "geometry::doubled"⟩, geometry.doubled₁₈_fn.clos), (⟨14, "geometry::shapes::side"⟩, geometry.shapes.side₁₄_fn.clos), (⟨11, "util::clamp"⟩, util.clamp₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₂₈ : Int), arg0 = .int x₂₈ ∧ (isSInt32 x₂₈) ∧ ((0 ≤ x₂₈) ∧ (x₂₈ ≤ 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₂₈ : Int) («%result₃₁» : Int), arg0 = .int x₂₈ ∧ res = .int «%result₃₁» ∧ (isSInt32 «%result₃₁») ∧ («%result₃₁» = (2 * x₂₈))
      | _, _, _, _ => False }

/-- The proof obligation of `util::inner::twice`. If the proof fails, write one by hand. -/
theorem util.inner.twice₃₀_body : util.inner.twice₃₀_fn.BodyOk .none [util.inner.twice₃₀_fn, util.inner.helper₂₆_fn, geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn] := by
  intro va μ ⟨x₂₈, hva, hpre⟩
  subst hva
  simp [util.inner.twice₃₀_fn, util.inner.helper₂₆_fn, geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `util::inner::twice` meets its contract: every call of `util::inner::twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem util.inner.twice₃₀_correct : util.inner.twice₃₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [util.inner.twice₃₀_fn, util.inner.helper₂₆_fn, geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn]) (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₁₁_body) geometry.shapes.side₁₄_body) geometry.doubled₁₈_body) geometry.shapes.perimeter₂₃_body) util.inner.helper₂₆_body) util.inner.twice₃₀_body) (by simp)

/-- `let helper x = ...`, with its contract. -/
def helper₃₄_fn : RecFun where
  name := ⟨34, "helper"⟩
  recursive := false
  x := ⟨32, "x"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨32, "x"⟩) (.int 1)) (.letin ⟨33, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨30, "util::inner::twice"⟩, util.inner.twice₃₀_fn.clos), (⟨26, "util::inner::helper"⟩, util.inner.helper₂₆_fn.clos), (⟨23, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₃_fn.clos), (⟨18, "geometry::doubled"⟩, geometry.doubled₁₈_fn.clos), (⟨14, "geometry::shapes::side"⟩, geometry.shapes.side₁₄_fn.clos), (⟨11, "util::clamp"⟩, util.clamp₁₁_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₃₂ : Int), arg0 = .int x₃₂ ∧ (isSInt32 x₃₂) ∧ (x₃₂ ≤ 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₃₂ : Int) («%result₃₅» : Int), arg0 = .int x₃₂ ∧ res = .int «%result₃₅» ∧ (isSInt32 «%result₃₅») ∧ («%result₃₅» = (x₃₂ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `helper`. If the proof fails, write one by hand. -/
theorem helper₃₄_body : helper₃₄_fn.BodyOk .none [helper₃₄_fn, util.inner.twice₃₀_fn, util.inner.helper₂₆_fn, geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn] := by
  intro va μ ⟨x₃₂, hva, hpre⟩
  subst hva
  simp [helper₃₄_fn, util.inner.twice₃₀_fn, util.inner.helper₂₆_fn, geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `helper` meets its contract: every call of `helper` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem helper₃₄_correct : helper₃₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [helper₃₄_fn, util.inner.twice₃₀_fn, util.inner.helper₂₆_fn, geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₁₁_body) geometry.shapes.side₁₄_body) geometry.doubled₁₈_body) geometry.shapes.perimeter₂₃_body) util.inner.helper₂₆_body) util.inner.twice₃₀_body) helper₃₄_body) (by simp)

/-- The proof obligation of the top-level expression `(let a = (geometry::shapes::side 12) in (let p = ((geometry::shapes::perimeter 3) 4) in (let s = (geometry::doubled a) in (let %r = ((((util::clamp (let %r = ((let %r = (a + p) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) 0) 100) + (util::inner::twice (helper 1))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [helper₃₄_fn, util.inner.twice₃₀_fn, util.inner.helper₂₆_fn, geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn] (.letin ⟨36, "a"⟩ (.app (.var ⟨14, "geometry::shapes::side"⟩) (.int 12)) (.letin ⟨37, "p"⟩ (.app (.app (.var ⟨23, "geometry::shapes::perimeter"⟩) (.int 3)) (.int 4)) (.letin ⟨38, "s"⟩ (.app (.var ⟨18, "geometry::doubled"⟩) (.var ⟨36, "a"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.app (.app (.app (.var ⟨11, "util::clamp"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨36, "a"⟩) (.var ⟨37, "p"⟩)) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨38, "s"⟩)) (.letin ⟨40, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.int 0)) (.int 100)) (.app (.var ⟨30, "util::inner::twice"⟩) (.app (.var ⟨34, "helper"⟩) (.int 1)))) (.letin ⟨41, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))) (fun _ _ => True) [(⟨34, "helper"⟩, helper₃₄_fn.clos), (⟨30, "util::inner::twice"⟩, util.inner.twice₃₀_fn.clos), (⟨26, "util::inner::helper"⟩, util.inner.helper₂₆_fn.clos), (⟨23, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₃_fn.clos), (⟨18, "geometry::doubled"⟩, geometry.doubled₁₈_fn.clos), (⟨14, "geometry::shapes::side"⟩, geometry.shapes.side₁₄_fn.clos), (⟨11, "util::clamp"⟩, util.clamp₁₁_fn.clos)] μ := by
  simp [helper₃₄_fn, util.inner.twice₃₀_fn, util.inner.helper₂₆_fn, geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let a = (geometry::shapes::side 12) in (let p = ((geometry::shapes::perimeter 3) 4) in (let s = (geometry::doubled a) in (let %r = ((((util::clamp (let %r = ((let %r = (a + p) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + s) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))) 0) 100) + (util::inner::twice (helper 1))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨36, "a"⟩ (.app (.var ⟨14, "geometry::shapes::side"⟩) (.int 12)) (.letin ⟨37, "p"⟩ (.app (.app (.var ⟨23, "geometry::shapes::perimeter"⟩) (.int 3)) (.int 4)) (.letin ⟨38, "s"⟩ (.app (.var ⟨18, "geometry::doubled"⟩) (.var ⟨36, "a"⟩)) (.letin ⟨4, "%r"⟩ (.binop .add (.app (.app (.app (.var ⟨11, "util::clamp"⟩) (.letin ⟨4, "%r"⟩ (.binop .add (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨36, "a"⟩) (.var ⟨37, "p"⟩)) (.letin ⟨39, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.var ⟨38, "s"⟩)) (.letin ⟨40, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))) (.int 0)) (.int 100)) (.app (.var ⟨30, "util::inner::twice"⟩) (.app (.var ⟨34, "helper"⟩) (.int 1)))) (.letin ⟨41, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))))) (fun _ _ => True) [(⟨34, "helper"⟩, helper₃₄_fn.clos), (⟨30, "util::inner::twice"⟩, util.inner.twice₃₀_fn.clos), (⟨26, "util::inner::helper"⟩, util.inner.helper₂₆_fn.clos), (⟨23, "geometry::shapes::perimeter"⟩, geometry.shapes.perimeter₂₃_fn.clos), (⟨18, "geometry::doubled"⟩, geometry.doubled₁₈_fn.clos), (⟨14, "geometry::shapes::side"⟩, geometry.shapes.side₁₄_fn.clos), (⟨11, "util::clamp"⟩, util.clamp₁₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [helper₃₄_fn, util.inner.twice₃₀_fn, util.inner.helper₂₆_fn, geometry.shapes.perimeter₂₃_fn, geometry.doubled₁₈_fn, geometry.shapes.side₁₄_fn, util.clamp₁₁_fn]) (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil util.clamp₁₁_body) geometry.shapes.side₁₄_body) geometry.doubled₁₈_body) geometry.shapes.perimeter₂₃_body) util.inner.helper₂₆_body) util.inner.twice₃₀_body) helper₃₄_body) (top1_wp μ)
