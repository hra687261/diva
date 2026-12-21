import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `f`. -/
def f₁₈_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (x₀ : Int) (k₁ : Int), arg0 = .int x₀ ∧ arg1 = .int k₁ ∧ (isSInt32 x₀) ∧ (isSInt32 k₁) ∧ ((((0 ≤ x₀) ∧ (x₀ ≤ 1000)) ∧ (0 ≤ k₁)) ∧ (k₁ ≤ 3))
      | _, _ => False
    post := fun
      | [arg0, arg1], _, res, _ => ∃ (x₀ : Int) (k₁ : Int) («%result₁₉» : Int), arg0 = .int x₀ ∧ arg1 = .int k₁ ∧ res = .int «%result₁₉» ∧ (isSInt32 «%result₁₉»)
      | _, _, _, _ => False }

/-- `let f x k = ...`, with its contract. -/
def f₁₈_fn : RecFun where
  name := ⟨18, "f"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "k"⟩]
  body := (.letin ⟨2, "a"⟩ (.binop .band (.var ⟨0, "x"⟩) (.int 255)) (.letin ⟨3, "b"⟩ (.binop .shr (.var ⟨0, "x"⟩) (.var ⟨1, "k"⟩)) (.letin ⟨5, "c"⟩ (.letin ⟨-5, "%r"⟩ (.binop .shl (.var ⟨0, "x"⟩) (.var ⟨1, "k"⟩)) (.letin ⟨4, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨6, "d"⟩ (.binop .bor (.var ⟨0, "x"⟩) (.int 7)) (.letin ⟨7, "e"⟩ (.binop .bxor (.var ⟨0, "x"⟩) (.var ⟨1, "k"⟩)) (.letin ⟨10, "g"⟩ (.binop .band (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨0, "x"⟩) (.int 2000)) (.letin ⟨8, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨1, "k"⟩) (.int 8)) (.letin ⟨9, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.ite (.ite (.ite (.ite (.ite (.ite (.binop .lt (.var ⟨2, "a"⟩) (.int 0)) (.bool true) (.binop .gt (.var ⟨2, "a"⟩) (.int 255))) (.bool true) (.binop .lt (.var ⟨3, "b"⟩) (.int 0))) (.bool true) (.binop .gt (.var ⟨3, "b"⟩) (.int 1000))) (.bool true) (.binop .lt (.var ⟨5, "c"⟩) (.int 0))) (.bool true) (.binop .gt (.var ⟨5, "c"⟩) (.int 8000))) (.letin ⟨11, "_"⟩ (.assert (.bool false)) .unit) (.ite (.ite (.ite (.ite (.ite (.ite (.binop .lt (.var ⟨6, "d"⟩) (.int 7)) (.bool true) (.binop .gt (.var ⟨6, "d"⟩) (.int 1023))) (.bool true) (.binop .lt (.var ⟨7, "e"⟩) (.int 0))) (.bool true) (.binop .gt (.var ⟨7, "e"⟩) (.int 1023))) (.bool true) (.binop .lt (.var ⟨10, "g"⟩) (.int (-2048)))) (.bool true) (.binop .gt (.var ⟨10, "g"⟩) (.int 2047))) (.letin ⟨12, "_"⟩ (.assert (.bool false)) .unit) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨2, "a"⟩) (.var ⟨3, "b"⟩)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨5, "c"⟩)) (.letin ⟨14, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨6, "d"⟩)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨7, "e"⟩)) (.letin ⟨16, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨10, "g"⟩)) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))))))
  ρ := []
  spec := f₁₈_spec

/-- The result of `f` is an integer. -/
theorem f₁₈_gives : f₁₈_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [f₁₈_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₁₈_body : f₁₈_fn.BodyOk .none [f₁₈_fn] := by
  vc_unsupported

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₁₈_correct : f₁₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₁₈_fn]) (.cons .nil f₁₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let k = 40 in (let big = (-5 asr k) in (let u = 32769 in (let u = (u lxor 3) in (let u = (u land (65535 - 1)) in (let u = (u asr 1) in (let %r = ((let %r = ((let %r = ((let %r = (((f 1000) 3) + big) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + 250) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (u land 255)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) - 9000) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [f₁₈_fn] (.letin ⟨20, "k"⟩ (.int 40) (.letin ⟨21, "big"⟩ (.binop .shr (.int (-5)) (.var ⟨20, "k"⟩)) (.letin ⟨22, "u"⟩ (.int 32769) (.letin ⟨23, "u"⟩ (.binop .bxor (.var ⟨22, "u"⟩) (.int 3)) (.letin ⟨24, "u"⟩ (.binop .band (.var ⟨23, "u"⟩) (.binop .sub (.int 65535) (.int 1))) (.letin ⟨25, "u"⟩ (.binop .shr (.var ⟨24, "u"⟩) (.int 1)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.app (.var ⟨18, "f"⟩) (.int 1000)) (.int 3)) (.var ⟨21, "big"⟩)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 250)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.binop .band (.var ⟨25, "u"⟩) (.int 255))) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 9000)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))))) (fun _ _ => True) [(⟨18, "f"⟩, f₁₈_fn.clos)] μ := by
  vc_unsupported

/-- The top-level expression `(let k = 40 in (let big = (-5 asr k) in (let u = 32769 in (let u = (u lxor 3) in (let u = (u land (65535 - 1)) in (let u = (u asr 1) in (let %r = ((let %r = ((let %r = ((let %r = (((f 1000) 3) + big) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + 250) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (u land 255)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) - 9000) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨20, "k"⟩ (.int 40) (.letin ⟨21, "big"⟩ (.binop .shr (.int (-5)) (.var ⟨20, "k"⟩)) (.letin ⟨22, "u"⟩ (.int 32769) (.letin ⟨23, "u"⟩ (.binop .bxor (.var ⟨22, "u"⟩) (.int 3)) (.letin ⟨24, "u"⟩ (.binop .band (.var ⟨23, "u"⟩) (.binop .sub (.int 65535) (.int 1))) (.letin ⟨25, "u"⟩ (.binop .shr (.var ⟨24, "u"⟩) (.int 1)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.app (.var ⟨18, "f"⟩) (.int 1000)) (.int 3)) (.var ⟨21, "big"⟩)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 250)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.binop .band (.var ⟨25, "u"⟩) (.int 255))) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 9000)) (.letin ⟨29, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))))))))) (fun _ _ => True) [(⟨18, "f"⟩, f₁₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [f₁₈_fn]) (.cons .nil f₁₈_body) (top1_wp μ)
