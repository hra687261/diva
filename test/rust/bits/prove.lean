import Diva.Verify.VcSound
import Diva.Verify.Tactics

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- The contract of `f`. -/
def f₂₉_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (x₀ : Int) (k₁ : Int), arg0 = .int x₀ ∧ arg1 = .int k₁ ∧ (isSInt32 x₀) ∧ (isUInt32 k₁) ∧ ((((0 ≤ x₀) ∧ (x₀ ≤ 1000)) ∧ (0 ≤ k₁)) ∧ (k₁ ≤ 3))
      | _, _ => False
    post := fun
      | [arg0, arg1], μ, res, μ' => ∃ (x₀ : Int) (k₁ : Int) («%result₃₀» : Int), μ <+: μ' ∧ arg0 = .int x₀ ∧ arg1 = .int k₁ ∧ res = .int «%result₃₀» ∧ (isSInt32 «%result₃₀»)
      | _, _, _, _ => False }

/-- `let f x k = ...`, with its contract. -/
def f₂₉_fn : RecFun where
  name := ⟨29, "f"⟩
  recursive := false
  x := ⟨0, "x"⟩
  rest := [⟨1, "k"⟩]
  body := (.letin ⟨2, "a"⟩ (.binop .band (.var ⟨0, "x"⟩) (.int 255)) (.letin ⟨5, "b"⟩ (.letin ⟨3, "%k"⟩ (.var ⟨1, "k"⟩) (.letin ⟨4, "_"⟩ (.assert (.binop .lt (.var ⟨3, "%k"⟩) (.int 32))) (.binop .shr (.var ⟨0, "x"⟩) (.var ⟨3, "%k"⟩)))) (.letin ⟨9, "c"⟩ (.letin ⟨6, "%k"⟩ (.var ⟨1, "k"⟩) (.letin ⟨7, "_"⟩ (.assert (.binop .lt (.var ⟨6, "%k"⟩) (.int 32))) (.letin ⟨8, "%c"⟩ (.binop .mod (.binop .add (.binop .mod (.binop .shl (.var ⟨0, "x"⟩) (.var ⟨6, "%k"⟩)) (.int 4294967296)) (.int 4294967296)) (.int 4294967296)) (.ite (.binop .le (.var ⟨8, "%c"⟩) (.int 2147483647)) (.var ⟨8, "%c"⟩) (.binop .sub (.var ⟨8, "%c"⟩) (.int 4294967296)))))) (.letin ⟨10, "d"⟩ (.binop .bor (.var ⟨0, "x"⟩) (.int 7)) (.letin ⟨12, "e"⟩ (.binop .bxor (.var ⟨0, "x"⟩) (.letin ⟨11, "%c"⟩ (.var ⟨1, "k"⟩) (.ite (.binop .le (.var ⟨11, "%c"⟩) (.int 2147483647)) (.var ⟨11, "%c"⟩) (.binop .sub (.var ⟨11, "%c"⟩) (.int 4294967296))))) (.letin ⟨16, "g"⟩ (.binop .band (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨0, "x"⟩) (.int 2000)) (.letin ⟨13, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨-5, "%r"⟩ (.binop .sub (.letin ⟨14, "%c"⟩ (.var ⟨1, "k"⟩) (.ite (.binop .le (.var ⟨14, "%c"⟩) (.int 2147483647)) (.var ⟨14, "%c"⟩) (.binop .sub (.var ⟨14, "%c"⟩) (.int 4294967296)))) (.int 8)) (.letin ⟨15, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))) (.letin ⟨17, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨2, "a"⟩)) (.binop .le (.var ⟨2, "a"⟩) (.int 255)) (.bool false))) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨5, "b"⟩)) (.binop .le (.var ⟨5, "b"⟩) (.int 1000)) (.bool false))) (.letin ⟨19, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨9, "c"⟩)) (.binop .le (.var ⟨9, "c"⟩) (.int 8000)) (.bool false))) (.letin ⟨20, "_"⟩ (.assert (.ite (.binop .le (.int 7) (.var ⟨10, "d"⟩)) (.binop .le (.var ⟨10, "d"⟩) (.int 1023)) (.bool false))) (.letin ⟨21, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨12, "e"⟩)) (.binop .le (.var ⟨12, "e"⟩) (.int 1023)) (.bool false))) (.letin ⟨23, "_"⟩ (.assert (.ite (.binop .le (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 0) (.int 2048)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨16, "g"⟩)) (.binop .le (.var ⟨16, "g"⟩) (.int 2047)) (.bool false))) (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.var ⟨2, "a"⟩) (.var ⟨5, "b"⟩)) (.letin ⟨24, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨9, "c"⟩)) (.letin ⟨25, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨10, "d"⟩)) (.letin ⟨26, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨12, "e"⟩)) (.letin ⟨27, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.var ⟨16, "g"⟩)) (.letin ⟨28, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))))))))))))
  ρ := []
  spec := f₂₉_spec

/-- The result of `f` is an integer. -/
theorem f₂₉_gives : f₂₉_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [f₂₉_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `f`. If the proof fails, write one by hand. -/
theorem f₂₉_body : f₂₉_fn.BodyOk .none [f₂₉_fn] := by
  vc_unsupported

/-- `f` meets its contract: every call of `f` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem f₂₉_correct : f₂₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [f₂₉_fn]) (.cons .nil f₂₉_body) (by simp)

/-- The contract of `shift`. -/
def shift₃₄_spec : FunSpec := {
    pre := fun
      | [arg0], _ => ∃ (k₃₁ : Int), arg0 = .int k₃₁ ∧ (isUInt32 k₃₁) ∧ (k₃₁ ≤ 32)
      | _, _ => False
    post := fun
      | [arg0], μ, res, μ' => ∃ (k₃₁ : Int) («%result₃₅» : Int), μ <+: μ' ∧ arg0 = .int k₃₁ ∧ res = .int «%result₃₅» ∧ (isUInt32 «%result₃₅»)
      | _, _, _, _ => False }

/-- `let shift k = ...`, with its contract. -/
def shift₃₄_fn : RecFun where
  name := ⟨34, "shift"⟩
  recursive := false
  x := ⟨31, "k"⟩
  body := (.letin ⟨32, "%k"⟩ (.var ⟨31, "k"⟩) (.letin ⟨33, "_"⟩ (.assert (.binop .lt (.var ⟨32, "%k"⟩) (.int 32))) (.binop .mod (.binop .add (.binop .mod (.binop .shl (.int 1) (.var ⟨32, "%k"⟩)) (.int 4294967296)) (.int 4294967296)) (.int 4294967296))))
  ρ := [(⟨29, "f"⟩, f₂₉_fn.clos)]
  spec := shift₃₄_spec

/-- The result of `shift` is an integer. -/
theorem shift₃₄_gives : shift₃₄_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [shift₃₄_spec] at h
  split at h
  · obtain ⟨_, r, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `shift`. If the proof fails, write one by hand. -/
theorem shift₃₄_body : shift₃₄_fn.BodyOk .none [shift₃₄_fn, f₂₉_fn] := by
  vc_unsupported

/-- `shift` meets its contract: every call of `shift` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem shift₃₄_correct : shift₃₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [shift₃₄_fn, f₂₉_fn]) (.cons (.cons .nil f₂₉_body) shift₃₄_body) (by simp)

/-- The contract of `rotate`. -/
def rotate₄₃_spec : FunSpec := {
    pre := fun
      | [arg0, arg1], _ => ∃ (u₃₆ : Int) (k₃₇ : Int), arg0 = .int u₃₆ ∧ arg1 = .int k₃₇ ∧ (isUInt32 u₃₆) ∧ (isUInt32 k₃₇)
      | _, _ => False
    post := fun
      | [arg0, arg1], μ, res, μ' => ∃ (u₃₆ : Int) (k₃₇ : Int) (result : Int), μ <+: μ' ∧ arg0 = .int u₃₆ ∧ arg1 = .int k₃₇ ∧ res = .int result ∧ (isUInt32 result)
      | _, _, _, _ => False }

/-- `let rotate u k = ...`, without a contract: it gets the empty contract. Its proof
    says that `rotate` doesn't fail on integers. -/
def rotate₄₃_fn : RecFun where
  name := ⟨43, "rotate"⟩
  recursive := false
  x := ⟨36, "u"⟩
  rest := [⟨37, "k"⟩]
  body := (.binop .bor (.letin ⟨38, "%k"⟩ (.var ⟨37, "k"⟩) (.letin ⟨39, "_"⟩ (.assert (.binop .lt (.var ⟨38, "%k"⟩) (.int 32))) (.binop .mod (.binop .add (.binop .mod (.binop .shl (.var ⟨36, "u"⟩) (.var ⟨38, "%k"⟩)) (.int 4294967296)) (.int 4294967296)) (.int 4294967296)))) (.letin ⟨41, "%k"⟩ (.letin ⟨-5, "%r"⟩ (.binop .sub (.int 32) (.var ⟨37, "k"⟩)) (.letin ⟨40, "_"⟩ (.assert (.ite (.binop .le (.int 0) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 4294967295)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨42, "_"⟩ (.assert (.binop .lt (.var ⟨41, "%k"⟩) (.int 32))) (.binop .shr (.var ⟨36, "u"⟩) (.var ⟨41, "%k"⟩)))))
  ρ := [(⟨34, "shift"⟩, shift₃₄_fn.clos), (⟨29, "f"⟩, f₂₉_fn.clos)]
  spec := rotate₄₃_spec

/-- The result of `rotate` is an integer. -/
theorem rotate₄₃_gives : rotate₄₃_spec.Gives .int := by
  intro vs μ v μ' h
  simp only [rotate₄₃_spec] at h
  split at h
  · obtain ⟨_, _, r, _, _, _, hr, _⟩ := h
    exact ⟨r, hr⟩
  · exact h.elim

/-- The proof obligation of `rotate`. If the proof fails, write one by hand. -/
theorem rotate₄₃_body : rotate₄₃_fn.BodyOk .none [rotate₄₃_fn, shift₃₄_fn, f₂₉_fn] := by
  vc_unsupported

/-- `rotate` meets its contract: every call of `rotate` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem rotate₄₃_correct : rotate₄₃_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [rotate₄₃_fn, shift₃₄_fn, f₂₉_fn]) (.cons (.cons (.cons .nil f₂₉_body) shift₃₄_body) rotate₄₃_body) (by simp)

/-- The proof obligation of the top-level expression `(let r = ((rotate 2147483649) 4) in (let r = (r lxor 3) in (let r = ((((r lsl 1) mod 4294967296) + 4294967296) mod 4294967296) in (let %r = ((let %r = ((let %r = (((f 1000) 3) + (let %c = (shift 4) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (let %c = (r land 255) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) - 9000) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [rotate₄₃_fn, shift₃₄_fn, f₂₉_fn] (.letin ⟨44, "r"⟩ (.app (.app (.var ⟨43, "rotate"⟩) (.int 2147483649)) (.int 4)) (.letin ⟨45, "r"⟩ (.binop .bxor (.var ⟨44, "r"⟩) (.int 3)) (.letin ⟨46, "r"⟩ (.binop .mod (.binop .add (.binop .mod (.binop .shl (.var ⟨45, "r"⟩) (.int 1)) (.int 4294967296)) (.int 4294967296)) (.int 4294967296)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.app (.var ⟨29, "f"⟩) (.int 1000)) (.int 3)) (.letin ⟨47, "%c"⟩ (.app (.var ⟨34, "shift"⟩) (.int 4)) (.ite (.binop .le (.var ⟨47, "%c"⟩) (.int 2147483647)) (.var ⟨47, "%c"⟩) (.binop .sub (.var ⟨47, "%c"⟩) (.int 4294967296))))) (.letin ⟨48, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨49, "%c"⟩ (.binop .band (.var ⟨46, "r"⟩) (.int 255)) (.ite (.binop .le (.var ⟨49, "%c"⟩) (.int 2147483647)) (.var ⟨49, "%c"⟩) (.binop .sub (.var ⟨49, "%c"⟩) (.int 4294967296))))) (.letin ⟨50, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 9000)) (.letin ⟨51, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))) (fun _ _ => True) [(⟨43, "rotate"⟩, rotate₄₃_fn.clos), (⟨34, "shift"⟩, shift₃₄_fn.clos), (⟨29, "f"⟩, f₂₉_fn.clos)] μ := by
  vc_unsupported

/-- The top-level expression `(let r = ((rotate 2147483649) 4) in (let r = (r lxor 3) in (let r = ((((r lsl 1) mod 4294967296) + 4294967296) mod 4294967296) in (let %r = ((let %r = ((let %r = (((f 1000) 3) + (let %c = (shift 4) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) + (let %c = (r land 255) in (if (%c <= 2147483647) then %c else (%c - 4294967296)))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) - 9000) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨44, "r"⟩ (.app (.app (.var ⟨43, "rotate"⟩) (.int 2147483649)) (.int 4)) (.letin ⟨45, "r"⟩ (.binop .bxor (.var ⟨44, "r"⟩) (.int 3)) (.letin ⟨46, "r"⟩ (.binop .mod (.binop .add (.binop .mod (.binop .shl (.var ⟨45, "r"⟩) (.int 1)) (.int 4294967296)) (.int 4294967296)) (.int 4294967296)) (.letin ⟨-5, "%r"⟩ (.binop .sub (.letin ⟨-5, "%r"⟩ (.binop .add (.letin ⟨-5, "%r"⟩ (.binop .add (.app (.app (.var ⟨29, "f"⟩) (.int 1000)) (.int 3)) (.letin ⟨47, "%c"⟩ (.app (.var ⟨34, "shift"⟩) (.int 4)) (.ite (.binop .le (.var ⟨47, "%c"⟩) (.int 2147483647)) (.var ⟨47, "%c"⟩) (.binop .sub (.var ⟨47, "%c"⟩) (.int 4294967296))))) (.letin ⟨48, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.letin ⟨49, "%c"⟩ (.binop .band (.var ⟨46, "r"⟩) (.int 255)) (.ite (.binop .le (.var ⟨49, "%c"⟩) (.int 2147483647)) (.var ⟨49, "%c"⟩) (.binop .sub (.var ⟨49, "%c"⟩) (.int 4294967296))))) (.letin ⟨50, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩))) (.int 9000)) (.letin ⟨51, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))))) (fun _ _ => True) [(⟨43, "rotate"⟩, rotate₄₃_fn.clos), (⟨34, "shift"⟩, shift₃₄_fn.clos), (⟨29, "f"⟩, f₂₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [rotate₄₃_fn, shift₃₄_fn, f₂₉_fn]) (.cons (.cons (.cons .nil f₂₉_body) shift₃₄_body) rotate₄₃_body) (top1_wp μ)
