import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let dec n = ...`, with its contract. -/
def dec₂_fn : RecFun where
  name := ⟨2, "dec"⟩
  recursive := false
  x := ⟨0, "n"⟩
  body := (.letin ⟨-5, "%r"⟩ (.binop .sub (.var ⟨0, "n"⟩) (.int 1)) (.letin ⟨1, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨-5, "%r"⟩)) (.binop .le (.var ⟨-5, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨-5, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₀ : Int), arg0 = .int n₀ ∧ (isSInt32 n₀) ∧ (n₀ > 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₀ : Int) (result₃ : Int), arg0 = .int n₀ ∧ res = .int result₃ ∧ (isSInt32 result₃) ∧ (result₃ = (n₀ - 1))
      | _, _, _, _ => False }

/-- The proof obligation of `dec`. If the proof fails, write one by hand. -/
theorem dec₂_body : dec₂_fn.BodyOk .none [dec₂_fn] := by
  intro va μ ⟨n₀, hva, hpre⟩
  subst hva
  apply Vc.vc_body [⟨0, "n"⟩] (fun result₃ : Int => (isSInt32 result₃) ∧ (result₃ = (n₀ - 1)))
    (.allTmp (.eq (.tmp 0) (.sub (.var ⟨0, "n"⟩) (.lit 1))) (.allTmp (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.iff (.not (.eq (.tmp 1) (.lit 0))) (.le (.tmp 0) (.lit 2147483647)))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) (.iff (.not (.eq (.tmp 1) (.lit 0))) .ff))) (.and (.and (.and .tt (.and .tt .tt)) (.and (.and (.and (.and .tt (.and .tt .tt)) (.and (.imp (.le (.lit (-2147483648)) (.tmp 0)) (.and .tt (.and .tt .tt))) (.imp (.not (.le (.lit (-2147483648)) (.tmp 0))) .tt))) (.not (.eq (.tmp 1) (.lit 0)))) .tt)) (.app 0 [(.tmp 0)]))))
    (by decide +kernel) rfl (fun r h => .intro n₀ (.intro r (⟨rfl, rfl, h⟩)))
  kernel_show (∀ t0 : Int, (t0 = (n₀ - (1 : Int))) → (∀ t1 : Int, ((((-2147483648 : Int) ≤ t0) → ((¬ (t1 = (0 : Int))) ↔ (t0 ≤ (2147483647 : Int)))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → ((¬ (t1 = (0 : Int))) ↔ False))) → (((True ∧ (True ∧ True)) ∧ ((((True ∧ (True ∧ True)) ∧ ((((-2147483648 : Int) ≤ t0) → (True ∧ (True ∧ True))) ∧ ((¬ ((-2147483648 : Int) ≤ t0)) → True))) ∧ (¬ (t1 = (0 : Int)))) ∧ True)) ∧ (isSInt32 t0) ∧ (t0 = (n₀ - 1)))))
  try simp only [isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, isUInt32, isUInt64] at hpre ⊢
  all_goals split_omega

/-- `dec` meets its contract: every call of `dec` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem dec₂_correct : dec₂_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [dec₂_fn]) (.cons .nil dec₂_body) (by simp)

/-- The functions of `let rec even and odd`: the name, the parameter and the
    body of each one. -/
def even₄_group : Group := [
  (⟨4, "even"⟩, ⟨6, "n"⟩, (.ite (.binop .eq (.var ⟨6, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨5, "odd"⟩) (.app (.var ⟨2, "dec"⟩) (.var ⟨6, "n"⟩))))),
  (⟨5, "odd"⟩, ⟨8, "n"⟩, (.ite (.binop .eq (.var ⟨8, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨4, "even"⟩) (.app (.var ⟨2, "dec"⟩) (.var ⟨8, "n"⟩)))))]

/-- `let rec even n = ...`, with its contract. -/
def even₄_fn : RecFun where
  name := ⟨4, "even"⟩
  recursive := true
  x := ⟨6, "n"⟩
  body := (.ite (.binop .eq (.var ⟨6, "n"⟩) (.int 0)) (.int 1) (.app (.var ⟨5, "odd"⟩) (.app (.var ⟨2, "dec"⟩) (.var ⟨6, "n"⟩))))
  ρ := [(⟨2, "dec"⟩, dec₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₆ : Int), arg0 = .int n₆ ∧ (isSInt32 n₆) ∧ (n₆ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₆ : Int) (result₇ : Int), arg0 = .int n₆ ∧ res = .int result₇ ∧ (isSInt32 result₇)
      | _, _, _, _ => False }
  group := even₄_group

/-- `let rec odd n = ...`, with its contract. -/
def odd₅_fn : RecFun where
  name := ⟨5, "odd"⟩
  recursive := true
  x := ⟨8, "n"⟩
  body := (.ite (.binop .eq (.var ⟨8, "n"⟩) (.int 0)) (.int 0) (.app (.var ⟨4, "even"⟩) (.app (.var ⟨2, "dec"⟩) (.var ⟨8, "n"⟩))))
  ρ := [(⟨2, "dec"⟩, dec₂_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (n₈ : Int), arg0 = .int n₈ ∧ (isSInt32 n₈) ∧ (n₈ ≥ 0)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (n₈ : Int) (result₉ : Int), arg0 = .int n₈ ∧ res = .int result₉ ∧ (isSInt32 result₉)
      | _, _, _, _ => False }
  group := even₄_group

/-- The proof obligation of `even`. If the proof fails, write one by hand. -/
theorem even₄_body : even₄_fn.BodyOk .none [even₄_fn, odd₅_fn, dec₂_fn] := by
  intro va μ ⟨n₆, hva, hpre⟩
  subst hva
  simp [odd₅_fn, even₄_fn, even₄_group, dec₂_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- The proof obligation of `odd`. If the proof fails, write one by hand. -/
theorem odd₅_body : odd₅_fn.BodyOk .none [even₄_fn, odd₅_fn, dec₂_fn] := by
  intro va μ ⟨n₈, hva, hpre⟩
  subst hva
  simp [odd₅_fn, even₄_fn, even₄_group, dec₂_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `even` meets its contract: every call of `even` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem even₄_correct : even₄_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₄_fn, odd₅_fn, dec₂_fn]) (.group [even₄_fn, odd₅_fn] [dec₂_fn] (.cons .nil dec₂_body) ⟨even₄_body, odd₅_body, trivial⟩) (by simp)

/-- `odd` meets its contract: every call of `odd` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem odd₅_correct : odd₅_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [even₄_fn, odd₅_fn, dec₂_fn]) (.group [even₄_fn, odd₅_fn] [dec₂_fn] (.cons .nil dec₂_body) ⟨even₄_body, odd₅_body, trivial⟩) (by simp)

/-- The proof obligation of the top-level expression `(even 4)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [even₄_fn, odd₅_fn, dec₂_fn] (.app (.var ⟨4, "even"⟩) (.int 4)) (fun _ _ => True) [(⟨4, "even"⟩, even₄_fn.clos), (⟨5, "odd"⟩, odd₅_fn.clos), (⟨2, "dec"⟩, dec₂_fn.clos)] μ := by
  simp [odd₅_fn, even₄_fn, even₄_group, dec₂_fn, wp, wpList, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(even 4)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨4, "even"⟩) (.int 4)) (fun _ _ => True) [(⟨4, "even"⟩, even₄_fn.clos), (⟨5, "odd"⟩, odd₅_fn.clos), (⟨2, "dec"⟩, dec₂_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [even₄_fn, odd₅_fn, dec₂_fn]) (.group [even₄_fn, odd₅_fn] [dec₂_fn] (.cons .nil dec₂_body) ⟨even₄_body, odd₅_body, trivial⟩) (top1_wp μ)
