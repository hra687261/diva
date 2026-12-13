import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let to_i8 a = ...`, with its contract. -/
def to_i8₈_fn : RecFun where
  name := ⟨8, "to_i8"⟩
  recursive := false
  x := ⟨6, "a"⟩
  body := (.letin ⟨7, "%c"⟩ (.binop .mod (.binop .add (.binop .mod (.var ⟨6, "a"⟩) (.int 256)) (.int 256)) (.int 256)) (.ite (.binop .le (.var ⟨7, "%c"⟩) (.int 127)) (.var ⟨7, "%c"⟩) (.binop .sub (.var ⟨7, "%c"⟩) (.int 256))))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₆ : Int), arg0 = .int a₆ ∧ (isSInt32 a₆) ∧ ((a₆ ≥ 128) ∧ (a₆ < 256))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₆ : Int) («%result₉» : Int), arg0 = .int a₆ ∧ res = .int «%result₉» ∧ (isSInt8 «%result₉») ∧ («%result₉» = (a₆ - 256))
      | _, _, _, _ => False }

/-- The proof obligation of `to_i8`. If the proof fails, write one by hand. -/
theorem to_i8₈_body : to_i8₈_fn.BodyOk .none [to_i8₈_fn] := by
  intro va μ ⟨a₆, hva, hpre⟩
  subst hva
  simp [to_i8₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `to_i8` meets its contract: every call of `to_i8` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem to_i8₈_correct : to_i8₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [to_i8₈_fn]) (.cons .nil to_i8₈_body) (by simp)

/-- The proof obligation of the top-level expression `(let %r = (0 - (to_i8 200)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [to_i8₈_fn] (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.app (.var ⟨8, "to_i8"⟩) (.int 200))) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨8, "to_i8"⟩, to_i8₈_fn.clos)] μ := by
  simp [to_i8₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(let %r = (0 - (to_i8 200)) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨4, "%r"⟩ (.binop .sub (.int 0) (.app (.var ⟨8, "to_i8"⟩) (.int 200))) (.letin ⟨10, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (fun _ _ => True) [(⟨8, "to_i8"⟩, to_i8₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [to_i8₈_fn]) (.cons .nil to_i8₈_body) (top1_wp μ)
