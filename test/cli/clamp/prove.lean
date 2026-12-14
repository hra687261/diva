import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clamp x = ...`, with its contract. -/
def clamp₈_fn : RecFun where
  name := ⟨8, "clamp"⟩
  recursive := false
  x := ⟨7, "x"⟩
  body := (.ite (.binop .lt (.var ⟨7, "x"⟩) (.int 0)) (.int 0) (.ite (.binop .gt (.var ⟨7, "x"⟩) (.int 100)) (.int 100) (.var ⟨7, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (x₇ : Int), arg0 = .int x₇ ∧ True
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (x₇ : Int) (r₉ : Int), arg0 = .int x₇ ∧ res = .int r₉ ∧ ((r₉ ≥ 0) ∧ (r₉ ≤ 100))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₈_body : clamp₈_fn.BodyOk .none [clamp₈_fn] := by
  intro va μ ⟨x₇, hva, hpre⟩
  subst hva
  simp [clamp₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₈_correct : clamp₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₈_fn]) (.cons .nil clamp₈_body) (by simp)

/-- The proof obligation of the top-level expression `(clamp 150)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [clamp₈_fn] (.app (.var ⟨8, "clamp"⟩) (.int 150)) (fun _ _ => True) [(⟨8, "clamp"⟩, clamp₈_fn.clos)] μ := by
  simp [clamp₈_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(clamp 150)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.var ⟨8, "clamp"⟩) (.int 150)) (fun _ _ => True) [(⟨8, "clamp"⟩, clamp₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [clamp₈_fn]) (.cons .nil clamp₈_body) (top1_wp μ)
