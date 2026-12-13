import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₉_fn : RecFun where
  name := ⟨9, "clamp"⟩
  recursive := false
  x := ⟨6, "x"⟩
  rest := [⟨7, "lo"⟩, ⟨8, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨6, "x"⟩) (.var ⟨7, "lo"⟩)) (.var ⟨7, "lo"⟩) (.ite (.binop .gt (.var ⟨6, "x"⟩) (.var ⟨8, "hi"⟩)) (.var ⟨8, "hi"⟩) (.var ⟨6, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ (lo₇ ≤ hi₈)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₆ : Int) (lo₇ : Int) (hi₈ : Int) (r₁₀ : Int), arg0 = .int x₆ ∧ arg1 = .int lo₇ ∧ arg2 = .int hi₈ ∧ res = .int r₁₀ ∧ ((lo₇ ≤ r₁₀) ∧ (r₁₀ ≤ hi₈))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₉_body : clamp₉_fn.BodyOk .none [clamp₉_fn] := by
  intro va0 va1 va2 μ ⟨x₆, lo₇, hi₈, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₉_correct : clamp₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₉_fn]) (.cons .nil clamp₉_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₁₂_val : Value := .clos [] ⟨11, "x"⟩ (.binop .add (.var ⟨11, "x"⟩) (.var ⟨11, "x"⟩)) [(⟨9, "clamp"⟩, clamp₉_fn.clos)]

/-- The proof obligation of the top-level expression `(((clamp 5) 0) 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [clamp₉_fn] (.app (.app (.app (.var ⟨9, "clamp"⟩) (.int 5)) (.int 0)) (.int 10)) (fun _ _ => True) [(⟨12, "twice"⟩, twice₁₂_val), (⟨9, "clamp"⟩, clamp₉_fn.clos)] μ := by
  simp [twice₁₂_val, clamp₉_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, recordV, fieldV, setFieldV, Value.toList?, and_assoc]
  all_goals split_omega

/-- The top-level expression `(((clamp 5) 0) 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.app (.var ⟨9, "clamp"⟩) (.int 5)) (.int 0)) (.int 10)) (fun _ _ => True) [(⟨12, "twice"⟩, twice₁₂_val), (⟨9, "clamp"⟩, clamp₉_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [clamp₉_fn]) (.cons .nil clamp₉_body) (top1_wp μ)
