import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₁₀_fn : RecFun where
  name := ⟨10, "clamp"⟩
  recursive := false
  x := ⟨7, "x"⟩
  rest := [⟨8, "lo"⟩, ⟨9, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨7, "x"⟩) (.var ⟨8, "lo"⟩)) (.var ⟨8, "lo"⟩) (.ite (.binop .gt (.var ⟨7, "x"⟩) (.var ⟨9, "hi"⟩)) (.var ⟨9, "hi"⟩) (.var ⟨7, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₇ : Int) (lo₈ : Int) (hi₉ : Int), arg0 = .int x₇ ∧ arg1 = .int lo₈ ∧ arg2 = .int hi₉ ∧ (lo₈ ≤ hi₉)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₇ : Int) (lo₈ : Int) (hi₉ : Int) (r₁₁ : Int), arg0 = .int x₇ ∧ arg1 = .int lo₈ ∧ arg2 = .int hi₉ ∧ res = .int r₁₁ ∧ ((lo₈ ≤ r₁₁) ∧ (r₁₁ ≤ hi₉))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₁₀_body : clamp₁₀_fn.BodyOk .none [clamp₁₀_fn] := by
  intro va0 va1 va2 μ ⟨x₇, lo₈, hi₉, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁₀_correct : clamp₁₀_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁₀_fn]) (.cons .nil clamp₁₀_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₁₃_val : Value := .clos [] ⟨12, "x"⟩ (.binop .add (.var ⟨12, "x"⟩) (.var ⟨12, "x"⟩)) [(⟨10, "clamp"⟩, clamp₁₀_fn.clos)]

/-- The proof obligation of the top-level expression `(((clamp 5) 0) 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [clamp₁₀_fn] (.app (.app (.app (.var ⟨10, "clamp"⟩) (.int 5)) (.int 0)) (.int 10)) (fun _ _ => True) [(⟨13, "twice"⟩, twice₁₃_val), (⟨10, "clamp"⟩, clamp₁₀_fn.clos)] μ := by
  simp [twice₁₃_val, clamp₁₀_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(((clamp 5) 0) 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.app (.var ⟨10, "clamp"⟩) (.int 5)) (.int 0)) (.int 10)) (fun _ _ => True) [(⟨13, "twice"⟩, twice₁₃_val), (⟨10, "clamp"⟩, clamp₁₀_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [clamp₁₀_fn]) (.cons .nil clamp₁₀_body) (top1_wp μ)
