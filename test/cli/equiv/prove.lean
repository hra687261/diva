import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let clamp x lo hi = ...`, with its contract. -/
def clamp₁₁_fn : RecFun where
  name := ⟨11, "clamp"⟩
  recursive := false
  x := ⟨8, "x"⟩
  rest := [⟨9, "lo"⟩, ⟨10, "hi"⟩]
  body := (.ite (.binop .lt (.var ⟨8, "x"⟩) (.var ⟨9, "lo"⟩)) (.var ⟨9, "lo"⟩) (.ite (.binop .gt (.var ⟨8, "x"⟩) (.var ⟨10, "hi"⟩)) (.var ⟨10, "hi"⟩) (.var ⟨8, "x"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0, arg1, arg2], _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ (lo₉ ≤ hi₁₀)
      | _, _ => False
    post := fun
      | [arg0, arg1, arg2], _, res, _ => ∃ (x₈ : Int) (lo₉ : Int) (hi₁₀ : Int) (r₁₂ : Int), arg0 = .int x₈ ∧ arg1 = .int lo₉ ∧ arg2 = .int hi₁₀ ∧ res = .int r₁₂ ∧ ((lo₉ ≤ r₁₂) ∧ (r₁₂ ≤ hi₁₀))
      | _, _, _, _ => False }

/-- The proof obligation of `clamp`. If the proof fails, write one by hand. -/
theorem clamp₁₁_body : clamp₁₁_fn.BodyOk .none [clamp₁₁_fn] := by
  intro va0 va1 va2 μ ⟨x₈, lo₉, hi₁₀, hva0, hva1, hva2, hpre⟩
  subst hva0 hva1 hva2
  simp [clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc] at hpre ⊢
  all_goals split_omega

/-- `clamp` meets its contract: every call of `clamp` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem clamp₁₁_correct : clamp₁₁_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [clamp₁₁_fn]) (.cons .nil clamp₁₁_body) (by simp)

/-- `twice`, which has no contract. -/
def twice₁₄_val : Value := .clos [] ⟨13, "x"⟩ (.binop .add (.var ⟨13, "x"⟩) (.var ⟨13, "x"⟩)) [(⟨11, "clamp"⟩, clamp₁₁_fn.clos)]

/-- The proof obligation of the top-level expression `(((clamp 5) 0) 10)`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [clamp₁₁_fn] (.app (.app (.app (.var ⟨11, "clamp"⟩) (.int 5)) (.int 0)) (.int 10)) (fun _ _ => True) [(⟨14, "twice"⟩, twice₁₄_val), (⟨11, "clamp"⟩, clamp₁₁_fn.clos)] μ := by
  simp [twice₁₄_val, clamp₁₁_fn, wp, wpList, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV, Value.elems, fieldV, setFieldV, and_assoc]
  all_goals split_omega

/-- The top-level expression `(((clamp 5) 0) 10)` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.app (.app (.app (.var ⟨11, "clamp"⟩) (.int 5)) (.int 0)) (.int 10)) (fun _ _ => True) [(⟨14, "twice"⟩, twice₁₄_val), (⟨11, "clamp"⟩, clamp₁₁_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [clamp₁₁_fn]) (.cons .nil clamp₁₁_body) (top1_wp μ)
