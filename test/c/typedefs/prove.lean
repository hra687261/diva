import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

/-- `let next a = ...`, with its contract. -/
def next₈_fn : RecFun where
  name := ⟨8, "next"⟩
  recursive := false
  x := ⟨6, "a"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨6, "a"⟩) (.int 1)) (.letin ⟨7, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := []
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₆ : Int), arg0 = .int a₆ ∧ (isSInt32 a₆) ∧ (a₆ < 100)
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₆ : Int) (result₉ : Int), arg0 = .int a₆ ∧ res = .int result₉ ∧ (isSInt32 result₉) ∧ (result₉ = (a₆ + 1))
      | _, _, _, _ => False }

/-- The proof obligation of `next`. If the proof fails, write one by hand. -/
theorem next₈_body : next₈_fn.BodyOk .none [next₈_fn] := by
  intro va μ ⟨a₆, hva, hpre⟩
  subst hva
  simp [next₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `next` meets its contract: every call of `next` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem next₈_correct : next₈_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [next₈_fn]) (.cons .nil next₈_body) (by simp)

/-- `first`, which has no contract. -/
def first₁₆_val : Value := .clos [] ⟨10, "p"⟩ (.letin ⟨15, "x"⟩ (.ctorCase (.var ⟨10, "p"⟩) ⟨14, "%2"⟩ ⟨11, "%l"⟩ (.matchList (.var ⟨11, "%l"⟩) (.assert (.bool false)) ⟨12, "%h"⟩ ⟨13, "_"⟩ (.var ⟨12, "%h"⟩)) (.assert (.bool false))) (.var ⟨15, "x"⟩)) [(⟨8, "next"⟩, next₈_fn.clos)]

/-- `let twice a = ...`, with its contract. -/
def twice₁₉_fn : RecFun where
  name := ⟨19, "twice"⟩
  recursive := false
  x := ⟨17, "a"⟩
  body := (.letin ⟨4, "%r"⟩ (.binop .mul (.int 2) (.var ⟨17, "a"⟩)) (.letin ⟨18, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩)))
  ρ := [(⟨16, "first"⟩, first₁₆_val), (⟨8, "next"⟩, next₈_fn.clos)]
  spec := {
    pre := fun
      | [arg0], _ => ∃ (a₁₇ : Int), arg0 = .int a₁₇ ∧ (isSInt32 a₁₇) ∧ (((0 - 1000) < a₁₇) ∧ (a₁₇ < 1000))
      | _, _ => False
    post := fun
      | [arg0], _, res, _ => ∃ (a₁₇ : Int) (result₂₀ : Int), arg0 = .int a₁₇ ∧ res = .int result₂₀ ∧ (isSInt32 result₂₀) ∧ (result₂₀ = (2 * a₁₇))
      | _, _, _, _ => False }

/-- The proof obligation of `twice`. If the proof fails, write one by hand. -/
theorem twice₁₉_body : twice₁₉_fn.BodyOk .none [twice₁₉_fn, next₈_fn] := by
  intro va μ ⟨a₁₇, hva, hpre⟩
  subst hva
  simp [twice₁₉_fn, first₁₆_val, next₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV] at hpre ⊢
  all_goals split_omega

/-- `twice` meets its contract: every call of `twice` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem twice₁₉_correct : twice₁₉_fn.Meets :=
  RecFun.meets_of_verified (S := .none) (Γ := [twice₁₉_fn, next₈_fn]) (.cons (.cons .nil next₈_body) twice₁₉_body) (by simp)

/-- The proof obligation of the top-level expression `(let small = (((255 mod 256) + 256) mod 256) in (let small = ((((let %r = (small + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) mod 256) + 256) mod 256) in (let t = (twice 4) in (let p = (%2 ((next t) :: (3 :: []))) in (let %r = ((match p with %2 %l -> (match %l with [] -> (assert false) | %h :: _ -> %h) | _ -> (assert false)) + (match p with %2 %l -> (match %l with [] -> (assert false) | _ :: %l -> (match %l with [] -> (assert false) | %h :: _ -> %h)) | _ -> (assert false))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top1_wp (μ : Store) :
    wp .none [twice₁₉_fn, next₈_fn] (.letin ⟨21, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨23, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨21, "small"⟩) (.int 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨24, "t"⟩ (.app (.var ⟨19, "twice"⟩) (.int 4)) (.letin ⟨25, "p"⟩ (.ctor ⟨14, "%2"⟩ (.cons (.app (.var ⟨8, "next"⟩) (.var ⟨24, "t"⟩)) (.cons (.int 3) .nil))) (.letin ⟨4, "%r"⟩ (.binop .add (.ctorCase (.var ⟨25, "p"⟩) ⟨14, "%2"⟩ ⟨26, "%l"⟩ (.matchList (.var ⟨26, "%l"⟩) (.assert (.bool false)) ⟨27, "%h"⟩ ⟨28, "_"⟩ (.var ⟨27, "%h"⟩)) (.assert (.bool false))) (.ctorCase (.var ⟨25, "p"⟩) ⟨14, "%2"⟩ ⟨29, "%l"⟩ (.matchList (.var ⟨29, "%l"⟩) (.assert (.bool false)) ⟨30, "_"⟩ ⟨31, "%l"⟩ (.matchList (.var ⟨31, "%l"⟩) (.assert (.bool false)) ⟨32, "%h"⟩ ⟨33, "_"⟩ (.var ⟨32, "%h"⟩))) (.assert (.bool false)))) (.letin ⟨34, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))) (fun _ _ => True) [(⟨19, "twice"⟩, twice₁₉_fn.clos), (⟨16, "first"⟩, first₁₆_val), (⟨8, "next"⟩, next₈_fn.clos)] μ := by
  simp [twice₁₉_fn, first₁₆_val, next₈_fn, wp, BinOp.denote, Value.isBool, Value.isList, Value.length, Value.lengthNat, Value.isProperList, Value.isCtor, List.lookup, callEnv, RecFun.clos, allocV, getV, setV, lenV, derefV, assignV]
  all_goals split_omega

/-- The top-level expression `(let small = (((255 mod 256) + 256) mod 256) in (let small = ((((let %r = (small + 1) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r)) mod 256) + 256) mod 256) in (let t = (twice 4) in (let p = (%2 ((next t) :: (3 :: []))) in (let %r = ((match p with %2 %l -> (match %l with [] -> (assert false) | %h :: _ -> %h) | _ -> (assert false)) + (match p with %2 %l -> (match %l with [] -> (assert false) | _ :: %l -> (match %l with [] -> (assert false) | %h :: _ -> %h)) | _ -> (assert false))) in (let _ = (assert (if (-2147483648 <= %r) then (%r <= 2147483647) else false)) in %r))))))` runs without error. -/
theorem top1_safe (μ : Store) : Holds (.letin ⟨21, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.int 255) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨23, "small"⟩ (.binop .mod (.binop .add (.binop .mod (.letin ⟨4, "%r"⟩ (.binop .add (.var ⟨21, "small"⟩) (.int 1)) (.letin ⟨22, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))) (.int 256)) (.int 256)) (.int 256)) (.letin ⟨24, "t"⟩ (.app (.var ⟨19, "twice"⟩) (.int 4)) (.letin ⟨25, "p"⟩ (.ctor ⟨14, "%2"⟩ (.cons (.app (.var ⟨8, "next"⟩) (.var ⟨24, "t"⟩)) (.cons (.int 3) .nil))) (.letin ⟨4, "%r"⟩ (.binop .add (.ctorCase (.var ⟨25, "p"⟩) ⟨14, "%2"⟩ ⟨26, "%l"⟩ (.matchList (.var ⟨26, "%l"⟩) (.assert (.bool false)) ⟨27, "%h"⟩ ⟨28, "_"⟩ (.var ⟨27, "%h"⟩)) (.assert (.bool false))) (.ctorCase (.var ⟨25, "p"⟩) ⟨14, "%2"⟩ ⟨29, "%l"⟩ (.matchList (.var ⟨29, "%l"⟩) (.assert (.bool false)) ⟨30, "_"⟩ ⟨31, "%l"⟩ (.matchList (.var ⟨31, "%l"⟩) (.assert (.bool false)) ⟨32, "%h"⟩ ⟨33, "_"⟩ (.var ⟨32, "%h"⟩))) (.assert (.bool false)))) (.letin ⟨34, "_"⟩ (.assert (.ite (.binop .le (.int (-2147483648)) (.var ⟨4, "%r"⟩)) (.binop .le (.var ⟨4, "%r"⟩) (.int 2147483647)) (.bool false))) (.var ⟨4, "%r"⟩))))))) (fun _ _ => True) [(⟨19, "twice"⟩, twice₁₉_fn.clos), (⟨16, "first"⟩, first₁₆_val), (⟨8, "next"⟩, next₈_fn.clos)] μ :=
  Holds.of_wp (S := .none) (Γ := [twice₁₉_fn, next₈_fn]) (.cons (.cons .nil next₈_body) twice₁₉_body) (top1_wp μ)
