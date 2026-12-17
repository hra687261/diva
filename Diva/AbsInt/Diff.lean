import Diva.AbsInt.Rel
import Diva.AbsInt.Domain
import Diva.Core.Ast

/-!
# Differences between integers (a `Relation`)

The fact `a - b ∈ d`, for `d` in any `NumDomain` `D`: with intervals, these are zones. The
propagators are transitivity and the flip `b - a ∈ -d`. The analysis gets such facts from
`let`s and from the conditions of `if`s, about names and lengths of arrays (`Term`).
-/

namespace Diva.AbsInt

open AbsDomain NumDomain

/-- The fact `a - b ∈ d`. -/
structure Diff (T D : Type) where
  a : T
  b : T
  d : D

namespace Diff
variable {T D : Type} [DecidableEq T] [NumDomain D]

instance : Relation (Diff T D) T Int where
  holds v f := γ f.d (v f.a - v f.b)
  terms f := [f.a, f.b]
  implies f g := f.a = g.a && f.b = g.b && leq f.d g.d
  merge f g := if f.a = g.a && f.b = g.b then some ⟨f.a, f.b, meet f.d g.d⟩ else none
  trivial f := f.a = f.b && leq (const 0) f.d
  implies_sound {v f g} h hf := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, hd⟩ := h
    rw [← ha, ← hb]
    exact leq_sound hf hd
  merge_sound {v f g k} h hf hg := by
    split at h
    · rename_i hab
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
      cases h
      show γ (meet f.d g.d) (v f.a - v f.b)
      rw [← hab.1, ← hab.2] at hg
      exact meet_sound hf hg
    · cases h
  trivial_sound {v f} h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, hd⟩ := h
    show γ f.d (v f.a - v f.b)
    rw [hab, Int.sub_self]
    exact leq_sound (const_sound 0) hd

/-- Transitivity: `a - b ∈ d` and `b - c ∈ e` give `a - c ∈ d + e`. -/
def trans : Propagator (Diff T D) T Int where
  run fs := fs.flatMap fun f => fs.filterMap fun g =>
    if f.b = g.a then some ⟨f.a, g.b, add f.d g.d⟩ else none
  sound v fs h f hf := by
    simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq] at hf
    obtain ⟨g, hg, k, hk, heq, rfl⟩ := hf
    have h1 : γ g.d (v g.a - v g.b) := h g hg
    have h2 : γ k.d (v k.a - v k.b) := h k hk
    show γ (add g.d k.d) (v g.a - v k.b)
    have hs := add_sound h1 h2
    rw [← heq] at hs
    have e : v g.a - v g.b + (v g.b - v k.b) = v g.a - v k.b := by omega
    rwa [e] at hs

/-- The flip: `a - b ∈ d` gives `b - a ∈ 0 - d`. -/
def flip : Propagator (Diff T D) T Int where
  run fs := fs.map fun f => ⟨f.b, f.a, sub (const 0) f.d⟩
  sound v fs h f hf := by
    simp only [List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    have h1 : γ g.d (v g.a - v g.b) := h g hg
    show γ (sub (const 0) g.d) (v g.b - v g.a)
    have hs := sub_sound (const_sound 0) h1
    rwa [Int.zero_sub, Int.neg_sub] at hs

/-- The propagators of differences. -/
def propagators : List (Propagator (Diff T D) T Int) := [trans, flip]

/-- `a - b ≤ k`. -/
def le (a b : T) (k : Int) : Diff T D := ⟨a, b, (assumeLe (top : D) (const k)).1⟩

/-- `a - b = k`. -/
def eq (a b : T) (k : Int) : Diff T D := ⟨a, b, const k⟩

end Diff

/-! ## The facts of the analysis -/

/-- What a fact of the analysis is about: the integer named `x`, or the length of the array
    named `x`. -/
inductive Term where
  | var (x : Var)
  | len (x : Var)
  deriving DecidableEq

/-- `e` as a term plus a constant, through `+` and `-` of constants and `let`s. `env` gives
    the names bound by these `let`s. -/
def termOf (env : List (Var × Term × Int)) : Expr → Option (Term × Int)
  | .var y => some ((env.lookup y).getD (.var y, 0))
  | .len (.var y) => some (.len y, 0)
  | .binop .add a (.int n) | .binop .add (.int n) a => (termOf env a).map fun (t, d) => (t, d + n)
  | .binop .sub a (.int n) => (termOf env a).map fun (t, d) => (t, d - n)
  | .letin y e1 e2 =>
    match termOf env e1 with
    | some r => termOf ((y, r) :: env) e2
    | none => termOf env e2
  | _ => none

variable {D : Type} [NumDomain D]

/-- The fact that `x = e` gives, if `e` is a term plus a constant. -/
def letFacts (x : Var) (e : Expr) : List (Diff Term D) :=
  match termOf [] e with
  | some (t, d) => [Diff.eq (.var x) t d]
  | none => []

/-- The facts that `c` gives when it is `b`: a comparison of two terms plus constants, or
    `c₁ && c₂` (`if c₁ then c₂ else false`) when it is true. -/
def condFacts : Expr → Bool → List (Diff Term D)
  | .binop op l r, b =>
    match termOf [] l, termOf [] r with
    | some (x, d), some (y, e) =>
      -- `x + d op y + e`, as `x - y ≤ k`, `y - x ≤ k` or `x - y = k`
      match op, b with
      | .le, true | .gt, false => [Diff.le x y (e - d)]
      | .lt, true | .ge, false => [Diff.le x y (e - d - 1)]
      | .le, false | .gt, true => [Diff.le y x (d - e - 1)]
      | .lt, false | .ge, true => [Diff.le y x (d - e)]
      | .eq, true => [Diff.eq x y (e - d)]
      | _, _ => []
    | _, _ => []
  | .ite c₁ c₂ (.bool false), true => condFacts c₁ true ++ condFacts c₂ true
  | _, _ => []

end Diva.AbsInt
