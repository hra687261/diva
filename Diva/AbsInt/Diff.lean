import Diva.AbsInt.Rel
import Diva.AbsInt.Domain
import Diva.Core.Ast

/-!
# Differences between integers (a `Relation`)

The fact `a - b ∈ d`, for `d` in any `NumDomain` `D`: with intervals, these are zones. Two
facts compose by transitivity, and the propagator is the flip `b - a ∈ -d`. The analysis gets such facts from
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
  src f := f.a
  dst f := f.b
  implies f g := f.a = g.a && f.b = g.b && leq f.d g.d
  merge f g := if f.a = g.a && f.b = g.b then some ⟨f.a, f.b, meet f.d g.d⟩ else none
  join f g := if f.a = g.a && f.b = g.b then some ⟨f.a, f.b, AbsDomain.join f.d g.d⟩ else none
  -- transitivity: `a - b ∈ d` and `b - c ∈ e` give `a - c ∈ d + e`
  compose f g := if f.b = g.a then some ⟨f.a, g.b, add f.d g.d⟩ else none
  trivial f := f.a = f.b && leq (const 0) f.d
  empty f := leq f.d bot || (f.a = f.b && !(cmpEq (const 0) f.d).1)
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
  join_sound {v f g k} h hfg := by
    split at h
    · rename_i hab
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
      cases h
      show γ (AbsDomain.join f.d g.d) (v f.a - v f.b)
      rcases hfg with hf | hg
      · exact join_sound_l hf
      · rw [← hab.1, ← hab.2] at hg
        exact join_sound_r hg
    · cases h
  compose_sound {v f g k} h hf hg := by
    split at h
    · rename_i hb
      cases h
      show γ (add f.d g.d) (v f.a - v g.b)
      have hs := add_sound hf hg
      rw [← hb] at hs
      have e : v f.a - v f.b + (v f.b - v g.b) = v f.a - v g.b := by omega
      rwa [e] at hs
    · cases h
  trivial_sound {v f} h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, hd⟩ := h
    show γ f.d (v f.a - v f.b)
    rw [hab, Int.sub_self]
    exact leq_sound (const_sound 0) hd
  empty_sound {v f} h hf := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    change γ f.d (v f.a - v f.b) at hf
    rcases h with hb | ⟨hab, hne⟩
    · exact bot_sound _ (leq_sound hf hb)
    · rw [hab, Int.sub_self] at hf
      have := (cmpEq_sound (const_sound 0) hf).1 rfl
      rw [hne] at this
      cases this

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
def propagators : List (Propagator (Diff T D) T Int) := [flip]

/-- `a - b ≤ k`. -/
def le (a b : T) (k : Int) : Diff T D := ⟨a, b, (assumeLe (top : D) (const k)).1⟩

/-- `a - b = k`. -/
def eq (a b : T) (k : Int) : Diff T D := ⟨a, b, const k⟩

end Diff

/-! ## The facts of the analysis -/

/-- What a fact of the analysis is about: the integer named `x`, the length of the array named
    `x`, or `0`. A fact `t - zero ∈ d` says that `t` is in `d`, so chains of facts also carry
    the intervals of the terms through the differences. -/
inductive Term where
  | var (x : Var)
  | len (x : Var)
  | zero
  deriving DecidableEq

/-- `t` is about the name `x`. -/
def Term.mentions (x : Var) : Term → Bool
  | .var y | .len y => y == x
  | .zero => false

/-- `e` as a term plus a constant (a constant is `zero` plus itself), through `+` and `-` of
    constants and `let`s. `env` gives the names bound by these `let`s: `none` if the value of the
    name is not a term. Such a name is not the name outside the `let`, so it gives no term. -/
def termOf (env : List (Var × Option (Term × Int))) : Expr → Option (Term × Int)
  | .int k => some (.zero, k)
  | .var y => (env.lookup y).getD (some (.var y, 0))
  | .len (.var y) => if (env.lookup y).isSome then none else some (.len y, 0)
  | .binop .add a (.int n) | .binop .add (.int n) a => (termOf env a).map fun (t, d) => (t, d + n)
  | .binop .sub a (.int n) => (termOf env a).map fun (t, d) => (t, d - n)
  | .letin y e1 e2 => termOf ((y, termOf env e1) :: env) e2
  | _ => none

/-- Terms that connect facts (`Relation.connected`): all but `zero`. -/
def Term.links : Term → Bool
  | .zero => false
  | _ => true

/-- `t` isn't a length. The value of a length needs the store, so the proved checker keeps
    only the facts without one (`Diff.noLen`). -/
def Term.noLen : Term → Bool
  | .len _ => false
  | _ => true

variable {D : Type} [NumDomain D]

/-- `f` relates two terms, neither of them `zero`. The others are intervals, which the
    environment of the analysis already has (`termFact` gives them back). -/
def Diff.between (f : Diff Term D) : Bool := f.a.links && f.b.links

/-- `f` has no length (`Term.noLen`). -/
def Diff.noLen (f : Diff Term D) : Bool := f.a.noLen && f.b.noLen

/-- The fact that `x = e` gives, if `e` is a term plus a constant, not about `x`: in
    `let x = x + 1`, the two `x` are not the same. -/
def letFacts (x : Var) (e : Expr) : List (Diff Term D) :=
  match termOf [] e with
  | some (t, d) => if t.mentions x then [] else [Diff.eq (.var x) t d]
  | none => []

/-- A bound on a difference: `≤ k`, `= k` or `≠ k`. -/
inductive Goal.Bound where
  | le (k : Int)
  | eq (k : Int)
  | ne (k : Int)

/-- What a condition says: `a - b` is within `bound`. -/
structure Goal where
  a : Term
  b : Term
  bound : Goal.Bound

/-- The fact that `g` holds. -/
def Goal.fact (g : Goal) : Diff Term D :=
  match g.bound with
  | .le k => Diff.le g.a g.b k
  | .eq k => Diff.eq g.a g.b k
  -- every value but `k`
  | .ne k => ⟨g.a, g.b, (assumeNe top (const k)).1⟩

/-- `g` holds whatever the values: `a` and `b` are the same term, and `0` is within the bound. -/
def Goal.trivial (g : Goal) : Bool :=
  g.a = g.b && match g.bound with
    | .le k => decide (0 ≤ k)
    | .eq k => k == 0
    | .ne k => k != 0

/-- The fact `f` gives `g`: it is about the same terms, and none of its values is out of the
    bound. -/
def Goal.decides (g : Goal) (f : Diff Term D) : Bool :=
  f.a = g.a && f.b = g.b && match g.bound with
    | .le k => !(cmpLe f.d (const k)).2
    | .eq k => !(cmpEq f.d (const k)).2
    | .ne k => !(cmpEq f.d (const k)).1

/-- What `c` says when it is `b`: a comparison of two terms plus constants, or `c₁ && c₂`
    (`if c₁ then c₂ else false`) when it is true. -/
def condGoals : Expr → Bool → List Goal
  | .binop op l r, b =>
    match termOf [] l, termOf [] r with
    | some (x, d), some (y, e) =>
      -- `x + d op y + e`, as `x - y ≤ k`, `y - x ≤ k`, `x - y = k` or `x - y ≠ k`
      match op, b with
      | .le, true | .gt, false => [⟨x, y, .le (e - d)⟩]
      | .lt, true | .ge, false => [⟨x, y, .le (e - d - 1)⟩]
      | .le, false | .gt, true => [⟨y, x, .le (d - e - 1)⟩]
      | .lt, false | .ge, true => [⟨y, x, .le (d - e)⟩]
      | .eq, true | .ne, false => [⟨x, y, .eq (e - d)⟩]
      | .eq, false | .ne, true => [⟨x, y, .ne (e - d)⟩]
      | _, _ => []
    | _, _ => []
  | .ite c₁ c₂ (.bool false), true => condGoals c₁ true ++ condGoals c₂ true
  | _, _ => []

/-- The facts that `c` gives when it is `b` (`condGoals`). -/
def condFacts (c : Expr) (b : Bool) : List (Diff Term D) := (condGoals c b).map Goal.fact

/-- The goals that say exactly that `c` is true, if `c` is a comparison of two terms plus
    constants, or `c₁ && c₂` of such (`condGoals`). -/
def exactGoals : Expr → Option (List Goal)
  | .ite c₁ c₂ (.bool false) => do
    let a ← exactGoals c₁
    let b ← exactGoals c₂
    pure (a ++ b)
  | c@(.binop ..) =>
    match condGoals c true with
    | [] => none
    | gs => some gs
  | _ => none

end Diva.AbsInt
