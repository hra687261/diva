import Diva.AbsInt.Rel
import Diva.AbsInt.Domain
import Diva.Core.Ast

/-!
# Octagons: differences between signed integers (a `Relation`)

A fact `a - b ∈ d` says that the difference of two terms is in `d` (any `NumDomain`). A term
can be negated, so `x - (-y) ∈ d` says `x + y ∈ d`. With intervals, these are octagons, in
the encoding of Miné (2006). The analysis gets facts from `let`s and `if` conditions. Two
facts chain: `a - b ∈ d` and `b - c ∈ e` give `a - c ∈ d + e`.
-/

namespace Diva.AbsInt

open AbsDomain NumDomain

/-- Terms with a zero, of value `0`: its own negation (`Signed.neg`). -/
class HasZero (T : Type) where
  isZero : T → Bool

/-- The term `t` with a sign: `t` if `pos`, else `-t`. -/
structure Signed (T : Type) where
  t : T
  pos : Bool := true
  deriving DecidableEq

namespace Signed
variable {T : Type} [HasZero T]

/-- `-n`. The zero has no sign. -/
def neg (n : Signed T) : Signed T := if HasZero.isZero n.t then n else ⟨n.t, !n.pos⟩

/-- The value of `n`, from the values `v` of the terms. -/
def val (v : T → Int) (n : Signed T) : Int :=
  if HasZero.isZero n.t then 0 else if n.pos then v n.t else -v n.t

/-- `v` on the signed terms, without their signs: `Relation.holds` puts the signs back. -/
def lift (v : T → Int) (n : Signed T) : Int := v n.t

theorem val_neg (v : T → Int) (n : Signed T) : val v n.neg = -val v n := by
  obtain ⟨t, pos⟩ := n
  unfold val neg
  cases hz : HasZero.isZero t <;> cases pos <;> simp [hz]

@[simp] theorem neg_t (n : Signed T) : n.neg.t = n.t := by
  unfold neg
  split <;> rfl

theorem neg_neg (n : Signed T) : n.neg.neg = n := by
  obtain ⟨t, pos⟩ := n
  unfold neg
  cases hz : HasZero.isZero t <;> simp [hz]

end Signed

/-- The fact `a - b ∈ d`. -/
structure Diff (T D : Type) where
  a : T
  b : T
  d : D

namespace Diff
variable {T D : Type} [DecidableEq T] [HasZero T] [NumDomain D]

/-- The form of `f` that goes from `s`, if `s` is one of its terms or their negations. The
    flip `b - a ∈ 0 - d` and the change of signs `(-b) - (-a) ∈ d` say the same as `f`
    (coherence, Miné 2006): a fact is kept in one form. -/
def orient (f : Diff (Signed T) D) (s : Signed T) : Option (Diff (Signed T) D) :=
  if f.a = s then some f
  else if f.b = s then some ⟨f.b, f.a, sub (const 0) f.d⟩
  else if f.b.neg = s then some ⟨f.b.neg, f.a.neg, f.d⟩
  else if f.a.neg = s then some ⟨f.a.neg, f.b.neg, sub (const 0) f.d⟩
  else none

theorem orient_sound {w : T → Int} {f g : Diff (Signed T) D} {s : Signed T}
    (h : orient f s = some g) (hf : γ f.d (Signed.val w f.a - Signed.val w f.b)) :
    γ g.d (Signed.val w g.a - Signed.val w g.b) := by
  unfold orient at h
  split at h
  · cases h
    exact hf
  split at h
  · cases h
    have hs := sub_sound (const_sound 0) hf
    rwa [Int.zero_sub, Int.neg_sub] at hs
  split at h
  · cases h
    rw [Signed.val_neg, Signed.val_neg, show ∀ x y : Int, -x - -y = y - x by omega]
    exact hf
  split at h
  · cases h
    have hs := sub_sound (const_sound 0) hf
    rw [Signed.val_neg, Signed.val_neg, show ∀ x y : Int, -x - -y = 0 - (x - y) by omega]
    exact hs
  · cases h

theorem orient_a {f g : Diff (Signed T) D} {s : Signed T} (h : orient f s = some g) : g.a = s := by
  unfold orient at h
  repeat (split at h; · cases h; assumption)
  cases h

/-- A form of `f` (`orient`) has the terms of `f`, without their signs, in some order. -/
theorem orient_t {f g : Diff (Signed T) D} {s : Signed T} (h : orient f s = some g) :
    (g.a.t = f.a.t ∧ g.b.t = f.b.t) ∨ (g.a.t = f.b.t ∧ g.b.t = f.a.t) := by
  unfold orient at h
  repeat (split at h; · cases h; simp)
  cases h

instance [Hashable T] : Relation (Diff (Signed T) D) (Signed T) Int where
  holds v f := γ f.d (Signed.val (fun t => v ⟨t, true⟩) f.a - Signed.val (fun t => v ⟨t, true⟩) f.b)
  src f := f.a
  dst f := f.b
  -- `b` first: in `reach`, all facts have the same `a`
  implies f g := f.b = g.b && f.a = g.a && leq f.d g.d
  -- `g` in the form of `f` (`orient`), if it is about the same pair
  merge f g := (orient g f.a).bind fun g =>
    if g.b = f.b then some ⟨f.a, f.b, meet f.d g.d⟩ else none
  join f g := (orient g f.a).bind fun g =>
    if g.b = f.b then some ⟨f.a, f.b, AbsDomain.join f.d g.d⟩ else none
  -- transitivity: `a - b ∈ d` and `b - c ∈ e` give `a - c ∈ d + e`
  compose f g := if f.b = g.a then some ⟨f.a, g.b, add f.d g.d⟩ else none
  orient := orient
  trivial f := f.a = f.b && leq (const 0) f.d
  empty f := leq f.d bot || (f.a = f.b && !(cmpEq (const 0) f.d).1)
  -- the terms without their signs, in any order: the forms of `orient` have the same key
  key f := hash f.a.t + hash f.b.t
  join_key {f g h} hj := by
    obtain ⟨g', ho, hj⟩ := Option.bind_eq_some_iff.mp hj
    split at hj
    · rename_i hb
      have ha := orient_a ho
      show hash f.a.t + hash f.b.t = hash g.a.t + hash g.b.t
      rw [← ha, ← hb]
      rcases orient_t ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, UInt64.add_comm]
    · cases hj
  termKey s := hash s.t
  about f s := f.a == s || f.b == s || f.b.neg == s || f.a.neg == s
  about_orient f s := by
    unfold orient
    by_cases h1 : f.a = s <;> by_cases h2 : f.b = s <;> by_cases h3 : f.b.neg = s <;>
      by_cases h4 : f.a.neg = s <;> simp [h1, h2, h3, h4]
  orient_key {f s g} ho := by
    show hash s.t = hash f.a.t ∨ hash s.t = hash f.b.t
    rw [← orient_a ho]
    rcases orient_t ho with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact .inl (congrArg hash h1)
    · exact .inr (congrArg hash h1)
  implies_sound {v f g} h hf := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb, ha⟩, hd⟩ := h
    rw [← ha, ← hb]
    exact leq_sound hf hd
  merge_sound {v f g k} h hf hg := by
    obtain ⟨g', ho, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hb
      cases h
      have hg' := orient_sound ho hg
      rw [orient_a ho, hb] at hg'
      exact meet_sound hf hg'
    · cases h
  join_sound {v f g k} h hfg := by
    obtain ⟨g', ho, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hb
      cases h
      rcases hfg with hf | hg
      · exact join_sound_l hf
      · have hg' := orient_sound ho hg
        rw [orient_a ho, hb] at hg'
        exact join_sound_r hg'
    · cases h
  compose_sound {v f g k} h hf hg := by
    split at h
    · rename_i hb
      cases h
      show γ (add f.d g.d) _
      have hs := add_sound hf hg
      rw [← hb] at hs
      generalize Signed.val _ f.a = x, Signed.val _ f.b = y, Signed.val _ g.b = z at hs ⊢
      have e : x - y + (y - z) = x - z := by omega
      rwa [e] at hs
    · cases h
  orient_sound h hf := orient_sound h hf
  trivial_sound {v f} h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, hd⟩ := h
    show γ f.d _
    rw [hab, Int.sub_self]
    exact leq_sound (const_sound 0) hd
  empty_sound {v f} h hf := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    change γ f.d _ at hf
    rcases h with hb | ⟨hab, hne⟩
    · exact bot_sound _ (leq_sound hf hb)
    · rw [hab, Int.sub_self] at hf
      have := (cmpEq_sound (const_sound 0) hf).1 rfl
      rw [hne] at this
      cases this

/-- `a - b ≤ k`. -/
def le (a b : T) (k : Int) : Diff T D := ⟨a, b, (assumeLe (top : D) (const k)).1⟩

/-- `a - b = k`. -/
def eq (a b : T) (k : Int) : Diff T D := ⟨a, b, const k⟩

end Diff

/-! ## The facts of the analysis -/

/-- What a fact of the analysis is about: the integer named `x`, the length of the array named
    `x`, the integer or the length of the array at the path `p` of fields of the record `x`
    (`x.1.0` has the path `[1, 0]`), or `0`. A fact `t - zero ∈ d` says that `t` is in `d`, so
    chains of facts also carry the intervals of the terms through the differences. -/
inductive Term where
  | var (x : Var)
  | len (x : Var)
  | field (x : Var) (p : List Nat)
  | fieldLen (x : Var) (p : List Nat)
  | zero
  deriving DecidableEq, Hashable

/-- `t` is about the name `x`. -/
def Term.mentions (x : Var) : Term → Bool
  | .var y | .len y | .field y _ | .fieldLen y _ => y == x
  | .zero => false

/-- `t` as a name, a path of fields and whether it is a length: `x.1.0` and the length of
    the array `x.1.0` are `(x, [1, 0], false)` and `(x, [1, 0], true)`. -/
def Term.view : Term → Option (Var × List Nat × Bool)
  | .var x => some (x, [], false)
  | .len x => some (x, [], true)
  | .field x p => some (x, p, false)
  | .fieldLen x p => some (x, p, true)
  | .zero => none

/-- The integer at the path `p` of fields of `x`, or with `l` the length of the array there
    (`Term.view`). -/
def Term.at (x : Var) (p : List Nat) (l : Bool) : Term :=
  match p, l with
  | [], false => .var x
  | [], true => .len x
  | p, false => .field x p
  | p, true => .fieldLen x p

/-- The same term for `x`, if `t` is a length or a field in `y.q`, the path `q` of fields of `y`.
    For `let x = y.q`, where both name the same record or array. -/
def Term.rename (y : Var) (q : List Nat) (x : Var) : Term → Option Term
  | .len z => if z == y && q.isEmpty then some (.len x) else none
  | .field z p =>
    if z == y && q.isPrefixOf p && p.length > q.length then some (Term.at x (p.drop q.length) false)
    else none
  | .fieldLen z p => if z == y && q.isPrefixOf p then some (Term.at x (p.drop q.length) true) else none
  | .var _ | .zero => none

/-- Terms that connect facts (`Relation.connected`): all but `zero`. -/
def Term.links : Term → Bool
  | .zero => false
  | _ => true

/-- `t` is a name or `0`: the proved checker keeps only the facts on such terms
    (`Diff.noLen`). A length needs the store, and a field the records. -/
def Term.noLen : Term → Bool
  | .var _ | .zero => true
  | _ => false

instance : HasZero Term := ⟨fun t => !t.links⟩

@[simp] theorem Term.isZero_var (x : Var) : HasZero.isZero (Term.var x) = false := rfl
@[simp] theorem Term.isZero_len (x : Var) : HasZero.isZero (Term.len x) = false := rfl
@[simp] theorem Term.isZero_field (x : Var) (p : List Nat) :
    HasZero.isZero (Term.field x p) = false := rfl
@[simp] theorem Term.isZero_fieldLen (x : Var) (p : List Nat) :
    HasZero.isZero (Term.fieldLen x p) = false := rfl
@[simp] theorem Term.isZero_zero : HasZero.isZero Term.zero = true := rfl

/-- A term with a sign: what the facts relate. -/
abbrev Node := Signed Term

namespace Signed

/-- The name `x`. -/
def var (x : Var) : Node := ⟨.var x, true⟩

/-- The length of the array named `x`. -/
def len (x : Var) : Node := ⟨.len x, true⟩

/-- `0`. -/
def zero : Node := ⟨.zero, true⟩

/-- `n` is about the name `x`. -/
def mentions (x : Var) (n : Node) : Bool := n.t.mentions x

/-- `n` connects facts: it isn't `zero` (`Term.links`). -/
def links (n : Node) : Bool := n.t.links

/-- `n` is a name or `0` (`Term.noLen`). -/
def noLen (n : Node) : Bool := n.t.noLen

end Signed

/-- `e` as a name and a path of fields: `x.1.0` is `(x, [1, 0])`. -/
def pathOf : Expr → Option (Var × List Nat)
  | .var y => some (y, [])
  | .field e i => (pathOf e).map fun (y, p) => (y, p ++ [i])
  | _ => none

/-- The name outside the `let`s of `env` that the name `y` is: `y` if `env` doesn't bind it,
    `z` if it binds it to `z`. -/
def rootIn (env : List (Var × Option (List Node × Int))) (y : Var) : Option Var :=
  match env.lookup y with
  | none => some y
  | some (some ([⟨.var z, true⟩], 0)) => some z
  | _ => none

/-- `e` as a sum of signed terms plus a constant, through `+`, `-` and `let`s. `env` gives the
    names bound by these `let`s: `none` if the value of the name is not a sum. Such a name is
    not the name outside the `let`, so it gives no sum. -/
def sumOf (env : List (Var × Option (List Node × Int))) : Expr → Option (List Node × Int)
  | .int k => some ([], k)
  | .var y => (env.lookup y).getD (some ([.var y], 0))
  | .len (.var y) => if (env.lookup y).isSome then none else some ([.len y], 0)
  | .len (.field e i) => (pathOf e).bind fun (y, p) =>
    (rootIn env y).map fun z => ([⟨.fieldLen z (p ++ [i]), true⟩], 0)
  | .field e i => (pathOf e).bind fun (y, p) =>
    (rootIn env y).map fun z => ([⟨.field z (p ++ [i]), true⟩], 0)
  | .binop .add a b => (sumOf env a).bind fun (xs, d) =>
    (sumOf env b).map fun (ys, k) => (xs ++ ys, d + k)
  | .binop .sub a b => (sumOf env a).bind fun (xs, d) =>
    (sumOf env b).map fun (ys, k) => (xs ++ ys.map Signed.neg, d - k)
  | .letin y e1 e2 => sumOf ((y, sumOf env e1) :: env) e2
  | _ => none

/-- `e` as a signed term plus a constant (`sumOf`). A constant is `zero` plus itself. -/
def termOf (e : Expr) : Option (Node × Int) :=
  match sumOf [] e with
  | some ([], d) => some (.zero, d)
  | some ([t], d) => some (t, d)
  | _ => none

variable {D : Type} [NumDomain D]

/-- `f` is only on names and `0` (`Term.noLen`). -/
def Diff.noLen (f : Diff Node D) : Bool := f.a.noLen && f.b.noLen

/-- `f` relates two terms, neither of them `zero`, or has a length. The others are intervals of
    names, which the environment of the analysis already has (`termFact` gives them back). -/
def Diff.between (f : Diff Node D) : Bool := f.a.links && f.b.links || !f.noLen

/-- The fact that `x = e` gives, if `e` is a term plus a constant, not about `x`: in
    `let x = x + 1`, the two `x` are not the same. -/
def letFacts (x : Var) (e : Expr) : List (Diff Node D) :=
  match termOf e with
  | some (t, d) => if t.mentions x then [] else [Diff.eq (.var x) t d]
  | none => []

/-- A bound on a difference: `≤ k`, `= k` or `≠ k`. -/
inductive Goal.Bound where
  | le (k : Int)
  | eq (k : Int)
  | ne (k : Int)

/-- What a condition says: `a - b` is within `bound`. -/
structure Goal where
  a : Node
  b : Node
  bound : Goal.Bound

/-- The fact that `g` holds. -/
def Goal.fact (g : Goal) : Diff Node D :=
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
def Goal.decides (g : Goal) (f : Diff Node D) : Bool :=
  f.a = g.a && f.b = g.b && match g.bound with
    | .le k => !(cmpLe f.d (const k)).2
    | .eq k => !(cmpEq f.d (const k)).2
    | .ne k => !(cmpEq f.d (const k)).1


/-- `x - y`, equal to the sum of `ns` without the `zero`s, if they are at most two. -/
def pairOf (ns : List Node) : Option (Node × Node) :=
  match ns.filter (·.links) with
  | [] => some (.zero, .zero)
  | [x] => some (if x.pos then (x, .zero) else (.zero, x.neg))
  | [x, y] => some (x, y.neg)
  | _ => none

/-- What `c` says when it is `b`, inside the `let`s of `env` (`sumOf`): a comparison of sums of
    at most two signed terms plus constants (`sumOf`, `pairOf`), `not c` (`if c then false
    else true`), `c₁ && c₂` (`if c₁ then c₂ else false`) when it is true, or `c` after
    `let`s. -/
def condGoalsIn (env : List (Var × Option (List Node × Int))) : Expr → Bool → List Goal
  | .binop op l r, b =>
    match (sumOf env l).bind fun (xs, d) => (sumOf env r).bind fun (ys, e) =>
        (pairOf (xs ++ ys.map Signed.neg)).map fun (x, y) => (x, y, d, e) with
    | some (x, y, d, e) =>
      -- `x - y + d op e`, as `x - y ≤ k`, `y - x ≤ k`, `x - y = k` or `x - y ≠ k`
      match op, b with
      | .le, true | .gt, false => [⟨x, y, .le (e - d)⟩]
      | .lt, true | .ge, false => [⟨x, y, .le (e - d - 1)⟩]
      | .le, false | .gt, true => [⟨y, x, .le (d - e - 1)⟩]
      | .lt, false | .ge, true => [⟨y, x, .le (d - e)⟩]
      | .eq, true | .ne, false => [⟨x, y, .eq (e - d)⟩]
      | .eq, false | .ne, true => [⟨x, y, .ne (e - d)⟩]
      | _, _ => []
    | none => []
  | .ite c (.bool false) (.bool true), b => condGoalsIn env c !b
  | .ite c₁ c₂ (.bool false), true => condGoalsIn env c₁ true ++ condGoalsIn env c₂ true
  | .letin y e1 e2, b => condGoalsIn ((y, sumOf env e1) :: env) e2 b
  | _, _ => []

/-- What `c` says when it is `b` (`condGoalsIn`). -/
def condGoals (c : Expr) (b : Bool) : List Goal := condGoalsIn [] c b

/-- The facts that `c` gives when it is `b` (`condGoals`). -/
def condFacts (c : Expr) (b : Bool) : List (Diff Node D) := (condGoals c b).map Goal.fact

/-- The goals that say exactly that `c` is true, if `c` is a comparison of two terms plus
    constants, or `c₁ && c₂` of such, with the names of `env` bound (`condGoalsIn`). -/
def exactGoals (env : List (Var × Option (List Node × Int))) : Expr → Option (List Goal)
  | .ite c₁ c₂ (.bool false) => do
    let a ← exactGoals env c₁
    let b ← exactGoals env c₂
    pure (a ++ b)
  | c@(.binop ..) =>
    match condGoalsIn env c true with
    | [] => none
    | gs => some gs
  | _ => none

/-- A linear fact: the sum of the signed terms `ns` is at most `k`. Differences can't hold it
    when it has three terms or more. -/
structure Lin where
  ns : List Node
  k : Int
  deriving DecidableEq

/-- `ns` without its terms `0` and its pairs of a term and its opposite. -/
def cancel (ns : List Node) : List Node :=
  ns.foldl (init := []) fun acc n =>
    if !n.links then acc else if acc.contains n.neg then acc.erase n.neg else acc ++ [n]

/-- The linear facts that hold after either `ls` or `ms`: those on the same sum on both
    sides, with the larger bound. -/
def Lin.joinAll (ls ms : List Lin) : List Lin :=
  ls.filterMap fun l => (ms.find? (·.ns == l.ns)).map fun m => ⟨l.ns, max l.k m.k⟩

/-- `l` with the term `.var x` replaced by the sum `s` (`ns`, plus `d`). -/
def Lin.subst (x : Var) (s : List Node × Int) (l : Lin) : Lin :=
  let (ns, d) := s
  l.ns.foldl (init := ⟨[], l.k⟩) fun r n =>
    if n.t != .var x then { r with ns := r.ns ++ [n] }
    else if n.pos then ⟨cancel (r.ns ++ ns), r.k - d⟩
    else ⟨cancel (r.ns ++ ns.map Signed.neg), r.k + d⟩

/-- What `c` says when it is `b`, as linear facts, inside the `let`s of `env`: the comparisons
    with more than two terms, which `condGoalsIn` leaves out. -/
def condLinsIn (env : List (Var × Option (List Node × Int))) : Expr → Bool → List Lin
  | .binop op l r, b =>
    match (sumOf env l).bind fun (xs, d) => (sumOf env r).map fun (ys, e) =>
        (xs ++ ys.map Signed.neg, d, e) with
    | some (s, d, e) =>
      if (pairOf s).isSome then [] else
      -- `s + d op e`, with `s` a sum
      let s := cancel s
      let neg := s.map Signed.neg
      match op, b with
      | .le, true | .gt, false => [⟨s, e - d⟩]
      | .lt, true | .ge, false => [⟨s, e - d - 1⟩]
      | .le, false | .gt, true => [⟨neg, d - e - 1⟩]
      | .lt, false | .ge, true => [⟨neg, d - e⟩]
      | .eq, true | .ne, false => [⟨s, e - d⟩, ⟨neg, d - e⟩]
      | _, _ => []
    | none => []
  | .ite c (.bool false) (.bool true), b => condLinsIn env c !b
  | .ite c₁ c₂ (.bool false), true => condLinsIn env c₁ true ++ condLinsIn env c₂ true
  | .letin y e1 e2, b => condLinsIn ((y, sumOf env e1) :: env) e2 b
  | _, _ => []

/-- The goals that say exactly that `c` is true, as sums at most a bound: for a comparison of
    sums, or `c₁ && c₂` of such. Unlike `condLinsIn`, also those of two terms or less. -/
def exactLins (env : List (Var × Option (List Node × Int))) : Expr → Option (List Lin)
  | .ite c₁ c₂ (.bool false) => do
    let a ← exactLins env c₁
    let b ← exactLins env c₂
    pure (a ++ b)
  | .binop op l r => do
    let (xs, d) ← sumOf env l
    let (ys, e) ← sumOf env r
    let s := cancel (xs ++ ys.map Signed.neg)
    -- `s + d op e`
    match op with
    | .le => pure [⟨s, e - d⟩]
    | .lt => pure [⟨s, e - d - 1⟩]
    | .ge => pure [⟨s.map Signed.neg, d - e⟩]
    | .gt => pure [⟨s.map Signed.neg, d - e - 1⟩]
    | .eq => pure [⟨s, e - d⟩, ⟨s.map Signed.neg, d - e⟩]
    | _ => none
  | _ => none

end Diva.AbsInt
