import Diva.AbsInt.Aeval

/-!
# Hint inference (untrusted)

Finds the hints that `aeval` checks: each parameter's precondition and each
recursive function's result. Nothing here is proved: `aeval` checks every hint, so a
wrong one only costs precision.

`claims ext H σ e` lists what each hint must cover, in one pass of the optimistic
analysis under `H`. With `ext`, this analysis is the one of `aevalExt`, which also
analyses arrays, refs, exceptions and the elements of lists. Without `ext`, it is the
one of the checker `aeval`, so the hints are those that the checker can confirm: `cert`
and `opt` use them. The claims are:
- `(x, a)`: an argument `a` passed to a function of parameter `x`;
- `($f, r)`: the result `r` of the body of `f`, assuming `H`'s claims;
- `(!s, v)`: a value `v` written to a ref or an array of the allocation site `s`, and
  `(!s.length, n)`: the length `n` of an array created at `s`.

`up` grows the hints from `⊥`, with widening, until they cover all their claims.
`down` then shrinks them back to their claims, as long as they still cover them,
which recovers some of what widening lost.

Hints are keyed by `Var`. The frontend gives every name its own `Var` (`Resolve`), so
each parameter and each recursive function gets its own hint.

For a call `f a`, `a` becomes a claim on the parameter of the function called, when
the code shows that function (`callee`). In `g b a`, `b` is a claim on `g`'s first
parameter and `a` on its second. Otherwise `a` is not recorded, and the checker
gives `top` for the call if `a` is not in the precondition.
-/

namespace Diva.AbsInt

open AbsDomain

variable {A : Type} [NumDomain A]

/-- The parameters of the nested `fun`s at the start of `b`.
    For `fun y -> fun z -> e` it gives `[y, z]`. If `b` is not a `fun`, it gives `[]`. -/
def lamParams : Expr → List Var
  | .lam y b => y :: lamParams b
  | _ => []

/-- Each variable bound to a function known from the code, with its parameters
    (`[]`: a variable bound to anything else). -/
abbrev Callees := List (Var × List Var)

/-- The parameters `f` has not received yet: for `let rec g x y = ...`, `g` gives
    `[x, y]` and `g b` gives `[y]`. `[]` if the code doesn't show which function `f`
    is (e.g. `f` is a parameter). -/
def callee (C : Callees) : Expr → List Var
  | .lam x b => x :: lamParams b
  | .var f => (C.lookup f).getD []
  -- A call `f b`. The argument `b` goes to the first parameter in `callee C f`.
  -- The other parameters in that list still have no argument. `drop 1` keeps them.
  | .app f _ => (callee C f).drop 1
  | _ => []

/-- `lastRes` without checking the hints (`aevalM true`): the value of `e` for
    `fun y -> fun z -> e`. -/
def lastResOpt (ext : Bool) (H : Hints A) (σ : AEnv A) (b : Expr) : Flat A :=
  lastResOf b (aevalM true ext H σ b)

mutual

/-- What each hint must cover, in one pass over `e`. It goes where the optimistic
    analysis goes, with the same environments. -/
def claims (ext : Bool) (H : Hints A) (C : Callees) (σ : AEnv A) : Expr → List (HintKey × Flat A)
  | .binop _ a b | .cons a b => claims ext H C σ a ++ claims ext H C σ b
  | .matchList s n x xs c =>
    let vs := aevalM true ext H σ s
    claims ext H C σ s ++
      (if vs.mayBeNilI then claims ext H C σ n else []) ++
      (if vs.headsI.leq Flat.bot then []
       else claims ext H ((xs, []) :: (x, []) :: C)
         ((xs, vs.tailsI) :: (x, AVal.ofFlat vs.headsI) :: σ) c)
  | .letin x e1 e2 =>
    claims ext H C σ e1 ++
      ((σ.afterAssert e1).map fun σ' =>
        claims ext H ((x, callee C e1) :: C) ((x, aevalM true ext H σ e1) :: σ') e2).getD []
  | .lam x b => claims ext H ((x, []) :: C) ((x, AVal.ofFlat (H.param x)) :: σ) b
  | .app f a =>
    let arg := match callee C f with
      | x :: _ => [(.param x, (aevalM true ext H σ a).flat)]
      | [] => []
    arg ++ claims ext H C σ f ++ claims ext H C σ a
  | .letrec f x b e2 =>
    -- `f`'s summary, as the analysis gives it
    let S : Summary A := (aevalM true ext H σ (.letrec f x b (.var f))).sum.getD
      ⟨H.param x, restPres H b, H.result f, false, Flat.ctorV⟩
    let σb := (x, AVal.ofFlat S.pre) :: (f, AVal.summary S) :: σ
    let Cb := (x, []) :: (f, x :: lamParams b) :: C
    (.result f, lastResOpt ext H σb b) :: claims ext H Cb σb b ++
      claims ext H ((f, x :: lamParams b) :: C) ((f, AVal.summary S) :: σ) e2
  | .ite c t e =>
    let ac := aevalM true ext H σ c
    claims ext H C σ c ++
      (if ac.tt then ((σ.assume c true).map (claims ext H C · t)).getD [] else []) ++
      (if ac.ff then ((σ.assume c false).map (claims ext H C · e)).getD [] else [])
  -- a value written to the store: a claim on the contents of each site written to
  | .ref site v => (.cell site, (aevalM true ext H σ v).flat) :: claims ext H C σ v
  | .alloc site n v =>
    (.cell site, (aevalM true ext H σ v).flat) ::
      (.len site, (aevalM true ext H σ n).flat) ::
        claims ext H C σ n ++ claims ext H C σ v
  | .assign r v =>
    let av := (aevalM true ext H σ v).flat
    ((aevalM true ext H σ r).refs.map (.cell ·, av)) ++ claims ext H C σ r ++ claims ext H C σ v
  | .set a i v =>
    let av := (aevalM true ext H σ v).flat
    ((aevalM true ext H σ a).arrs.map (.cell ·, av)) ++ claims ext H C σ a ++
      claims ext H C σ i ++ claims ext H C σ v
  | .deref a | .len a | .listLen a | .assert a | .raise a => claims ext H C σ a
  | .get a i => claims ext H C σ a ++ claims ext H C σ i
  -- `C v`: the claims of `v`
  | .ctor _ v => claims ext H C σ v
  | .tryw a k h =>
    let ea := raisesM true ext H σ a
    claims ext H C σ a ++
      (if ea.leq Flat.bot then [] else claims ext H ((k, []) :: C) ((k, AVal.ofFlat ea) :: σ) h)
  | .ctorCase s c x h m =>
    let vs := aevalM true ext H σ s
    claims ext H C σ s ++
      (if vs.mayBeCtor c then claims ext H ((x, []) :: C) (hitEnv σ s vs c x) h else []) ++
      (if vs.mayBeOtherCtor c then claims ext H C (σ.bind s (vs.withoutCtor c)) m else [])
  | .letand f x b r =>
    -- the functions of the group, as the analysis binds them, and their parameters
    let σg := letandEnv true ext H σ f x b r
    let Cg := (ExprOf.letand f x b r).group.1.map (fun (g, y, c) => (g, y :: lamParams c)) ++ C
    let σb := (x, AVal.ofFlat (H.param x)) :: σg
    (.result f, lastResOpt ext H σb b) :: claims ext H ((x, []) :: Cg) σb b ++
      chainClaims ext H Cg σg r
  | .int _ | .bool _ | .unit | .var _ | .nil => []

/-- The claims of the other functions of a group, whose chain goes on with `e`
    (`ExprOf.group`), then those of the code after the group. `C` and `σ` have the
    functions of the group. -/
def chainClaims (ext : Bool) (H : Hints A) (C : Callees) (σ : AEnv A) :
    Expr → List (HintKey × Flat A)
  | .letand g y c r =>
    let σb := (y, AVal.ofFlat (H.param y)) :: σ
    (.result g, lastResOpt ext H σb c) :: claims ext H ((y, []) :: C) σb c ++
      chainClaims ext H C σ r
  | .letrec g y c e2 =>
    let σb := (y, AVal.ofFlat (H.param y)) :: σ
    (.result g, lastResOpt ext H σb c) :: claims ext H ((y, []) :: C) σb c ++
      claims ext H C σ e2
  | _ => []

end

/-- The hint keys of `e`: its parameters, the result of each recursive function, and for
    each allocation site, its contents and, for an array, its lengths. -/
def hintKeys : Expr → List HintKey
  | .lam x b => .param x :: hintKeys b
  | .letrec f x b e2 => .param x :: .result f :: hintKeys b ++ hintKeys e2
  -- a group: the first function, then the others (`r`)
  | .letand f x b r => .param x :: .result f :: hintKeys b ++ hintKeys r
  | .app a b | .letin _ a b | .binop _ a b | .cons a b => hintKeys a ++ hintKeys b
  | .ite c t e | .matchList c t _ _ e => hintKeys c ++ hintKeys t ++ hintKeys e
  | .ref site v => .cell site :: hintKeys v
  | .alloc site n v => .cell site :: .len site :: hintKeys n ++ hintKeys v
  | .assign a b | .get a b => hintKeys a ++ hintKeys b
  | .set a i v => hintKeys a ++ hintKeys i ++ hintKeys v
  | .deref a | .len a | .listLen a | .assert a | .raise a => hintKeys a
  | .ctor _ v => hintKeys v
  | .tryw a _ h => hintKeys a ++ hintKeys h
  | .ctorCase s _ _ h m => hintKeys s ++ hintKeys h ++ hintKeys m
  | .int _ | .bool _ | .unit | .var _ | .nil => []

/-- For each key of `H`, the join of its claims. A key without claims keeps its hint in
    `H` if `keep`, else it gets `bot`: no code reaches it, such as the parameter of a
    function that nothing calls. -/
def collect (ext : Bool) (H : Hints A) (σ : AEnv A) (e : Expr) (keep : Bool := false) :
    Hints A :=
  let cs := claims ext H [] σ e
  H.map fun (k, old) =>
    match cs.filter (·.1 == k) with
    | [] => (k, if keep then old else Flat.bot)
    | ps => (k, ps.foldl (fun acc p => acc.join p.2) Flat.bot)

/-- `H`, with the hints of `fixed` replacing those of `H` for the same keys. For example,
    `pin [(x, a)] [(x, b), (y, c)] = [(x, a), (y, c)]`. The inference calls `pin` after
    each step, so the hints of `fixed` never change. The checker still checks them. -/
def pin (fixed H : Hints A) : Hints A :=
  H.map fun (k, a) => (k, (fixed.lookup k).getD a)

/-- `H` covers all its claims, except those on the keys of `fixed`. With `keep`, a key
    without claims is covered. -/
def covers (ext : Bool) (fixed H : Hints A) (σ : AEnv A) (e : Expr) (keep : Bool := false) :
    Bool :=
  (collect ext H σ e keep).all fun (k, a) =>
    (fixed.lookup k).isSome || a.leq ((H.lookup k).getD Flat.top)

/-- Grow `H` until it covers its claims (or `n` rounds pass): by joins in the first `delay`
    rounds, then with widening. The joins find the hints of claims that depend on each
    other, such as those of `x` and `y` for `f x = g (x + 1)` and `g y = f y`, before
    widening makes them `top`. The parts of the hints deeper than `depth` levels are
    forgotten, so that the hints stay finite.

    A key without claims keeps its hint: the code that would claim something on it may
    not be reached yet, because the hints of the code around it are still too small. For
    example, the parameter of a loop inside another loop gets claims only once the
    parameter of the outer loop has some values. -/
def up (ext : Bool) (fixed : Hints A) (σ : AEnv A) (e : Expr) (depth delay : Nat) : Nat → Hints A → Hints A
  | 0, H => H
  | n + 1, H =>
    if covers ext fixed H σ e (keep := true) then H
    else
      let H' := (H.zip (collect ext H σ e (keep := true))).map fun ((k, old), (_, now)) =>
        (k, (if delay > 0 then old.join now else old.widen now).trunc depth)
      up ext fixed σ e depth (delay - 1) n (pin fixed H')

/-- Shrink `H` to its claims, as long as they still cover theirs (`n` rounds). -/
def down (ext : Bool) (fixed : Hints A) (σ : AEnv A) (e : Expr) :
    Nat → Hints A → Hints A
  | 0, H => H
  | n + 1, H =>
    let H' := pin fixed (collect ext H σ e)
    if covers ext fixed H' σ e then down ext fixed σ e n H' else H

/-- The settings of the inference (`inferHints`). Each one is an option of the command
    line. -/
structure InferOptions where
  /-- How deep the hints describe the parts of lists and other ADT values. -/
  depth : Nat := 5
  /-- The most rounds of `up`, and then of `down`. -/
  rounds : Nat := 10
  /-- The first rounds of `up`, which join the claims instead of widening. -/
  delay : Nat := 3

/-- The hints for the program `e`: the values of each parameter and of each function
    result. `σ` gives the values of the variables that `e` uses without defining them.
    The hints of `fixed` (given by the user or an LLM) are used unchanged.
    A key that no code reaches, such as the parameter of a function that nothing
    calls, gets `bot`. A hint that allows any value (`top`) is left out, because
    a missing hint means `top`. `inference` holds the settings. -/
def inferHints (σ : AEnv A) (e : Expr) (fixed : Hints A := []) (ext : Bool := false)
    (inference : InferOptions := {}) : Hints A :=
  let H₀ := pin fixed ((hintKeys e).eraseDups.map (·, Flat.bot))
  let H := down ext fixed σ e inference.rounds
    (up ext fixed σ e inference.depth inference.delay inference.rounds H₀)
  H.filter fun (_, a) => !Flat.top.leq a

end Diva.AbsInt
