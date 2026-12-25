import Diva.AbsInt.Aeval

/-!
# Hint inference (untrusted)

Finds the hints that `aeval` checks: the range of each parameter and the result of
each recursive function. Untrusted: `aeval` checks every hint, so a wrong one only
costs precision. Hints are keyed by `Var`, so each name has its own hint (`Resolve`).

`claims` lists what each hint must cover. `up` grows the hints from `⊥`, with widening,
until they cover their claims. `down` then shrinks them while they still cover them,
which recovers some of what widening lost.

A function that isn't recursive gets one hint `.param x` per value of `x` at its calls (its
*contexts*), and one summary per context. `claims` finds them in one pass: it reads the code
after `let f = fun x -> ...` first. A recursive function keeps one hint per parameter.
-/

namespace Diva.AbsInt

open AbsDomain

variable {A : Type} [NumDomain A]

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

/-- The preconditions of `x` in `H`, the first one first. -/
def Hints.params (H : Hints A) (x : Var) : List (Flat A) := H.param x :: H.moreParams x

/-- The distinct values of `cs`, each before the values that contain it. -/
def contextsOf (cs : List (Flat A)) : List (Flat A) :=
  cs.foldl (init := []) fun acc c =>
    if acc.any fun d => c.leq d && d.leq c then acc
    else
      -- `c` goes before the first value that contains it
      let (before, after) := acc.span fun d => !c.leq d
      before ++ c :: after

/-- The contexts of `x`: those found in this pass of `claims` (`ov`), else those of `H`. -/
def contextsAt (H : Hints A) (ov : List (Var × List (Flat A))) (x : Var) : List (Flat A) :=
  (ov.lookup x).getD (H.params x)

/-- `lastRes` without checking the hints (`aevalM true`): the value of `e` for
    `fun y -> fun z -> e`. -/
def lastResOpt (ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) (b : Expr) : Flat A :=
  lastResOf b (aevalM true ext H μ σ b)

/-- What `claims` finds: a value that a hint must cover, or the arrays at a call that the
    entry of the function called must cover (`AState.entries`). -/
inductive Claim (A : Type) where
  | hint (k : HintKey) (a : Flat A)
  | entry (k : Var × Nat) (c : Contents A)
  /-- The facts at a call, at the start of the function whose last parameter is `x`
      (`AState.entryRels`), the intervals of their terms `is`, apart, and the linear facts
      `ls`. -/
  | rels (x : Var) (fs is : List (Diff Node A)) (ls : List Lin)

/-- The claims on hints of `cs`. -/
def Claim.hints (cs : List (Claim A)) : List (HintKey × Flat A) :=
  cs.filterMap fun | .hint k a => some (k, a) | _ => none

/-- The claims on entries of `cs`. -/
def Claim.entries (cs : List (Claim A)) : List ((Var × Nat) × Contents A) :=
  cs.filterMap fun | .entry k c => some (k, c) | _ => none

/-- The claims on the facts at the start of functions of `cs`. -/
def Claim.facts (cs : List (Claim A)) :
    List (Var × List (Diff Node A) × List (Diff Node A) × List Lin) :=
  cs.filterMap fun | .rels x fs is ls => some (x, fs, is, ls) | _ => none

/-- The difference of the terms of `f` that the intervals `is` give, through `0`. -/
def viaZero (is : List (Diff Node A)) (f : Diff Node A) : Option (Diff Node A) :=
  (is.findSome? (Relation.orient · f.a)).bind fun g =>
    (is.findSome? (Relation.orient · f.b)).bind fun h =>
      (Relation.orient h ⟨.zero, true⟩).bind (Relation.compose g ·)

/-- The intervals `is` of the terms of the linear fact `l` give it. -/
def linByIvs (is : List (Diff Node A)) (l : Lin) : Bool :=
  match l.ns.mapM fun n => (is.findSome? (Relation.orient · n)).map (·.d) with
  | some ds => !(NumDomain.cmpLe (ds.foldl NumDomain.add (NumDomain.const 0)) (NumDomain.const l.k)).2
  | none => false

/-- The join of two claims of facts, each with its intervals: a pair of terms that a fact of
    either side is about gets the join of its differences on both sides. A side without that
    fact gives the difference of its intervals (`viaZero`). A linear fact on the same sum on
    both sides gets the larger bound. A side without it keeps it if its intervals give it. -/
def joinClaims (a b : List (Diff Node A) × List (Diff Node A) × List Lin) :
    List (Diff Node A) × List (Diff Node A) × List Lin :=
  let (fs, is, ls) := a
  let (gs, js, ms) := b
  let left := fs.filterMap fun f =>
    (gs.findSome? (Relation.join f ·)).orElse fun _ => (viaZero js f).bind (Relation.join f ·)
  let right := gs.filterMap fun g =>
    if fs.any fun f => (Relation.join g f).isSome then none
    else (viaZero is g).bind (Relation.join g ·)
  let linL := ls.filterMap fun l =>
    (ms.find? (·.ns == l.ns)).map (fun m => ⟨l.ns, max l.k m.k⟩) |>.orElse fun _ =>
      if linByIvs js l then some l else none
  let linR := ms.filter fun m => !ls.any (·.ns == m.ns) && linByIvs is m
  (left ++ right, Relation.joinAll is js, linL ++ linR)

mutual

/-- What each hint must cover, in one pass over `e` of the optimistic analysis (`opt`).
    With `ext`, the analysis of `aevalExt`. Without it, that of the checker `aeval`, so
    `cert` and `opt` get hints that the checker confirms. The claims:
    - `(x, a)`: an argument `a` passed to the parameter `x` (found by `callee`)
    - `($f, r)`: the result `r` of the body of `f`, assuming the claims of `H`
    - `(!s, v)`: a value `v` written to a ref or an array of the allocation site `s`
    - `(!s.length, n)`: the length `n` of an array created at `s`
    - an entry: the current elements of the arrays at a call (`AState.entryClaims`) -/
def claims (ext : Bool) (H : Hints A) (μ : AState A) (ov : List (Var × List (Flat A)))
    (C : Callees) (σ : AEnv A) : Expr → List (Claim A)
  | .binop _ a b | .cons a b => claims ext H μ ov C σ a ++ claims ext H μ ov C σ b
  | .matchList s n x xs c =>
    let vs := aevalM true ext H μ σ s
    claims ext H μ ov C σ s ++
      (if vs.mayBeNilI then claims ext H μ ov C σ n else []) ++
      (if vs.headsI.leq Flat.bot then []
       else claims ext H μ ov ((xs, []) :: (x, []) :: C)
         ((xs, vs.tailsI) :: (x, AVal.ofFlat vs.headsI) :: σ) c)
  | .letin x e1 e2 =>
    -- the code after `e1` first: its calls give the contexts of the parameters of `e1`, if
    -- `e1` is a function. `e1` is then analyzed in these contexts. The state as in `aevalM`.
    let μ₁ := μ.first ext x e1 e2 σ
    let (v1, μ₂) :=
      if ext then
        let (v, μ') := aevalStore true ext H μ₁ σ e1
        (v, (μ'.guard ext e2).bindLet ext σ x e1)
      else (aevalM true ext H μ₁ σ e1, μ)
    let after := ((μ.afterAssert true ext H σ e1).map fun σ' =>
      claims ext H μ₂ ov ((x, callee C e1) :: C) ((x, v1) :: σ') e2).getD []
    let found := (lamParams e1).filterMap fun p =>
      match (Claim.hints after).filterMap fun (k, a) => if k == .param p then some a else none with
      | [] => none
      | cs => some (p, contextsOf cs)
    claims ext H μ₁ (found ++ ov) C σ e1 ++ after
  | .lam x b =>
    -- the body, in each context of `x`
    (contextsAt H ov x).flatMap fun P =>
      claims ext H (μ.body ext x b) ov ((x, []) :: C) ((x, AVal.ofFlat P) :: σ) b
  | .app f a =>
    let arg := match callee C f with
      | x :: _ => [.hint (.param x) (aevalM true ext H μ σ a).flat]
      | [] => []
    arg ++ claims ext H μ ov C σ f ++ claims ext H μ ov C σ a ++
      -- the current elements, for the entry of the function called
      (if ext then
        (μ.entryClaims H σ (.app f a)
          ((Expr.app f a).spine.2.flatMap fun b => (aevalM true ext H μ σ b).flat.sites)).map
          fun (k, c) => .entry k c
       else []) ++
      -- the facts about the arguments, for the start of the function called
      (if ext then ((μ.relClaim H σ (.app f a)).map fun (x, fs, is, ls) => [.rels x fs is ls]).getD []
       else [])
  | .letrec f x b e2 =>
    -- the state as in `aevalM`
    let μ' := μ.direct ext f (.lam x b) σ [b, e2]
    -- `f`'s summary, as the analysis gives it
    let S : Summary A := (aevalM true ext H μ' σ (.letrec f x b (.var f))).sum.getD
      ⟨H.param x, restPres H b, H.result f, false, Flat.ctorV⟩
    let σb := (x, AVal.ofFlat S.pre) :: (f, AVal.summary S) :: σ
    let Cb := (x, []) :: (f, x :: lamParams b) :: C
    let μb := μ'.body ext x b
    .hint (.result f) (lastResOpt ext H μb σb b) :: claims ext H μb ov Cb σb b ++
      claims ext H μ' ov ((f, x :: lamParams b) :: C) ((f, AVal.summary S) :: σ) e2
  | .ite c t e =>
    let ac := aevalM true ext H μ σ c
    claims ext H μ ov C σ c ++
      (if ac.tt then ((μ.branch true ext H c true σ).map (claims ext H (μ.assumeRel ext c true) ov C · t)).getD [] else []) ++
      (if ac.ff then ((μ.branch true ext H c false σ).map (claims ext H (μ.assumeRel ext c false) ov C · e)).getD [] else [])
  -- a value written to the store: a claim on the contents of each site written to
  | .ref site v => .hint (.cell site) (aevalM true ext H μ σ v).flat :: claims ext H μ ov C σ v
  | .alloc site n v =>
    .hint (.cell site) (aevalM true ext H μ σ v).flat ::
      .hint (.len site) (aevalM true ext H μ σ n).flat ::
        claims ext H μ ov C σ n ++ claims ext H μ ov C σ v
  | .assign r v =>
    let av := (aevalM true ext H μ σ v).flat
    ((aevalM true ext H μ σ r).refs.map fun s => .hint (.cell s) av) ++ claims ext H μ ov C σ r ++ claims ext H μ ov C σ v
  | .set a i v =>
    let av := (aevalM true ext H μ σ v).flat
    ((aevalM true ext H μ σ a).arrs.map fun s => .hint (.cell s) av) ++ claims ext H μ ov C σ a ++
      claims ext H μ ov C σ i ++ claims ext H μ ov C σ v
  | .deref a | .len a | .listLen a | .assert a | .raise a | .field a _ =>
    claims ext H μ ov C σ a
  | .setField a _ v => claims ext H μ ov C σ a ++ claims ext H μ ov C σ v
  | .get a i => claims ext H μ ov C σ a ++ claims ext H μ ov C σ i
  -- `C v`: the claims of `v`
  | .ctor _ v => claims ext H μ ov C σ v
  | .tryw a k h =>
    let ea := raisesM true ext H μ σ a
    claims ext H μ ov C σ a ++
      (if ea.leq Flat.bot then [] else claims ext H μ ov ((k, []) :: C) ((k, AVal.ofFlat ea) :: σ) h)
  | .record fs => fieldClaims ext H μ ov C σ fs
  | .ctorCase s c x h m =>
    let vs := aevalM true ext H μ σ s
    claims ext H μ ov C σ s ++
      (if vs.mayBeCtor c then claims ext H μ ov ((x, []) :: C) (hitEnv σ s vs c x) h else []) ++
      (if vs.mayBeOtherCtor c then claims ext H μ ov C (σ.bind s (vs.withoutCtor c)) m else [])
  | .letand f x b r =>
    -- the functions of the group, as the analysis binds them, and their parameters
    let σg := letandEnv true ext H μ σ f x b r
    let Cg := (Expr.letand f x b r).group.1.map (fun (g, y, c) => (g, y :: lamParams c)) ++ C
    let σb := (x, AVal.ofFlat (H.param x)) :: σg
    .hint (.result f) (lastResOpt ext H (μ.body ext x b) σb b) ::
      claims ext H (μ.body ext x b) ov ((x, []) :: Cg) σb b ++
      chainClaims ext H μ ov Cg σg r
  | .int _ | .bool _ | .unit | .var _ | .nil => []

/-- The claims of the fields `fs` of a record. -/
def fieldClaims (ext : Bool) (H : Hints A) (μ : AState A) (ov : List (Var × List (Flat A)))
    (C : Callees) (σ : AEnv A) : List Expr → List (Claim A)
  | [] => []
  | f :: fs => claims ext H μ ov C σ f ++ fieldClaims ext H μ ov C σ fs

/-- The claims of the other functions of a group, whose chain goes on with `e`
    (`Expr.group`), then those of the code after the group. `C` and `σ` have the
    functions of the group. -/
def chainClaims (ext : Bool) (H : Hints A) (μ : AState A) (ov : List (Var × List (Flat A)))
    (C : Callees) (σ : AEnv A) :
    Expr → List (Claim A)
  | .letand g y c r =>
    let σb := (y, AVal.ofFlat (H.param y)) :: σ
    .hint (.result g) (lastResOpt ext H (μ.body ext y c) σb c) ::
      claims ext H (μ.body ext y c) ov ((y, []) :: C) σb c ++
      chainClaims ext H μ ov C σ r
  | .letrec g y c e2 =>
    let σb := (y, AVal.ofFlat (H.param y)) :: σ
    .hint (.result g) (lastResOpt ext H (μ.body ext y c) σb c) ::
      claims ext H (μ.body ext y c) ov ((y, []) :: C) σb c ++
      claims ext H μ ov C σ e2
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
  | .deref a | .len a | .listLen a | .assert a | .raise a | .field a _ => hintKeys a
  | .setField a _ v => hintKeys a ++ hintKeys v
  | .ctor _ v => hintKeys v
  | .tryw a _ h => hintKeys a ++ hintKeys h
  | .ctorCase s _ _ h m => hintKeys s ++ hintKeys h ++ hintKeys m
  | .int _ | .bool _ | .unit | .var _ | .nil => []
  | .record fs => fields fs
where
  /-- `hintKeys` of each field of a record. -/
  fields : List Expr → List HintKey
    | [] => []
    | f :: fs => hintKeys f ++ fields fs

/-- The parameters of the recursive functions of `e`, and of their inner `fun`s: one hint
    each. -/
def recParams : Expr → List Var
  | .letrec _ x b e2 | .letand _ x b e2 => x :: lamParams b ++ recParams b ++ recParams e2
  | .lam _ b | .assert b | .len b | .listLen b | .ref _ b | .deref b | .ctor _ b | .raise b
  | .field b _ =>
    recParams b
  | .app a b | .letin _ a b | .binop _ a b | .cons a b | .assign a b | .get a b | .alloc _ a b
  | .setField a _ b
  | .tryw a _ b => recParams a ++ recParams b
  | .ite c t e | .matchList c t _ _ e | .set c t e | .ctorCase c _ _ t e =>
    recParams c ++ recParams t ++ recParams e
  | .int _ | .bool _ | .unit | .var _ | .nil => []
  | .record fs => fields fs
where
  /-- `recParams` of each field of a record. -/
  fields : List Expr → List Var
    | [] => []
    | f :: fs => recParams f ++ fields fs

/-- The integers of `e`, with the bounds that comparisons with them give (`n - 1`,
    `n + 1`): the thresholds of the widening. -/
def constsOf : Expr → List Int
  | .int n => [n - 1, n, n + 1]
  | .lam _ b | .assert b | .len b | .listLen b | .ref _ b | .deref b | .ctor _ b | .raise b
  | .field b _ =>
    constsOf b
  | .app a b | .letin _ a b | .binop _ a b | .cons a b | .assign a b | .get a b | .alloc _ a b
  | .setField a _ b
  | .tryw a _ b | .letrec _ _ a b | .letand _ _ a b => constsOf a ++ constsOf b
  | .ite c t e | .matchList c t _ _ e | .set c t e | .ctorCase c _ _ t e =>
    constsOf c ++ constsOf t ++ constsOf e
  | .bool _ | .unit | .var _ | .nil => []
  | .record fs => fields fs
where
  /-- `constsOf` of each field of a record. -/
  fields : List Expr → List Int
    | [] => []
    | f :: fs => constsOf f ++ fields fs

/-- `a`, where each part inside that is `bot` (list elements, constructor arguments, record fields) becomes
    any value. -/
partial def Flat.fill (a : Flat A) : Flat A :=
  let isBot (x : Flat A) := x.leq Flat.bot
  { a with
    elem := a.elem.bind fun x => if isBot x then none else some x.fill
    items := a.items.bind fun xs => if xs.any isBot then none else some (xs.map Flat.fill)
    fields := a.fields.bind fun xs => if xs.any isBot then none else some (xs.map Flat.fill)
    args := a.args.filterMap fun (c, x) => if isBot x then none else some (c, x.fill) }

/-- Widening with the thresholds `ts` (`NumDomain.widenWith`). If `a` is `bot`: `b`. Inside,
    a part of `a` that is `bot` gets `b`'s part, filled (`Flat.fill`): it has no `bot` part
    left, so the nesting grows at most once there. -/
partial def Flat.widenWith (ts : List Int) (a b : Flat A) : Flat A :=
  if a.leq Flat.bot then b
  else
    let j := a.join b
    let part (x y : Flat A) : Flat A := if x.leq Flat.bot then y.fill else x.widenWith ts y
    { j with
      int := NumDomain.widenWith ts a.int b.int
      len := NumDomain.widenWith ts a.len b.len
      elem := match a.elem, j.elem with
        | some x, some y => some (part x y)
        | _, _ => none
      items := match a.items, j.items with
        | some xs, some ys =>
          if xs.length == ys.length then some ((xs.zip ys).map fun (x, y) => part x y)
          else none
        | _, _ => none
      fields := match a.fields, j.fields with
        | some xs, some ys =>
          if xs.length == ys.length then some ((xs.zip ys).map fun (x, y) => part x y)
          else none
        | _, _ => none
      args := a.args.filterMap fun (c, x) => (j.args.lookup c).map fun y => (c, part x y) }

/-- Narrowing (`NumDomain.narrow`): `b`, without the parts that `a` doesn't have. -/
partial def Flat.narrow (ts : List Int) (a b : Flat A) : Flat A :=
  { b with
    int := NumDomain.narrow ts a.int b.int
    len := NumDomain.narrow ts a.len b.len
    elem := match a.elem, b.elem with
      | some x, some y => some (x.narrow ts y)
      | _, _ => none
    items := match a.items, b.items with
      | some xs, some ys =>
        if xs.length == ys.length then some ((xs.zip ys).map fun (x, y) => x.narrow ts y) else none
      | _, _ => none
    fields := match a.fields, b.fields with
      | some xs, some ys =>
        if xs.length == ys.length then some ((xs.zip ys).map fun (x, y) => x.narrow ts y) else none
      | _, _ => none
    args := b.args.filterMap fun (c, y) => (a.args.lookup c).map fun x => (c, x.narrow ts y) }

/-- The value in `c` of the elements below the end `x + k`. -/
def Contents.lowAt (c : Contents A) (x : Var) (k : Int) : Flat A :=
  match c.below with
  | some (y, l, a) => if x == y && k == l then a else c.all
  | none => c.all

/-- Widening (`Flat.widenWith`) of each part of `c` with that of `d`. -/
def Contents.widenWith (ts : List Int) (c d : Contents A) : Contents A :=
  let j := c.join d
  { j with
    rest := c.rest.widenWith ts j.rest
    elems := j.elems.map fun (k, v) => (k, (c.elem k).widenWith ts v)
    below := j.below.map fun (x, k, v) => (x, k, (c.lowAt x k).widenWith ts v) }

/-- Narrowing (`Flat.narrow`) of each part of `d` with that of `c`. -/
def Contents.narrow (ts : List Int) (c d : Contents A) : Contents A :=
  { d with
    rest := c.rest.narrow ts d.rest
    elems := d.elems.map fun (k, v) => (k, (c.elem k).narrow ts v)
    below := d.below.map fun (x, k, v) => (x, k, (c.lowAt x k).narrow ts v) }

/-- `c` without the parts equal to what they would be without them: an element equal to the
    others, and a `below` equal to `rest`. -/
def Contents.tidy (c : Contents A) : Contents A :=
  let eq (a b : Flat A) := a.leq b && b.leq a
  let c := { c with elems := c.elems.filter fun (_, v) => !(eq v c.rest && eq v c.low) }
  if eq c.low c.rest then { c with below := none } else c

/-- Each hint of `H` is in a hint of `H'` with the same key. -/
def Hints.within (H H' : Hints A) : Bool :=
  H.all fun (k, a) => (H'.filter (·.1 == k)).any (a.leq ·.2)

/-- Each entry of `E` is in the entry of `E'` with the same key. -/
def Entries.within (E E' : Entries A) : Bool :=
  E.all fun (k, c) => (E'.lookup k).any c.leq

/-- The facts of `R` give those of `R'` with the same key. -/
def EntryRels.within (R R' : EntryRels A) : Bool :=
  R.all fun (x, fs, ls) => (R'.lookup x).any fun (gs, ms) =>
    gs.all (fun g => fs.any (Relation.implies · g)) &&
      ms.all fun m => ls.any fun l => l.ns == m.ns && l.k ≤ m.k

/-- The facts of `old` that are also in `new`, each with its values changed by `f` from those
    of `old` and `new`. The same for the linear facts, with `g` on their bounds. -/
def EntryRels.step (f : A → A → A) (g : Int → Int → Option Int)
    (old new : List (Diff Node A) × List Lin) : List (Diff Node A) × List Lin :=
  (old.1.filterMap fun o => (new.1.find? fun k => k.a == o.a && k.b == o.b).map fun k =>
    ⟨o.a, o.b, f o.d k.d⟩,
   old.2.filterMap fun o => (new.2.find? (·.ns == o.ns)).bind fun n =>
    (g o.k n.k).map (⟨o.ns, ·⟩))

/-- The hint keys of the program, and which ones get one hint per context. -/
structure Keys where
  keys : List HintKey
  perContext : HintKey → Bool

/-- The keys of the program `e` (see `Keys`). -/
def Keys.of (e : Expr) : Keys :=
  let rec_ := recParams e
  ⟨(hintKeys e).eraseDups, fun
    | .param x => !rec_.contains x
    | _ => false⟩

/-- The claims of the program `e` with the hints `H`, the entries `E` and the facts `R` at the
    start of functions. -/
def claimsOf (ext : Bool) (H : Hints A) (E : Entries A) (R : EntryRels A) (σ : AEnv A)
    (e : Expr) : List (Claim A) :=
  claims ext H { entries := E, entryRels := R } [] [] σ e

/-- The hints that the claims `cs` give: their join, or their contexts for a key with one hint per
    context. A key without claims keeps its hints if `keep`, else gets `bot`. The entries and
    the facts at the start of functions: the join of their claims (`joinClaims`). One without
    claims stays if `keep`, else goes. -/
def collect (K : Keys) (H : Hints A) (E : Entries A) (R : EntryRels A) (cs : List (Claim A))
    (keep : Bool := false) : Hints A × Entries A × EntryRels A :=
  let hs := Claim.hints cs
  let es := Claim.entries cs
  let rs := Claim.facts cs
  let H' := K.keys.flatMap fun k =>
    match hs.filterMap fun (k', a) => if k' == k then some a else none with
    | [] => if keep then H.filter (·.1 == k) else [(k, Flat.bot)]
    | ps =>
      if K.perContext k then (contextsOf ps).map (k, ·)
      else [(k, ps.foldl Flat.join Flat.bot)]
  let keys := ((if keep then E.map (·.1) else []) ++ es.map (·.1)).eraseDups
  let E' := keys.filterMap fun k =>
    match es.filterMap fun (k', c) => if k' == k then some c else none with
    | [] => (E.lookup k).map (k, ·)
    | c :: cs => some (k, cs.foldl Contents.join c)
  let xs := ((if keep then R.map (·.1) else []) ++ rs.map (·.1)).eraseDups
  let R' := xs.filterMap fun x =>
    match rs.filterMap fun (x', fs) => if x' == x then some fs else none with
    | [] => (R.lookup x).map (x, ·)
    | c :: cs => let (fs, _, ls) := cs.foldl joinClaims c; some (x, fs, ls)
  (H', E', R')

/-- `H`, with the hints of `fixed` replacing those of `H` for the same keys. For example,
    `pin [(x, a)] [(x, b), (y, c)] = [(x, a), (y, c)]`. The inference calls `pin` after
    each step, so the hints of `fixed` never change. The checker still checks them. -/
def pin (fixed H : Hints A) : Hints A :=
  H.map fun (k, a) => (k, (fixed.lookup k).getD a)

/-- Each claim of `cs`, except those on the keys of `fixed`, is in a hint of its key, or in
    the entry of its key. A key without hints is `top`. A key without entry isn't covered. -/
def covers (fixed H : Hints A) (E : Entries A) (R : EntryRels A) (cs : List (Claim A)) : Bool :=
  cs.all fun
    | .hint k a =>
      (fixed.lookup k).isSome ||
        match H.filter (·.1 == k) with
        | [] => true
        | hs => hs.any fun h => a.leq h.2
    | .entry k c => (E.lookup k).any c.leq
    | .rels x fs is ls => (R.lookup x).any fun (gs, ms) =>
      gs.all (Relation.gives (fs ++ is)) && ms.all fun m => ls.any fun l => l.ns == m.ns && l.k ≤ m.k

/-- Grow `H` and `E` until they cover their claims, or stop changing. A key gets its hint
    widened with the thresholds `ts`, or with one hint per context, all the contexts found
    so far. An entry is widened part by part. A fact at the start of a function stays while
    the claims give it, with its values widened. It ends: a bound moves to one of finitely
    many thresholds, a part appears at most once, and a fact only goes. -/
partial def up (ext : Bool) (K : Keys) (fixed : Hints A) (ts : List Int) (σ : AEnv A)
    (e : Expr) (H : Hints A) (E : Entries A) (R : EntryRels A)
    (cs : List (Claim A) := claimsOf ext H E R σ e) : Hints A × Entries A × EntryRels A :=
  if covers fixed H E R cs then (H, E, R)
  else
    let (now, nowE, nowR) := collect K H E R cs (keep := true)
    let H' := pin fixed ((now.map (·.1)).eraseDups.flatMap fun k =>
      let found := (now.filter (·.1 == k)).map (·.2)
      if K.perContext k then
        let old := (H.filter (·.1 == k)).map (·.2)
        match contextsOf ((old ++ found).filter fun a => !a.leq Flat.bot) with
        | [] => [(k, Flat.bot)]
        | cs => cs.map (k, ·)
      else
        let old := (H.lookup k).getD Flat.bot
        [(k, old.widenWith ts (found.headD Flat.bot))])
    let E' : Entries A := nowE.map fun (k, c) => (k, ((E.lookup k).map (·.widenWith ts c)).getD c)
    -- a fact stays if the claims still give it, with its values widened
    -- a linear fact's bound grows to a threshold, else the fact goes
    let widen (o n : Int) : Option Int := if n ≤ o then some o else (ts.filter (n ≤ ·)).min?
    let R' : EntryRels A := nowR.map fun (x, fs) =>
      (x, ((R.lookup x).map (EntryRels.step (NumDomain.widenWith ts) widen · fs)).getD fs)
    if H'.within H && H.within H' && E'.within E && E.within E' && R'.within R && R.within R'
    then (H, E, R)
    else up ext K fixed ts σ e H' E' R' (claimsOf ext H' E' R' σ e)

/-- Shrink `H` and `E` to their claims while they still cover theirs: the hints of a key
    with one hint per context are its contexts, the others are narrowed. It ends: narrowing
    moves a bound only inward, from infinity or a threshold, and it stops at hints seen
    before (`seen`). -/
partial def down (ext : Bool) (K : Keys) (fixed : Hints A) (ts : List Int) (σ : AEnv A)
    (e : Expr) (seen : List (Hints A × Entries A × EntryRels A)) (H : Hints A) (E : Entries A)
    (R : EntryRels A) (cs : List (Claim A) := claimsOf ext H E R σ e) :
    Hints A × Entries A × EntryRels A :=
  let (now, nowE, nowR) := collect K H E R cs
  let H' := pin fixed ((now.map (·.1)).eraseDups.flatMap fun k =>
    let found := now.filter (·.1 == k)
    if K.perContext k then found
    else
      let new := (found.head?.map (·.2)).getD Flat.bot
      [(k, ((H.lookup k).getD Flat.bot).narrow ts new)])
  let E' : Entries A := nowE.map fun (k, c) => (k, ((E.lookup k).map (·.narrow ts c)).getD c)
  let R' : EntryRels A := nowR.map fun (x, fs) =>
    (x, ((R.lookup x).map (EntryRels.step (NumDomain.narrow ts) (fun _ n => some n) · fs)).getD fs)
  let same (G : Hints A × Entries A × EntryRels A) :=
    G.1.within H' && H'.within G.1 && G.1.length == H'.length &&
      G.2.1.within E' && E'.within G.2.1 && G.2.1.length == E'.length &&
      G.2.2.within R' && R'.within G.2.2
  -- the claims of the new hints, for the check and for the next step
  let cs' := claimsOf ext H' E' R' σ e
  if covers fixed H' E' R' cs' && !((H, E, R) :: seen).any same then
    down ext K fixed ts σ e ((H, E, R) :: seen) H' E' R' cs'
  else (H, E, R)

/-- The hints for the program `e`, and with `ext` the entries of its functions
    (`AState.entries`) and the facts at their start (`AState.entryRels`). `σ` gives the
    values of the variables that `e` uses without defining them. The hints of `fixed` (given
    by the user or an LLM) are used unchanged. A key that no code reaches, such as the
    parameter of a function that nothing calls, gets `bot`. A hint that allows any value
    (`top`) is left out, because a missing hint means `top`, unless its key has other hints
    (contexts). -/
def inferAll (σ : AEnv A) (e : Expr) (fixed : Hints A := []) (ext : Bool := false) :
    Hints A × Entries A × EntryRels A :=
  let K := Keys.of e
  let H₀ := pin fixed (K.keys.map (·, Flat.bot))
  let ts := (constsOf e).eraseDups
  let (H, E, R) := up ext K fixed ts σ e H₀ [] []
  let (H, _, R) := down ext K fixed ts σ e [] H E R
  -- Restart from no entries, with the hints found (Halbwachs and Henry, SAS 2012). In a loop
  -- such as `a[i] = i * i`, the elements were widened while `i` still grew. Now `i` is known.
  -- The facts at the start of functions stay: without them, the facts of the calls would come
  -- from these hints only.
  let (H, E, R) := up ext K fixed ts σ e H [] R
  let (H, E, R) := down ext K fixed ts σ e [] H E R
  (H.filter fun (k, a) => !Flat.top.leq a || (H.filter (·.1 == k)).length > 1,
   E.map fun (k, c) => (k, c.tidy),
   R.filter fun (_, fs, ls) => !fs.isEmpty || !ls.isEmpty)

/-- The term `n` as `diva hints` prints it: `-len a#3.1`. -/
def Node.text (n : Node) : String :=
  let path (y : Var) (p : List Nat) := y.text ++ String.join (p.map (s!".{·}"))
  let s := match n.t with
    | .var y => y.text
    | .len y => s!"len {y.text}"
    | .field y p => path y p
    | .fieldLen y p => s!"len {path y p}"
    | .zero => "0"
  if n.pos then s else s!"-{s}"

/-- The fact `f` at the start of the function whose last parameter is `x`, as `diva hints`
    prints it: `i#4 - j#5 at j#5 : 0`. -/
def Diff.text [ToString A] (x : Var) (f : Diff Node A) : String :=
  s!"{f.a.text} - {f.b.text} at {x.text} : {f.d}"

/-- The linear fact `l` at the start of the function whose last parameter is `x`, as
    `diva hints` prints it: `s#1.1 + s#1.3 + -len s#1.0 at s#1 : <= 0`. -/
def Lin.text (x : Var) (l : Lin) : String :=
  s!"{" + ".intercalate (l.ns.map Node.text)} at {x.text} : <= {l.k}"

/-- The entry `c` of the site `s` at the start of the function whose last parameter is `x`,
    as `diva hints` prints it: `!0 at i#4 : [1] 5, [<i#4] [0, 9], others 0`. Without element
    of its own and `below`: `!0 at i#4 : 0`. `several arrays` if the site may have several. -/
def Contents.text [ToString (Flat A)] (x : Var) (s : Nat) (c : Contents A) : String :=
  let own := (c.idx.mergeSort (· ≤ ·)).map fun k => s!"[{k}] {c.elem k}"
  let below := (c.below.map fun (p, _, v) => s!"[<{p.text}] {v}").toList
  let parts := if own.isEmpty && below.isEmpty then [toString c.rest]
    else own ++ below ++ [s!"others {c.rest}"]
  let parts := if c.single then parts else parts ++ ["several arrays"]
  s!"!{s} at {x.text} : {", ".intercalate parts}"

/-- The hints that the checker `aeval` uses (`inferAll` without `ext`). -/
def inferHints (σ : AEnv A) (e : Expr) (fixed : Hints A := []) : Hints A :=
  (inferAll σ e fixed).1

end Diva.AbsInt
