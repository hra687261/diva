import Diva.AbsInt.AVal
import Diva.AbsInt.Diff

/-!
# Abstract evaluation (proved, except the `ext` part)

`aeval H σ e` over-approximates the values of `e` (`AVal`), in any `NumDomain`.
Integers and booleans are tracked by value, other kinds only by kind.

An `if` narrows the variables that its condition compares (`AEnv.assume`), and skips
a branch that can't be taken. The differences between names that the `let`s and the
conditions around give (`AState.rels`) narrow them more, and prove `assert`s.

Functions are not iterated. The hints `H` claim the range of each parameter and the
result of each recursive function. `aeval` checks these claims (`apply`, `groupVals`),
and a wrong claim gives `top` (any value).

`mayFail H σ e` says whether `e` may end in an error. `aeval` and `mayFail` are defined
together (`aevalM`, `mayFailM`), because each calls the other: a `fun` needs to know
whether its body may fail, and `mayFail` needs the values of the parts of `e`.

Proofs: `AevalSound.lean` and `MayFail.lean`. The `ext` part (arrays, refs, exceptions)
is unproved.
-/

namespace Diva.AbsInt

open AbsDomain NumDomain

/-- `(may be true, may be false)` for `x = y`, where `a` describes `x` and `b`
    describes `y`. `=` compares integers, booleans and `()`. -/
def eqCmp [NumDomain A] (a b : AVal A) : Bool × Bool :=
  let i := cmpEq a.int b.int
  (i.1 || (a.tt && b.tt) || (a.ff && b.ff) || (a.unit && b.unit),
   i.2 || (a.tt && b.ff) || (a.ff && b.tt))

/-- The values that both `a` and `b` describe, if `x = y` holds. Then `x` and `y`
    are the same integer, boolean or `()`, so the other kinds are dropped. -/
def eqMeet [NumDomain A] (a b : AVal A) : AVal A :=
  AVal.ofFlat { (Flat.bot : Flat A) with
    int := meet a.int b.int, tt := a.tt && b.tt, ff := a.ff && b.ff,
    unit := a.unit && b.unit }

/-- The value of `e` if `e` is made of integer constants, `+` and `-`, such as `0 - 8`. -/
def intConst : Expr → Option Int
  | .int k => some k
  | .binop .add a b =>
    match intConst a, intConst b with
    | some x, some y => some (x + y)
    | _, _ => none
  | .binop .sub a b =>
    match intConst a, intConst b with
    | some x, some y => some (x - y)
    | _, _ => none
  | _ => none

/-- `e` without the overflow check around it: `let r = e1 in let _ = assert c in r` gives
    the value of `e1`. -/
def unchecked (e : Expr) : Expr :=
  match e with
  | .letin y e1 (.letin z (.assert _) (.var w)) => if w = y ∧ z ≠ y then e1 else e
  | _ => e

/-- `e` as `x + k`: a constant expression gives `(.int k, 0)`, `x + k` and `k + x` give
    `(x, k)`, `x - k` gives `(x, -k)`, and any other `e` gives `(e, 0)`. The overflow check
    around `e` is left out (`unchecked`). -/
def withOffset (e : Expr) : Expr × Int :=
  let e := unchecked e
  match intConst e, e with
  | some k, _ => (.int k, 0)
  | none, .binop .add a b =>
    match intConst b, intConst a with
    | some k, _ => (a, k)
    | none, some k => (b, k)
    | none, none => (e, 0)
  | none, .binop .sub a b =>
    match intConst b with
    | some k => (a, -k)
    | none => (e, 0)
  | none, _ => (e, 0)

/-- The sides of the comparison of `l` and `r`, with the constants moved to one side, so
    that `x - 1 ≤ 1000` narrows `x`: it gives `x ≤ 1001`. The difference of the two sides
    stays the same. -/
def cmpSides (l r : Expr) : Expr × Expr :=
  let x := withOffset l
  let y := withOffset r
  match x.1, y.1 with
  | .int n, _ => (.int (n + x.2 - y.2), y.1)
  | _, .int m => (x.1, .int (m + y.2 - x.2))
  | _, _ => (l, r)

/-- Any integer, and nothing else. -/
def Flat.ints [NumDomain A] : Flat A := Flat.ofInt AbsDomain.top

/-- Any boolean, and nothing else. -/
def Flat.anyBool [NumDomain A] : Flat A := Flat.bools true true

/-- `a` describes only values that `k` describes. -/
def AVal.within [NumDomain A] (a : AVal A) (k : Flat A) : Bool := a.flat.leq k

/-- Abstract environment: what is known about each variable. -/
abbrev AEnv (A : Type) := List (Var × AVal A)

namespace AEnv

variable [NumDomain A]

/-- What `σ` knows about `x` (`top` if nothing). -/
def get (σ : AEnv A) (x : Var) : AVal A := (σ.lookup x).getD AVal.top

/-- What `σ` knows about a variable or a constant (`top` for anything else). -/
def atom (σ : AEnv A) : Expr → AVal A
  | .var x => σ.get x
  | .int k => AVal.ofInt (const k)
  | _ => AVal.top

/-- Record `a` for `e` if `e` is a variable that `σ` knows. A variable `σ` doesn't
    know is left out, so that `σ` keeps the same variables. -/
def bind (σ : AEnv A) : Expr → AVal A → AEnv A
  | .var x, a => if (σ.lookup x).isSome then (x, a) :: σ else σ
  | _, _ => σ

/-- `σ` narrowed by `l < r`, where `l` and `r` are variables or constants, or `none` if
    `l < r` can't hold. -/
def narrowLt (σ : AEnv A) (l r : Expr) : Option (AEnv A) :=
  if (cmpLt (σ.atom l).int (σ.atom r).int).1 then
    let p := assumeLt (σ.atom l).int (σ.atom r).int
    some ((σ.bind r (AVal.ofInt p.2)).bind l (AVal.ofInt p.1))
  else none

/-- `σ` narrowed by `l < r`, or `none` if `l < r` can't hold (see `cmpSides`). -/
def refineLt (σ : AEnv A) (l r : Expr) : Option (AEnv A) :=
  σ.narrowLt (cmpSides l r).1 (cmpSides l r).2

/-- `σ` narrowed by `l ≤ r`, where `l` and `r` are variables or constants, or `none` if
    `l ≤ r` can't hold. -/
def narrowLe (σ : AEnv A) (l r : Expr) : Option (AEnv A) :=
  if (cmpLe (σ.atom l).int (σ.atom r).int).1 then
    let p := assumeLe (σ.atom l).int (σ.atom r).int
    some ((σ.bind r (AVal.ofInt p.2)).bind l (AVal.ofInt p.1))
  else none

/-- `σ` narrowed by `l ≤ r`, or `none` if `l ≤ r` can't hold (see `cmpSides`). -/
def refineLe (σ : AEnv A) (l r : Expr) : Option (AEnv A) :=
  σ.narrowLe (cmpSides l r).1 (cmpSides l r).2

/-- `σ` narrowed by `l = r`: both sides get the values they share. -/
def refineEq (σ : AEnv A) (l r : Expr) : Option (AEnv A) :=
  let m := eqMeet (σ.atom l) (σ.atom r)
  some ((σ.bind r m).bind l m)

/-- `σ` narrowed by `l ≠ r`, where `l` and `r` are variables or constants, or `none` if
    `l ≠ r` can't hold. Only integers are narrowed: `assumeNe` takes a constant out of
    the values of the other side. -/
def narrowNe (σ : AEnv A) (l r : Expr) : Option (AEnv A) :=
  if (σ.atom l).within Flat.ints && (σ.atom r).within Flat.ints then
    if (cmpEq (σ.atom l).int (σ.atom r).int).2 then
      let p := assumeNe (σ.atom l).int (σ.atom r).int
      some ((σ.bind r (AVal.ofInt p.2)).bind l (AVal.ofInt p.1))
    else none
  else some σ

/-- Each variable of `σ₁`, with its values in `σ₁` or in `σ₂`. -/
def join (σ₁ σ₂ : AEnv A) : AEnv A := σ₁.map fun (x, a) => (x, a.join (σ₂.get x))

/-- `σ₁` or `σ₂`, the environments of the ways that may be taken (`none`: can't be taken). -/
def joinOpt : Option (AEnv A) → Option (AEnv A) → Option (AEnv A)
  | some σ₁, some σ₂ => some (σ₁.join σ₂)
  | some σ₁, none => some σ₁
  | none, o => o

/-- `σ` narrowed by `c` evaluating to `b`, or `none` if it can't. -/
def assume (σ : AEnv A) : Expr → Bool → Option (AEnv A)
  | .binop .eq l r, true  => σ.refineEq l r
  | .binop .ne l r, false => σ.refineEq l r
  | .binop .eq l r, false => σ.narrowNe l r
  | .binop .ne l r, true  => σ.narrowNe l r
  | .binop .lt l r, true  => σ.refineLt l r
  | .binop .lt l r, false => σ.refineLe r l
  | .binop .le l r, true  => σ.refineLe l r
  | .binop .le l r, false => σ.refineLt r l
  | .binop .gt l r, true  => σ.refineLt r l
  | .binop .gt l r, false => σ.refineLe l r
  | .binop .ge l r, true  => σ.refineLe r l
  | .binop .ge l r, false => σ.refineLt l r
  -- `if a then t else e` is `b`: `a` is true and `t` is `b`, or `a` is false and `e` is `b`.
  -- So `a || b` true gives `x < 0` or `x > 10`, with a gap between.
  | .ite a t e, b =>
    joinOpt ((σ.assume a true).bind (·.assume t b)) ((σ.assume a false).bind (·.assume e b))
  -- a literal: `none` if it isn't `b`, so the code after `assert false` never runs
  | .bool c, b => if c == b then some σ else none
  | _, _ => some σ

end AEnv

/-- A comparison's result, from `(may be true, may be false)`. -/
def ofCmp [NumDomain A] (p : Bool × Bool) : AVal A := AVal.bools p.1 p.2

/-- A binary operator on abstract values. -/
def abinop [NumDomain A] : BinOp → AVal A → AVal A → AVal A
  | .add, a, b => AVal.ofInt (add a.int b.int)
  | .sub, a, b => AVal.ofInt (sub a.int b.int)
  | .mul, a, b => AVal.ofInt (mul a.int b.int)
  | .div, a, b => AVal.ofInt (div a.int b.int)
  | .mod, a, b => AVal.ofInt (mod a.int b.int)
  | .band, a, b => AVal.ofInt (band a.int b.int)
  | .bor, a, b => AVal.ofInt (bor a.int b.int)
  | .bxor, a, b => AVal.ofInt (bxor a.int b.int)
  | .shl, a, b => AVal.ofInt (shl a.int b.int)
  | .shr, a, b => AVal.ofInt (shr a.int b.int)
  | .lt, a, b => ofCmp (cmpLt a.int b.int)
  | .le, a, b => ofCmp (cmpLe a.int b.int)
  | .gt, a, b => ofCmp (cmpLt b.int a.int)
  | .ge, a, b => ofCmp (cmpLe b.int a.int)
  | .eq, a, b => ofCmp (eqCmp a b)
  | .ne, a, b => ofCmp (eqCmp a b).swap

/-- The square of an integer that `a` describes. It is `≥ 0`, which `mul a a` alone
    doesn't say: for `a = [-1, 2]`, `mul a a` is `[-2, 4]`. `[0, +∞]` is what
    `assumeLe` keeps of `top` above `0`. -/
def sqInt [NumDomain A] (a : A) : A := meet (mul a a) (assumeLe (const 0) (top : A)).2

/-- A binary operator on the expressions `ea` and `eb`, whose values `a` and `b`
    describe. `x * x`, with the same name on both sides, is a square (`sqInt`). -/
def abinopE [NumDomain A] (op : BinOp) (ea eb : Expr) (a b : AVal A) : AVal A :=
  match op, ea, eb with
  | .mul, .var x, .var y => if x = y then AVal.ofInt (sqInt a.int) else abinop op a b
  | _, _, _ => abinop op a b

/-- Join the results of the branches that can be taken (`none`: dead branch). -/
def joinOpt [NumDomain A] : Option (AVal A) → Option (AVal A) → AVal A
  | some a, some b => a.join b
  | some a, none => a
  | none, some b => b
  | none, none => AVal.bot

/-- What a hint is about. -/
inductive HintKey where
  /-- The precondition of the parameter `x`. -/
  | param (x : Var)
  /-- The result of the recursive function `f`. -/
  | result (f : Var)
  /-- The values stored at the allocation site `s`: the contents of the refs, or of the
      arrays, that `ref` or `Array.make` creates there. -/
  | cell (s : Nat)
  /-- The lengths of the arrays created at the allocation site `s`. -/
  | len (s : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The key as `diva hints` prints it: `x#3` for the parameter `x` of id 3, `$f#2` for
    the result of `f`, `!s` for the site `s`, and `!s.length` for its lengths. -/
def HintKey.text : HintKey → String
  | .param x => x.text
  | .result f => "$" ++ f.text
  | .cell s => s!"!{s}"
  | .len s => s!"!{s}.length"

instance : ToString HintKey := ⟨HintKey.text⟩

/-- Claims the analysis checks rather than finds: the precondition of each
    parameter `x`, the result of each recursive function `f`, and the values at each
    allocation site (`HintKey`). Missing claims are `top`. -/
abbrev Hints (A : Type) := List (HintKey × Flat A)

def Hints.param [NumDomain A] (H : Hints A) (x : Var) : Flat A :=
  (H.lookup (.param x)).getD Flat.top

/-- The preconditions of the parameter `x` after the first one (`Hints.param`): the hints `H`
    may give several. `fun x -> b` gets one more summary for each of them. -/
def Hints.moreParams [NumDomain A] (H : Hints A) (x : Var) : List (Flat A) :=
  ((H.filter fun k => k.1 == .param x).map (·.2)).drop 1

/-- Any value that the preconditions of `x` allow: their join. -/
def Hints.anyParam [NumDomain A] (H : Hints A) (x : Var) : Flat A :=
  (H.moreParams x).foldl Flat.join (H.param x)

def Hints.result [NumDomain A] (H : Hints A) (f : Var) : Flat A :=
  (H.lookup (.result f)).getD Flat.top

/-- The values stored at the allocation site `s`: the contents of the refs, or of the
    arrays, that `ref` or `Array.make` creates there. -/
def Hints.cell [NumDomain A] (H : Hints A) (s : Nat) : Flat A :=
  (H.lookup (.cell s)).getD Flat.top

/-- The lengths of the arrays created at the allocation site `s`. -/
def Hints.len [NumDomain A] (H : Hints A) (s : Nat) : Flat A :=
  (H.lookup (.len s)).getD Flat.top

/-- The join of `get s` for the sites `ss`. -/
def Hints.joinAt [NumDomain A] (get : Nat → Flat A) (ss : List Nat) : Flat A :=
  ss.foldl (fun acc s => acc.join (get s)) Flat.bot

/-- The summaries of `a`: the first one (`a.sum`), then the others (`a.more`). -/
def AVal.sums [NumDomain A] (a : AVal A) : List (Summary A) :=
  match a.sum with
  | some S => S :: a.more
  | none => []

/-- `T` after one argument: without its first precondition. `none` if `T` has one parameter. -/
def Summary.next [NumDomain A] (T : Summary A) : Option (Summary A) :=
  match T.rest with
  | [] => none
  | P :: Ps => some ⟨P, Ps, T.res, T.fails, T.raises⟩

/-- The summaries of `af` whose precondition contains `aa`. With `opt`, all of them if none
    does. -/
def AVal.usedSums [NumDomain A] (opt : Bool) (af aa : AVal A) : List (Summary A) :=
  let used := af.sums.filter fun S => aa.flat.leq S.pre
  match opt with
  | true => if used.isEmpty then af.sums else used
  | false => used

/-- A call of `af` on `aa`: the result of the first summary used (`AVal.usedSums`), or `top`.
    A curried function gives the closure for the next parameters. -/
def apply [NumDomain A] (opt : Bool) (af aa : AVal A) : AVal A :=
  match if opt || !af.fn then af.usedSums opt aa else [] with
  | S :: Ss =>
    match S.rest with
    | [] => AVal.ofFlat S.res
    -- a curried function: the closure for the next parameters
    | P :: Ps =>
      { AVal.summary ⟨P, Ps, S.res, S.fails, S.raises⟩ with more := Ss.filterMap Summary.next }
  -- no summary used: any value, unless `af` may not be a function (then the call fails)
  | [] => if af.fn || af.sum.isSome then AVal.top else AVal.bot

/-- The preconditions of the parameters of the `fun`s that `b` starts with: for
    `fun y -> fun z -> e`, those of `y` and `z`. -/
def restPres [NumDomain A] (H : Hints A) : Expr → List (Flat A)
  | .lam y b => H.param y :: restPres H b
  | _ => []

/-- The result of `b`'s last body, from `b`'s value `v`: the summary's result if `b`
    is a `fun`, else `v`. -/
def lastResOf [NumDomain A] (b : Expr) (v : AVal A) : Flat A :=
  if b.isLam then (v.sum.map Summary.res).getD Flat.top else v.flat

/-- Whether `b`'s last body may fail, from `b`'s value `v`: the summary's `fails` if
    `b` is a `fun`, else `bodyFails`. -/
def lastFailsOf [NumDomain A] (b : Expr) (v : AVal A) (bodyFails : Bool) : Bool :=
  if b.isLam then (v.sum.map Summary.fails).getD true else bodyFails

/-! ## Kinds of values, for errors -/

/-- `op` may fail on values that `a` and `b` describe. -/
def opMayFail [NumDomain A] : BinOp → AVal A → AVal A → Bool
  | .add, a, b | .sub, a, b | .mul, a, b | .lt, a, b | .le, a, b | .gt, a, b
  | .ge, a, b | .band, a, b | .bor, a, b | .bxor, a, b =>
    !(a.within Flat.ints && b.within Flat.ints)
  -- also when the amount of the shift may be negative
  | .shl, a, b | .shr, a, b =>
    !(a.within Flat.ints && b.within Flat.ints) || (cmpLt b.int (const 0)).1
  -- also when the divisor may be `0`
  | .div, a, b | .mod, a, b =>
    !(a.within Flat.ints && b.within Flat.ints) || (cmpEq b.int (const 0)).1
  -- `=` needs two integers or two booleans (or two `()`, not looked at here)
  | .eq, a, b | .ne, a, b =>
    !((a.within Flat.ints && b.within Flat.ints) ||
      (a.within Flat.anyBool && b.within Flat.anyBool))

/-- Whether a call of `af` on `aa` may fail. Not if `af` is only closures and the first
    summary that contains `aa` takes more parameters or doesn't fail. -/
def callMayFail [NumDomain A] (af aa : AVal A) : Bool :=
  !(af.toFlat.leq Flat.bot && af.elems.isNone &&
    match af.sums.find? fun S => aa.flat.leq S.pre with
    | some S => !S.rest.isEmpty || !S.fails
    | none => false)

/-! ## The store (unproved, see `aevalM`) -/

/-- Every value that `a` describes is a ref. -/
def AVal.refsOnly [NumDomain A] (a : AVal A) : Bool := a.flat.leq { Flat.bot with refs := a.refs }

/-- Every value that `a` describes is an array. -/
def AVal.arrsOnly [NumDomain A] (a : AVal A) : Bool := a.flat.leq { Flat.bot with arrs := a.arrs }

/-- `f` with the integers at the path `p` of fields met with `d`. -/
def Flat.narrowAt [NumDomain A] (d : A) (f : Flat A) : List Nat → Flat A
  | [] => if f.leq Flat.ints then Flat.ofInt (AbsDomain.meet f.int d) else f
  | i :: p =>
    match f.fields with
    | some ws => { f with fields := some (ws.modify i fun w => w.narrowAt d p) }
    | none => f

/-- The paths of fields to the integers (`false`) and to the arrays (`true`) of `f`: `[]` if `f`
    is only integers or only arrays. -/
partial def Flat.paths [NumDomain A] (f : Flat A) : List (List Nat × Bool) :=
  if f.leq Flat.ints then [([], false)]
  else if f.leq { Flat.bot with arrs := f.arrs } then [([], true)]
  else match f.fields with
    | some ws => ws.zipIdx.flatMap fun (w, i) => w.paths.map fun (p, l) => (i :: p, l)
    | none => []

/-- The values at the path `p` of fields of the records of `f`: any if their fields are
    unknown, none if `f` has no record. -/
def Flat.atPath [NumDomain A] (f : Flat A) : List Nat → Flat A
  | [] => f
  | i :: p =>
    match f.fields with
    | some ws => (ws[i]?.getD Flat.bot).atPath p
    | none => if f.record then Flat.top else Flat.bot

/-- `a.(i)` is in bounds: `i` is an integer, `0 <= i`, and `i` is less than
    the length of the arrays of each site of `a`. -/
def inBounds [NumDomain A] (H : Hints A) (a i : AVal A) : Bool :=
  i.within Flat.ints && !(cmpLe (const 0) i.int).2 &&
    a.arrs.all fun s => !(cmpLt i.int (H.len s).int).2

/-- `v` fits in the contents of each site of `ss`. -/
def fitsAt [NumDomain A] (H : Hints A) (ss : List Nat) (v : AVal A) : Bool :=
  ss.all fun s => v.flat.leq (H.cell s)

/-! ## The contents of arrays along the code (unproved, only with `ext`)

Along the code, `AState` keeps the current elements of some sites. A read gives them,
else the hint `!s`. A write at a constant index of a single array replaces the element.
A write at the end of a segment (the elements below an index `x + d`, as in FunArray,
Cousot, Cousot and Logozzo, POPL 2011) makes it grow by one. Other writes add the value.
The elements are dropped after a call and in `Expr.mixed` code. A function only called
with all its arguments starts with its `entries`, which `mayFailM` checks at each
call. -/

/-- The parameters of the nested `fun`s at the start of `b`.
    For `fun y -> fun z -> e` it gives `[y, z]`. If `b` is not a `fun`, it gives `[]`. -/
def lamParams : Expr → List Var
  | .lam y b => y :: lamParams b
  | _ => []

/-- The function that `e` calls and its arguments: `f a b` gives `(f, [a, b])`. -/
def _root_.Diva.Expr.spine : Expr → Expr × List Expr
  | .app f a => let (h, args) := f.spine; (h, args ++ [a])
  | e => (e, [])

/-- The number of sub-expressions of `e`, `e` itself included, that satisfy `p`. -/
partial def _root_.Diva.Expr.count (p : Expr → Bool) (e : Expr) : Nat :=
  (if p e then 1 else 0) + (e.kids.map (Expr.count p)).sum

/-- `f` is only used in `e` in calls with `n` arguments. -/
def _root_.Diva.Expr.callsOnly (f : Var) (n : Nat) (e : Expr) : Bool :=
  let uses := e.count fun
    | .var y => y == f
    | _ => false
  let calls := e.count fun d => match d with
    | .app .. => match d.spine with
      | (.var y, args) => y == f && args.length == n
      | _ => false
    | _ => false
  uses == calls

/-- A part of `e` may write to the store before another part runs. Function bodies and the
    code after a `let` are not looked at. In a call `f a b`, only the arguments count. -/
partial def _root_.Diva.Expr.mixed : Expr → Bool
  | .letin .. | .lam .. | .letrec .. | .letand .. => false
  | .ite c t e | .matchList c t _ _ e | .ctorCase c _ _ t e =>
    !c.pure || c.mixed || t.mixed || e.mixed
  | .tryw a _ h => !a.pure || a.mixed || h.mixed
  | e@(.app ..) =>
    let parts := match e.spine with
      | (.var _, args) => args
      | _ => e.kids
    parts.any (!·.pure) || parts.any Expr.mixed
  | e => e.kids.any (!·.pure) || e.kids.any Expr.mixed

/-- The sites of the arrays that `a` may be or hold. -/
partial def Flat.sites [NumDomain A] (a : Flat A) : List Nat :=
  a.arrs ++ (a.elem.map (·.sites)).getD [] ++ (a.items.map (·.flatMap (·.sites))).getD [] ++
    a.args.flatMap (·.2.sites) ++ (a.fields.map (·.flatMap (·.sites))).getD []

/-- `a` may be an array of the site `s`, or hold one. -/
partial def Flat.mentions [NumDomain A] (s : Nat) (a : Flat A) : Bool :=
  a.loc || a.arrs.contains s || (a.elem.map (·.mentions s)).getD false ||
    (a.items.map (·.any (·.mentions s))).getD false || a.args.any (·.2.mentions s) ||
    (a.fields.map (·.any (·.mentions s))).getD false

/-- The current elements of the arrays of a site. -/
structure Contents (A : Type) where
  /-- The elements without their own value in `elems`, and not below the end of `below`. -/
  rest : Flat A
  /-- The element `k`, for each `(k, v)`. -/
  elems : List (Nat × Flat A) := []
  /-- `some (x, d, v)`: if `x` is an integer, the elements below the index `x + d`, without
      their own value in `elems`, are in `v`. Else an element may be in `v` or `rest`. A loop
      that sets the elements in order makes it grow. -/
  below : Option (Var × Int × Flat A) := none
  /-- The site has a single array, so a write changes only that array. -/
  single : Bool := false

namespace Contents
variable [NumDomain A]

/-- The value of the elements below the end of `below`, `bot` if there is none. -/
def low (c : Contents A) : Flat A := (c.below.map (·.2.2)).getD Flat.bot

/-- The element `k`, whatever the end of `below`. -/
def elem (c : Contents A) (k : Nat) : Flat A := (c.elems.lookup k).getD (c.rest.join c.low)

/-- The element `k`, in the environment `σ`, which gives the end of `below`. -/
def elemIn (c : Contents A) (σ : AEnv A) (k : Nat) : Flat A :=
  match c.elems.lookup k, c.below with
  | some v, _ => v
  | none, none => c.rest
  | none, some (x, d, low) =>
    -- `x` may not be an integer: `below` says nothing
    if !(σ.get x).within Flat.ints then low.join c.rest
    else
      let (lt, ge) := cmpLt (const k) (add (σ.get x).int (const d))
      (if lt then low else Flat.bot).join (if ge then c.rest else Flat.bot)

/-- The elements with their own value. -/
def idx (c : Contents A) : List Nat := c.elems.map (·.1)

/-- The elements with their own value whose index may be in `i`. -/
def elemsAt (c : Contents A) (i : A) : Flat A :=
  c.elems.foldl (init := Flat.bot) fun acc (k, v) =>
    if (cmpEq (const k) i).1 then acc.join v else acc

/-- `c`, where every element may also be `v`. -/
def joinAll (c : Contents A) (v : Flat A) : Contents A :=
  { c with
    rest := c.rest.join v
    elems := c.elems.map fun (k, a) => (k, a.join v)
    below := c.below.map fun (x, d, low) => (x, d, low.join v) }

/-- The value of the elements without their own value, wherever `below` ends. -/
def all (c : Contents A) : Flat A := c.rest.join c.low

/-- Each element may be that of `c` or that of `d`. If both have a `below`, with different
    ends, that of `c` is kept. -/
def join (c d : Contents A) : Contents A :=
  let below := match c.below, d.below with
    | some (x, k, a), some (y, l, b) =>
      if x == y && k == l then some (x, k, a.join b) else some (x, k, a.join d.all)
    | some (x, k, a), none => some (x, k, a.join d.rest)
    | none, some (y, l, b) => some (y, l, b.join c.rest)
    | none, none => none
  -- the elements of `d.below`, if it isn't kept
  let lost := match c.below, d.below with
    | some (x, k, _), some (y, l, b) => if x == y && k == l then Flat.bot else b
    | _, _ => Flat.bot
  { rest := (c.rest.join d.rest).join lost
    elems := (c.idx ++ d.idx).eraseDups.map fun k => (k, (c.elem k).join (d.elem k))
    below
    single := c.single && d.single }

/-- Each element of `c` is in the same element of `d`. -/
def leq (c d : Contents A) : Bool :=
  let same := match c.below, d.below with
    | some (x, k, _), some (y, l, _) => x == y && k == l
    | _, _ => false
  -- the elements without their own value
  let lowOk := match d.below with
    | some (_, _, b) => (if same then c.low else c.all).leq b
    | none => true
  let restOk := (if same then c.rest else c.all).leq d.rest
  -- the elements with their own value
  let elemsOk := (c.idx ++ d.idx).all fun k => match d.elems.lookup k with
    | some v => (c.elem k).leq v
    | none => (c.elem k).leq d.rest && (d.below.isNone || (c.elem k).leq d.low)
  lowOk && restOk && elemsOk && (!d.single || c.single)

/-- `c` may hold an array of the site `s`. -/
def mentions (c : Contents A) (s : Nat) : Bool :=
  c.rest.mentions s || c.low.mentions s || c.elems.any (·.2.mentions s)

/-- `c`, with `below` dropped where it covers every element: its end, in `σ`, is at least
    the lengths of the site `s`. -/
def norm (c : Contents A) (H : Hints A) (σ : AEnv A) (s : Nat) : Contents A :=
  match c.below with
  | some (x, d, low) =>
    if (σ.get x).within Flat.ints && !(cmpLe (H.len s).int (add (σ.get x).int (const d))).2 then
      { c with rest := low, below := none }
    else c
  | none => c

end Contents

/-- What the analysis knows of a function that is only used in calls with all its
    arguments. -/
structure FnInfo where
  /-- Its last parameter: the key of its `AState.entries`. -/
  last : Var
  /-- The number of its parameters. -/
  arity : Nat
  /-- Its parameters. -/
  params : List Var
  /-- The sites of the arrays that it may reach without its arguments: through its free
      names, or the functions of `AState.fns` it calls. -/
  reach : List Nat
  /-- The names it uses from outside, without those that DIVA reserves. Each call sees the
      same value for them, so the facts at its start may relate them to its parameters. -/
  free : List Var := []
  /-- It calls itself/ is a loop. -/
  recursive : Bool := false

/-- For each `(x, s)`: the arrays of the site `s` at the start of the function whose last
    parameter is `x` (`AState.entries`). -/
abbrev Entries (A : Type) := List ((Var × Nat) × Contents A)

/-- For each `x`: the facts and the linear facts at the start of the function whose last
    parameter is `x` (`AState.entryRels`). -/
abbrev EntryRels (A : Type) := List (Var × List (Diff Node A) × List Lin)

/-- The state of the analysis: the store, only with `ext`, and the facts (`rels`). Without
    `ext`, the facts are the only part used, and a body starts with nothing known. -/
structure AState (A : Type) where
  /-- The sites whose current elements the analysis knows. A read of another site gives
      its hint `!s`. -/
  store : List (Nat × Contents A) := []
  /-- The functions in scope that are only used in calls with all their arguments. -/
  fns : List (Var × FnInfo) := []
  /-- `(y, x, d)`: the name `y` is `x + d`. From `let y = x + d`, through `let`s. -/
  defs : List (Var × Var × Int) := []
  /-- `((x, s), c)`: the hint on the arrays of the site `s` at the start of the function whose
      last parameter is `x`. Each call checks it (`entryFails`). Without it, the function
      starts without the elements of `s`. -/
  entries : Entries A := []
  /-- `((x, s), c)`: the arrays of the site `s` at the end of the function whose last parameter
      is `x`, for a function of `fns` defined by `let`. A call goes on with them (`afterCall`). -/
  exits : Entries A := []
  /-- `(x, fs)`: the facts `fs` at the start of the function of `fns` whose last parameter is
      `x`, between the integers and lengths in two of its parameters, or in one and a free
      name. Each call checks them (`relFails`). -/
  entryRels : EntryRels A := []
  /-- Differences between integers that hold here (`Diff.lean`): from `let`s and the conditions of
      the `if`s around. -/
  rels : List (Diff Node A) := []
  /-- `(x, s)`: the name `x` is the sum `s` of signed terms plus a constant (`sumOf`), from
      `let x = e`. `proves` reads its goals with them. -/
  sums : List (Var × List Node × Int) := []
  /-- With `ext`, the linear facts that hold here (`Lin`): from the conditions around. -/
  lins : List Lin := []
  /-- With `ext`, `(t, s)`: the integer or length `t` of a record or an array bound by `let` is
      the sum `s` (`argSum`). The checks and `relFails` read their goals with them (`readSum`). -/
  fieldSums : List (Term × List Node × Int) := []
  /-- The checks use the facts (`branch`, `proves`). Without them the check is cheaper. A
      certificate turns them off if the program is proved without them. -/
  relational : Bool := true

namespace AState
variable [NumDomain A]

/-- Nothing known. -/
def empty : AState A := {}

/-- Nothing known, using the facts if `r` (`relational`). -/
def start (r : Bool) : AState A := { relational := r }

omit [NumDomain A] in
@[simp] theorem start_relational (r : Bool) : (start r : AState A).relational = r := rfl

/-- `μ` without the current elements: a read gives the hint `!s`. -/
def forget (μ : AState A) : AState A := { μ with store := [] }

/-- The state for `e`: without the current elements if `e` is `mixed`. -/
def guard (ext : Bool) (e : Expr) (μ : AState A) : AState A :=
  if ext && e.mixed then μ.forget else μ

/-- `(x, d)` if `e` is `x + d`: a name, plus or minus constants, through `let`s. -/
def rootOf (μ : AState A) : Expr → Option (Var × Int)
  | .var y => some ((μ.defs.lookup y).getD (y, 0))
  | .binop .add a (.int n) => (μ.rootOf a).map fun (y, d) => (y, d + n)
  | .binop .add (.int n) a => (μ.rootOf a).map fun (y, d) => (y, d + n)
  | .binop .sub a (.int n) => (μ.rootOf a).map fun (y, d) => (y, d - n)
  | .letin y e1 e2 =>
    match μ.rootOf e1 with
    | some r => { μ with defs := (y, r) :: μ.defs }.rootOf e2
    -- this `y` is not the `y` outside the `let`
    | none => ({ μ with defs := μ.defs.filter (·.1 != y) }.rootOf e2).filter (·.1 != y)
  | _ => none

/-- `μ` when `x` is bound again, to the old `x` plus `k` if `k` is some. A root `x + d` of
    `defs` or an end of `below` becomes `x + (d - k)`. Without `k`, it is dropped. -/
def rebind (x : Var) (k : Option Int) (μ : AState A) : AState A :=
  let shift : Var × Int → Option (Var × Int) := fun (y, d) =>
    if y == x then k.map fun k => (y, d - k) else some (y, d)
  { μ with
    defs := μ.defs.filterMap fun (z, r) => if z == x then none else (shift r).map ((z, ·))
    store := μ.store.map fun (s, c) =>
      match c.below with
      | some (y, d, v) =>
        match shift (y, d) with
        | some (y, d) => (s, { c with below := some (y, d, v) })
        -- the elements below the end are now in `rest`
        | none => (s, { c with rest := c.all, below := none })
      | none => (s, c) }

/-- `l.filter p`, without a copy when every element passes. -/
def keepAll {α : Type} (p : α → Bool) (l : List α) : List α := if l.all p then l else l.filter p

omit [NumDomain A] in
@[simp] theorem keepAll_eq {α : Type} (p : α → Bool) (l : List α) : keepAll p l = l.filter p := by
  unfold keepAll
  split
  · rename_i h
    exact (List.filter_eq_self.mpr fun a ha => List.all_eq_true.mp h a ha).symm
  · rfl

/-- The sum `(y, s)` of `sums` is about `x`. -/
def sumMentions (x : Var) (p : Var × List Node × Int) : Bool :=
  p.1 == x || p.2.1.any (·.mentions x)

/-- A root of `defs`, an end of `below`, a fact or a sum is about `x`. -/
def mentions (μ : AState A) (x : Var) : Bool :=
  μ.defs.any (fun (z, y, _) => z == x || y == x) ||
    μ.store.any (fun (_, c) => c.below.any (·.1 == x)) ||
    μ.rels.any (fun f => (Relation.terms f).any (·.mentions x)) || μ.sums.any (sumMentions x) ||
    μ.lins.any (fun l => l.ns.any (·.mentions x)) ||
    μ.fieldSums.any fun (t, ns, _) => t.mentions x || ns.any (·.mentions x)

/-- `μ` without the facts and sums about `x`. In its linear facts, `x` is replaced by its sum
    if it has one. -/
def forgetFacts (μ : AState A) (x : Var) : AState A :=
  let lins := match μ.sums.lookup x with
    | some s => μ.lins.map (Lin.subst x s)
    | none => μ.lins
  { μ with rels := keepAll (fun f => !(Relation.terms f).any (·.mentions x)) μ.rels
           sums := keepAll (fun p => !sumMentions x p) μ.sums
           lins := keepAll (fun l => !l.ns.any (·.mentions x)) lins
           fieldSums := keepAll (fun (t, ns, _) => !t.mentions x && !ns.any (·.mentions x))
             μ.fieldSums }

/-- `n` read with `fieldSums`: the sum of its term if it has one. -/
def readNode (μ : AState A) (n : Node) : List Node × Int :=
  match μ.fieldSums.find? (·.1 == n.t) with
  | some (_, ns, d) => if n.pos then (ns, d) else (ns.map Signed.neg, -d)
  | none => ([n], 0)

/-- `Σ ns + d`, each term read with `fieldSums` (`readNode`). -/
def readSum (μ : AState A) (ns : List Node) (d : Int) : List Node × Int :=
  if μ.fieldSums.isEmpty then (ns, d) else
  let (ms, e) := ns.foldl (init := ([], d)) fun (ms, e) n =>
    let (ns', d') := μ.readNode n
    (ms ++ ns', e + d')
  (cancel ms, e)

/-- `t + d`, with `t` read with `fieldSums` if it stays one term. -/
def readTerm (μ : AState A) (p : Node × Int) : Node × Int :=
  match μ.readSum [p.1] p.2 with
  | ([], e) => (.zero, e)
  | ([t], e) => (t, e)
  | _ => p

/-- The goal `Σ ns ≤ k` read with `fieldSums` (`readSum`). -/
def readLin (μ : AState A) (l : Lin) : Lin :=
  let (ns, e) := μ.readSum l.ns 0
  ⟨ns, l.k - e⟩

/-- The sums of `μ`, as names bound in `sumOf`. -/
def sumEnv (μ : AState A) : List (Var × Option (List Node × Int)) :=
  μ.sums.map fun (x, s) => (x, some s)

/-- A name of `e` has a sum in `μ`: reading `e` with `sumEnv` may change it. -/
def hasSums (μ : AState A) (e : Expr) : Bool :=
  !μ.sums.isEmpty && (freeNames [] e).any fun y => (μ.sums.lookup y).isSome

/-- `μ` without anything about `x`, for a new `x`: the roots and ends of `below` (`rebind`), and
    the facts. A name that DIVA reserves, such as `%r`, is bound many times. -/
def forgetName (μ : AState A) (x : Var) : AState A :=
  (μ.rebind x none).forgetFacts x

/-- `μ` without anything about the names `xs`. -/
def forgetNames (μ : AState A) (xs : List Var) : AState A :=
  xs.foldl forgetName μ

/-- The facts that the state `μ` keeps: none without `relational`, else those between two terms
    (`Diff.between`), only on names and `0` unless `ext` (`Diff.noLen`). -/
def keeps (ext : Bool) (μ : AState A) (f : Diff Node A) : Bool :=
  μ.relational && f.between && (ext || f.noLen)

/-- For `let x = y.q`, the path `q` of fields of `y`, where both name the same record or array:
    each field or length in `y.q` in the facts of `μ` is that of `x`. -/
def copies (μ : AState A) (x : Var) (e1 : Expr) : List (Diff Node A) :=
  match pathOf e1 with
  | some (y, q) =>
    if y == x then [] else
    let ren (n : Node) := (n.t.rename y q x).map (·, n.t)
    -- the renamed terms of the facts, in their order
    let ps := μ.rels.foldr (init := []) fun f ps =>
      let ps := match ren f.b with | some p => p :: ps | none => ps
      match ren f.a with | some p => p :: ps | none => ps
    ps.eraseDups.map fun (t, t') => Diff.eq ⟨t, true⟩ ⟨t', true⟩ 0
  | none => []

/-- The integer at the path `p` of fields of `a`, or with `l` the length of the array there,
    as a sum of terms plus a constant (`Term.at`). `env` has the `let`s around that bind a sum
    (`sumOf`). After `let y = e1` with `e1` not a sum, a term of `y` is read in `e1`: the values
    are immutable. In `e2`, `y` and the sums that mention it are no longer those of `env`. -/
partial def argSum (env : List (Var × Option (List Node × Int))) (a : Expr) (p : List Nat)
    (l : Bool) : Option (List Node × Int) :=
  match a, p with
  | .record es, i :: p => es[i]?.bind fun e => argSum env e p l
  | .alloc _ n _, [] => if l then sumOf env n else none
  | .letin y e1 e2, p =>
    match sumOf env e1 with
    | some s => argSum ((y, some s) :: env) e2 p l
    | none =>
      let inner := env.filterMap fun (z, s) =>
        if z == y then none else some (z, s.bind fun s => if s.1.any (·.mentions y) then none else s)
      (argSum inner e2 p l).bind fun (ns, d) =>
      ns.foldlM (init := ([], d)) fun (ms, e) n =>
        match n.t.view with
        | some (z, q, l') =>
          if z == y then
            (argSum env e1 q l').map fun (ts, d') =>
              if n.pos then (ms ++ ts, e + d') else (ms ++ ts.map Signed.neg, e - d')
          else some (ms ++ [n], e)
        | none => some (ms ++ [n], e)
  | a, p =>
    if p.isEmpty && !l then sumOf env a
    else (pathOf a).bind fun (y, q) =>
      (rootIn env y).map fun z => ([⟨Term.at z (q ++ p) l, true⟩], 0)

/-- `argSum` when it is one term plus a constant. -/
def argAt (env : List (Var × Option (List Node × Int))) (a : Expr) (p : List Nat)
    (l : Bool) : Option (Node × Int) :=
  match argSum env a p l with
  | some ([], d) => some (.zero, d)
  | some ([t], d) => some (t, d)
  | _ => none

/-- The paths of fields to the integers (`false`) and to the arrays (`true`) of the argument
    `a`: from its form, else from its value in `σ` (`Flat.paths`). `env` has the names of the
    `let`s around `a`, with their definitions. -/
partial def argPaths (σ : AEnv A) (env : List (Var × Expr)) :
    Expr → List (List Nat × Bool)
  | .record es => es.zipIdx.flatMap fun (e, i) => (argPaths σ env e).map fun (p, l) => (i :: p, l)
  | .alloc .. => [([], true)]
  | .letin y e1 e2 => argPaths σ ((y, e1) :: env) e2
  | a => match pathOf a with
    | some (y, q) => match env.lookup y with
      | some e1 => (argPaths σ env e1).filterMap fun (p, l) =>
        if q.isPrefixOf p then some (p.drop q.length, l) else none
      | none => ((σ.get y).flat.atPath q).paths
    | none => [([], false)]

/-- The linear facts of `μ` copied for `let x = y.q`, as in `copies`. -/
def copyLins (μ : AState A) (x : Var) (e1 : Expr) : List Lin :=
  match pathOf e1 with
  | some (y, q) =>
    if y == x then [] else
    μ.lins.filterMap fun l =>
      if l.ns.any (·.mentions x) then none else
      let ns := l.ns.map fun n => match n.t.rename y q x with
        | some t => ⟨t, n.pos⟩
        | none => n
      if ns == l.ns then none else some ⟨ns, l.k⟩
  | none => []

/-- The facts for `e2` in `let x = e1 in e2`: `x = e1` (`letFacts`), or the condition `c` if
    `e1` is `assert c`, with `ext` those of `copies`, and those of `μ` not about the older
    `x`. -/
def bindFacts (ext : Bool) (σ : AEnv A) (x : Var) (e1 : Expr) (μ : AState A) : AState A :=
  let facts := match e1 with
    -- after `assert c`, the facts of `c` hold. Those about `x` are about the older `x`.
    | .assert c =>
      (condFacts c true).filter fun (f : Diff Node A) => !(Relation.terms f).any (·.mentions x)
    | _ => letFacts x e1
  let copies := if ext then μ.copies x e1 else []
  -- `x` as a sum of terms, not about the older `x`. With `ext`, a constant is a sum too.
  let sums := match e1, sumOf μ.sumEnv e1 with
    | .assert _, _ | _, none => []
    | _, some (ns, d) =>
      if μ.relational && (ns.any (·.links) || ext && ns.isEmpty) && !ns.any (·.mentions x) &&
        (ext || ns.all (·.noLen)) then [(x, ns, d)] else []
  -- with `ext`, the linear facts of `assert c` and the copies
  let lins := if !ext || !μ.relational then [] else
    (match e1 with
      | .assert c => (condLinsIn [] c true).filter fun l => !l.ns.any (·.mentions x)
      | _ => []) ++ μ.copyLins x e1
  -- with `ext`, the integers and lengths of a record or an array as sums (`argAt`), or those of
  -- `y.q` for `let x = y.q`
  let fieldSums := if !ext then [] else match pathOf e1 with
    | some (y, q) =>
      if y == x then [] else μ.fieldSums.filterMap fun (t, s) =>
        if s.1.any (·.mentions x) then none else (t.rename y q x).map (·, s)
    | none => (argPaths σ [] e1).filterMap fun (p, l) =>
      if p.isEmpty && !l then none else
      (argSum [] e1 p l).bind fun (ts, d) =>
        let (ns, e) := μ.readSum ts d
        if ns.any (·.mentions x) then none else some (Term.at x p l, ns, e)
  let μ := μ.forgetFacts x
  { μ with rels := facts.filter (keeps ext μ) ++ copies ++ μ.rels, sums := sums ++ μ.sums,
           lins := lins ++ μ.lins, fieldSums := fieldSums ++ μ.fieldSums }

/-- The state for `e2` in `let x = e1 in e2`: its facts (`bindFacts`), and with `ext`, `x` is in
    `defs` if `e1` is `y + d`. -/
def bindLet (ext : Bool) (σ : AEnv A) (x : Var) (e1 : Expr) (μ : AState A) : AState A :=
  let μ := μ.bindFacts ext σ x e1
  -- `defs` and the store are only used with `ext`
  if !ext then μ else
  match μ.rootOf e1 with
  | some (y, d) =>
    -- `let x = x + d`: the new `x` has no root
    if y == x then μ.rebind x (some d)
    else
      let μ := μ.rebind x none
      { μ with defs := (x, (y, d)) :: μ.defs }
  | none => μ.rebind x none

theorem bindLet_rels (ext : Bool) (σ : AEnv A) (x : Var) (e1 : Expr) (μ : AState A) :
    (μ.bindLet ext σ x e1).rels = (μ.bindFacts ext σ x e1).rels := by
  simp only [bindLet]
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem bindLet_sums (ext : Bool) (σ : AEnv A) (x : Var) (e1 : Expr) (μ : AState A) :
    (μ.bindLet ext σ x e1).sums = (μ.bindFacts ext σ x e1).sums := by
  simp only [bindLet]
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- The state for the branch of `if c` where `c` is `b`: with the facts that `c` gives. -/
def assumeRel (ext : Bool) (c : Expr) (b : Bool) (μ : AState A) : AState A :=
  { μ with rels := (condFacts c b).filter (keeps ext μ) ++ μ.rels
           lins := (if ext && μ.relational then condLinsIn [] c b else []) ++ μ.lins }

/-- The fact `t - zero ∈ d` for a positive term `t`, where `d` describes the values of `t` in
    `σ`, if they are integers. Its forms (`orient`) give those of `-t`.

    Note: kind of like adding a edge to the artificial vertex in difference logic graphs. -/
def termFact (H : Hints A) (σ : AEnv A) (n : Node) : Option (Diff Node A) :=
  if !n.pos then none else
  match n.t with
  | .var x =>
    let a := σ.get x
    if a.within Flat.ints then some ⟨n, .zero, a.int⟩ else none
  | .len x =>
    let a := σ.get x
    if a.arrsOnly then some ⟨n, .zero, (Hints.joinAt H.len a.arrs).int⟩ else none
  | .field x p =>
    let a := AVal.ofFlat ((σ.get x).flat.atPath p)
    if a.within Flat.ints then some ⟨n, .zero, a.int⟩ else none
  | .fieldLen x p =>
    let a := AVal.ofFlat ((σ.get x).flat.atPath p)
    if a.arrsOnly then some ⟨n, .zero, (Hints.joinAt H.len a.arrs).int⟩ else none
  | .zero => none

/-- The facts of `μ` connected to the terms `ts`. A fact on `-x` is about `x` (`orient`). -/
def linked (μ : AState A) (ts : List Node) : List (Diff Node A) :=
  Relation.connected Signed.links μ.rels ts

/-- The facts of `rs` connected to the terms `ts`, with the values in `σ` of their terms
    (`termFact`). None if no relation is connected to `ts`. -/
def factsIn (rs : List (Diff Node A)) (H : Hints A) (σ : AEnv A) (ts : List Node) :
    List (Diff Node A) :=
  match Relation.connected Signed.links rs ts with
  -- no relation: the values of `σ` say it all
  | [] => []
  | fs =>
    let ts := (ts ++ fs.flatMap Relation.terms).eraseDups
    fs ++ ts.filterMap (termFact H σ)

/-- The facts of `μ` connected to the terms `ts` (`linked`, `factsIn`). -/
def facts (μ : AState A) (H : Hints A) (σ : AEnv A) (ts : List Node) : List (Diff Node A) :=
  factsIn μ.rels H σ ts

/-- The integers and lengths of `fieldSums` that are one term plus a constant, as
    differences. They are only made for a query, so the state doesn't grow. -/
def fieldEqs (μ : AState A) : List (Diff Node A) :=
  μ.fieldSums.filterMap fun (t, ns, d) => match ns with
    | [n] => some (Diff.eq ⟨t, true⟩ n d)
    | _ => none

/-- What the fact `f` says of the term `t`: `zero - t ∈ d` gives `t ∈ 0 - d`, `zero - (-t) ∈ d`
    gives `t ∈ d`, and `t - (-t) ∈ d` gives `t ∈ d / 2` rounded inward: the floor of `d / 2`
    (`d >> 1`) meets its ceiling. -/
def boundAt (t : Term) (f : Diff Node A) : Option A :=
  if f.b.t = t then
    if f.a = .zero then some (if f.b.pos then sub (const 0) f.d else f.d)
    else if f.a = ⟨t, true⟩ ∧ f.b.pos = false then
      some (meet (shr f.d (const 1)) (sub (const 0) (shr (sub (const 0) f.d) (const 1))))
    else none
  else none

/-- What the fact `f` says of `x` (`boundAt`). -/
def bound (x : Var) (f : Diff Node A) : Option A := boundAt (.var x) f

/-- `a`, the value of `x`, narrowed by the facts of `fs` (`bound`). -/
def narrow (fs : List (Diff Node A)) (x : Var) (a : AVal A) : AVal A :=
  if a.within Flat.ints then
    AVal.ofInt (fs.foldl (fun d f => ((bound x f).map (meet d)).getD d) a.int)
  else a

/-- With `ext`, `σ` with the integers in the fields of its records narrowed by the facts of `fs`
    (`boundAt`). -/
def narrowFields (ext : Bool) (fs : List (Diff Node A)) (σ : AEnv A) : AEnv A :=
  if !ext then σ else
  fs.foldl (init := σ) fun σ f => match f.b.t, boundAt f.b.t f with
    | .field x p, some d =>
      σ.map fun (y, a) => (y, if y == x then { a with toFlat := a.toFlat.narrowAt d p } else a)
    | _, _ => σ

@[simp] theorem narrowFields_false (fs : List (Diff Node A)) (σ : AEnv A) :
    narrowFields false fs σ = σ := rfl

/-- `σ` in the branch of `if c` where `c` is `b`, narrowed by the facts (not with `opt` or
    without `relational`). `none` if the facts contradict. If the values of `σ` already give
    `c`, it adds no fact. -/
def branch (opt ext : Bool) (H : Hints A) (c : Expr) (b : Bool) (μ : AState A) (σ0 : AEnv A) :
    Option (AEnv A) :=
  (σ0.assume c b).bind fun σ =>
    if opt || !μ.relational || (σ0.assume c !b).isNone then some σ
    else
      let ts := ((condFacts c b : List (Diff Node A)).filter (ext || ·.noLen)).flatMap Relation.terms
      let fs := (μ.assumeRel ext c b).facts H σ ts
      if fs.isEmpty then some σ
      else
        let rs := Relation.chains fs ts
        if Relation.contradict fs rs then none
        else
          -- the bounds from `zero`, and `x - (-x) ∈ d` for a term `x` of `c`
          let near := Relation.reach fs .zero ++ rs.filter fun f => f.b == f.a.neg
          some <| narrowFields ext near (σ.map fun p => (p.1, narrow near p.1 p.2))

/-- `σ` for the code after `e1`. After `assert c`, `c` holds, as in the branch of an `if`
    (`branch`). `none` if `c` can't hold: the code after `e1` never runs. -/
def afterAssert (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) :
    Expr → Option (AEnv A)
  | .assert c => μ.branch opt ext H c true σ
  | _ => some σ

/-- The facts of `μ` and the values of `σ` give `c`: `c` is a comparison of terms, or `&&` of
    them (`exactGoals`, with the names of `env` read as sums), and a fact that the chains from
    its first term reach gives each goal. -/
def provesIn (ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A)
    (env : List (Var × Option (List Node × Int))) (c : Expr) : Bool :=
  match exactGoals env c with
  | some gs =>
    let fs := μ.facts H σ (gs.flatMap fun g => [g.a, g.b])
    -- without `ext`, only names and `0` (`keeps`)
    (ext || gs.all fun g => g.a.noLen && g.b.noLen) &&
      gs.all fun g => g.trivial || (Relation.reach fs g.a).any g.decides
  | none => false

/-- The facts connected to the terms `ts`, with the differences of `fieldEqs` (`factsIn`),
    else the intervals of these terms. -/
def factsOr (μ : AState A) (H : Hints A) (σ : AEnv A) (ts : List Node) : List (Diff Node A) :=
  match factsIn (μ.fieldEqs ++ μ.rels) H σ ts with
  | [] => ts.eraseDups.filterMap (termFact H σ)
  | fs => fs

/-- The facts give `Σ ns ≤ k`: as a difference (`pairOf`), or as one once a linear fact
    `Σ ms ≤ k'` with a term of `ns` is taken away, `Σ ns - Σ ms ≤ k - k'`. -/
def givesSum (μ : AState A) (H : Hints A) (σ : AEnv A) (ns : List Node) (k : Int) : Bool :=
  let diff (ns : List Node) (k : Int) : Bool := match pairOf ns with
    | some (x, y) =>
      let q := Diff.le x y k
      Relation.gives (μ.factsOr H σ (Relation.terms q)) q
    | none => false
  diff ns k || μ.lins.any fun l =>
    l.ns.any ns.contains && diff (cancel (ns ++ l.ns.map Signed.neg)) (k - l.k)

/-- The facts of `μ` and the values of `σ` give `c` (`provesIn`), else they do once the names
    of `sums` are read as their sums. With `ext`, the values of `σ` alone may give `c`, and so
    may sums of more terms (`exactLins`, `givesSum`): their opposite terms cancel, and linear
    facts apply. They give `a ≠ b` if they give `a < b` or `b < a`. -/
def provesOne (ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) (c : Expr) : Bool :=
  -- the goals read with `fieldSums`, when the differences can't read a goal, the reading
  -- changes one, or a linear fact is about one
  let lin (c : Expr) (env : List (Var × Option (List Node × Int))) :=
    (exactLins env c).any fun gs =>
      let rs := gs.map μ.readLin
      ((exactGoals env c).isNone || rs != gs ||
          rs.any fun g => μ.lins.any (·.ns.any fun m => g.ns.any (·.t == m.t))) &&
        rs.all fun g => μ.givesSum H σ g.ns g.k
  let lins (c : Expr) := lin c [] || μ.hasSums c && lin c μ.sumEnv
  μ.relational &&
    (μ.provesIn ext H σ [] c || μ.hasSums c && μ.provesIn ext H σ μ.sumEnv c ||
      ext && ((σ.assume c false).isNone || lins c || match c with
        | .binop .ne a b => lins (.binop .lt a b) || lins (.binop .lt b a)
        | _ => false))

/-- The facts of `μ` and the values of `σ` give `c`: each part of `c₁ && c₂` by itself, and
    a condition by any way of `provesOne`. -/
def proves (ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) : Expr → Bool
  | .ite c₁ c₂ (.bool false) => μ.proves ext H σ c₁ && μ.proves ext H σ c₂
  | c => μ.provesOne ext H σ c

/-- `op` may fail on `a` and `b` (`opMayFail`), unless it divides integers by an `eb` that the
    facts prove is not `0`. -/
def binopMayFail (ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) (op : BinOp) (eb : Expr)
    (a b : AVal A) : Bool :=
  opMayFail op a b && !((op == .div || op == .mod) && a.within Flat.ints && b.within Flat.ints &&
    μ.proves ext H σ (.binop .ne eb (.int 0)))

/-- `a.(i)` is in bounds (`inBounds`), or `0 <= i` and the facts and the values of `σ` give
    `i < len a` (`givesSum`), with `i` a sum, its names read as their sums if needed. `ea` and
    `ei` are the expressions of `a` and `i`. -/
def inBoundsAt (μ : AState A) (H : Hints A) (σ : AEnv A) (ea ei : Expr) (a i : AVal A) : Bool :=
  -- `Σ xs + d < n + k`
  let below (env : List (Var × Option (List Node × Int))) := match argAt [] ea [] true, sumOf env ei with
    | some (n, k), some (xs, d) =>
      let (ns, e) := μ.readSum (xs ++ [n.neg]) 0
      μ.givesSum H σ (cancel ns) (k - 1 - d - e)
    | _, _ => false
  inBounds H a i ||
    i.within Flat.ints && !(cmpLe (const 0) i.int).2 &&
      (below [] || μ.hasSums ei && below μ.sumEnv)

/-- The current elements of the site `s`, if known. -/
def get? (μ : AState A) (s : Nat) : Option (Contents A) := μ.store.lookup s

/-- `μ`, with `c` for the site `s`. -/
def set (μ : AState A) (s : Nat) (c : Contents A) : AState A :=
  { μ with store := (s, c) :: μ.store.filter (·.1 != s) }

/-- The current elements of the site `s`, or its hint `!s` for each element. -/
def contents (μ : AState A) (H : Hints A) (s : Nat) : Contents A :=
  (μ.get? s).getD { rest := H.cell s }

/-- The elements of the site `s` that a read at the index `i`, of value `ai`, may give. -/
def read (μ : AState A) (H : Hints A) (σ : AEnv A) (s : Nat) (i : Expr) (ai : A) : Flat A :=
  match μ.get? s with
  | none => H.cell s
  | some c =>
    if leq ai bot then Flat.bot
    else match asConst ai with
      | some k => if k < 0 then Flat.bot else c.elemIn σ k.toNat
      | none =>
        let all := (c.rest.join c.low).join (c.elemsAt ai)
        match c.below, μ.rootOf i with
        -- `i` is below the end of `below`
        | some (x, d, low), some (y, e) => if x == y && e < d then low.join (c.elemsAt ai) else all
        | _, _ => all

/-- `μ` after writing `v` at the index `i`, of value `ai`, of an array of one of the sites
    `ss`. -/
def write (μ : AState A) (ss : List Nat) (i : Expr) (ai : A) (v : Flat A) : AState A :=
  -- no index: the write never happens
  if leq ai bot then μ
  else ss.foldl (init := μ) fun μ s =>
    -- the only array that the write may change
    let one := ss.length == 1
    match μ.get? s with
    | none => μ
    | some c =>
      -- a write at the end of `below`: it grows by one
      let atEnd := match c.below, μ.rootOf i with
        | some (x, d, _), some (y, e) => x == y && e == d
        | _, _ => false
      if atEnd && one && c.single then
        μ.set s { c with
          below := c.below.map fun (x, d, low) => (x, d + 1, low.join v)
          elems := c.elems.map fun (k, a) => (k, if (cmpEq (const k) ai).1 then a.join v else a) }
      else match asConst ai with
        | some k =>
          if k < 0 then μ
          else
            let new := if one && c.single then v else (c.elem k.toNat).join v
            μ.set s { c with elems := (k.toNat, new) :: c.elems.filter (·.1 != k.toNat) }
        | none => μ.set s (c.joinAll v)

/-- `μ` after `Array.make` at the site `s`, with elements `v`, in the environment `σ`. -/
def alloc (μ : AState A) (H : Hints A) (σ : AEnv A) (s : Nat) (v : Flat A) : AState A :=
  let inHints := H.any (fun (k, a) => match k with | .cell _ => a.mentions s | _ => false) ||
    μ.entries.any (·.2.mentions s)
  let fresh := !σ.any (·.2.flat.mentions s) && !inHints && !μ.store.any (·.2.mentions s)
  if fresh then μ.set s { rest := v, single := true }
  else match μ.get? s with
    | some c => μ.set s { c.joinAll v with single := false }
    | none => μ

/-- `μ` with the definitions of `μ₀` (`sums`, `fieldSums`). The names are immutable, so a
    definition holds in the whole scope of its names, whatever branch ran. After an `if` or a
    `let`, the definitions are those of the state before it. -/
def defsOf (μ₀ μ : AState A) : AState A :=
  { μ with sums := μ₀.sums, fieldSums := μ₀.fieldSums }

/-- `μ₁` and `μ₂` after the two branches of an `if`: each current element may be that of
    either branch. The facts and roots are those that hold after both. The definitions are
    those of `μ₁`: the caller puts back those of the state before the `if` (`defsOf`). -/
def join (μ₁ μ₂ : AState A) : AState A :=
  { μ₁ with
    store := μ₁.store.filterMap fun (s, c) => (μ₂.get? s).map fun d => (s, c.join d)
    rels := Relation.joinAll μ₁.rels μ₂.rels
    lins := Lin.joinAll μ₁.lins μ₂.lins
    defs := μ₁.defs.filter fun (x, r) => μ₁.defs.lookup x == some r && μ₂.defs.lookup x == some r }

/-- The current elements at the start of the function whose last parameter is `x`: its
    `entries`. -/
def entryOf (μ : AState A) (x : Var) : List (Nat × Contents A) :=
  μ.entries.filterMap fun ((y, s), c) => if y == x then some (s, c) else none

/-- The state after a call of the function whose last parameter is `x`: the arrays hold the
    values of its `exits`, and the other sites are unknown. `below` is dropped, as its end is
    a name of the function. -/
def afterCall (μ : AState A) (x : Var) : AState A :=
  { μ with store := μ.exits.filterMap fun ((y, s), c) =>
      if y == x then some (s, { c with rest := c.all, below := none }) else none }

/-- The state at the end of the last body of `fun _ -> b`, whose last parameter is `x`, from
    the state `μ` after `b`. If `b` is a `fun`, its run already found the exits of `x`: their
    sites. -/
def lastState (b : Expr) (x : Var) (μ : AState A) : AState A :=
  if b.isLam then { μ with store := μ.exits.filterMap fun ((y, s), c) => if y == x then some (s, c) else none }
  else μ

/-- The join of the states `μs`, or `μ` if there are none. -/
def joinAll (μ : AState A) : List (AState A) → AState A
  | [] => μ
  | μ₁ :: μs => μs.foldl join μ₁

/-- `μ`, with the `exits` of the function `fn` whose last parameter is `x`: the sites of `μe`,
    the state at the end of its last body. Not the sites that `fn` allocates: a new array
    there isn't one of the caller. -/
def withExits (μ μe : AState A) (x : Var) (fn : Expr) : AState A :=
  let allocs (s : Nat) := fn.count (fun | .alloc t _ _ => t == s | _ => false) > 0
  { μ with exits := (μe.store.filter fun (s, _) => !allocs s).map (fun (s, c) => ((x, s), c)) ++
      μ.exits.filter (·.1.1 != x) }

/-- The state at the start of the function whose last parameter is `x`. If the function
    is in `fns`, the arrays hold the values of its `entries`. Otherwise nothing is known
    about the arrays. -/
def enter (μ : AState A) (x : Var) : AState A :=
  if μ.fns.any (·.2.last == x) then
    let (fs, ls) := (μ.entryRels.lookup x).getD ([], [])
    { μ with store := μ.entryOf x, rels := fs ++ μ.rels, lins := ls ++ μ.lins }
  else μ.forget

/-- The state for `b` in `fun x -> b`: without the facts and roots about another `x`, and that
    at the start of the body if `b` is the last body (`enter`). Without `ext`, nothing
    known. -/
def body (ext : Bool) (x : Var) (b : Expr) (μ : AState A) : AState A :=
  if ext then
    let μ := if μ.mentions x then μ.forgetName x else μ
    if !b.isLam then (μ.enter x).guard true b else μ
  else start μ.relational

/-- `μ`, with the function `f`, defined as `fn` in `σ`, in `fns` if every use of `f` in
    `scopes` is a call with all its arguments. -/
def direct (ext : Bool) (f : Var) (fn : Expr) (σ : AEnv A) (scopes : List Expr)
    (μ : AState A) : AState A :=
  let ps := lamParams fn
  if ext then
    match ps.getLast? with
    | some x =>
      if scopes.all (·.callsOnly f ps.length) then
        -- the sites of the free names, and those that the functions they call reach
        let reach := (freeNames [] fn).flatMap fun y =>
          (σ.get y).flat.sites ++ ((μ.fns.lookup y).map (·.reach)).getD []
        let names := freeNames [] fn
        let free := names.filter fun y => y.id ≥ 0
        let info := { last := x, arity := ps.length, params := ps, reach := reach.eraseDups, free,
                      recursive := names.contains f }
        { μ with fns := (f, info) :: μ.fns }
      else μ
    | none => μ
  else μ

/-- The state for `e1` in `let x = e1 in e2`. -/
def first (ext : Bool) (x : Var) (e1 e2 : Expr) (σ : AEnv A) (μ : AState A) : AState A :=
  if ext then (μ.direct ext x e1 σ [e2]).guard ext e1 else μ

/-- The function of `fns` that `e` calls with all its arguments. -/
def callee? (μ : AState A) (e : Expr) : Option FnInfo :=
  match e.spine with
  | (.var f, args) => (μ.fns.lookup f).filter (·.arity == args.length)
  | _ => none

/-- The claims that the call `e`, in `σ`, makes on the `entries` of the function it calls,
    for each site the function may reach (`FnInfo.reach`, the argument sites `args`) or that
    already has an entry. -/
def entryClaims (μ : AState A) (H : Hints A) (σ : AEnv A) (e : Expr) (args : List Nat) :
    List ((Var × Nat) × Contents A) :=
  match μ.callee? e with
  | some fn =>
    let x := fn.last
    let old := μ.entryOf x
    let sites := ((fn.reach ++ args).filter (μ.get? · |>.isSome) ++ old.map (·.1)).eraseDups
    let pairs := fn.params.zip e.spine.2
    sites.map fun s =>
      let c := (μ.contents H s).norm H σ s
      let idx := (c.idx ++ ((old.lookup s).map (·.idx)).getD []).eraseDups
      -- the argument `a` is the end of `below`
      let atEnd (a : Expr) := match c.below with
        | some (y, d, _) => μ.rootOf a == some (y, d)
        | none => false
      -- the argument `a` is `0` or less
      let nonPos (a : Expr) := match a, μ.rootOf a with
        | .int n, _ => decide (n ≤ 0)
        | _, some (y, d) =>
          (σ.get y).within Flat.ints && !(cmpLe (add (σ.get y).int (const d)) (const 0)).2
        | _, none => false
      -- the parameter of `below` at the start: that of the entry, else one whose argument
      -- is the end of `below`, else one whose argument is `0` or less (a loop starts)
      let seg : Option (Var × Expr) := match (old.lookup s).bind (·.below) with
        | some (p, _, _) => (pairs.lookup p).map (p, ·)
        | none =>
          (pairs.find? fun (_, a) => atEnd a).orElse fun _ => pairs.find? fun (_, a) => nonPos a
      let below := seg.map fun (p, a) =>
        (p, (0 : Int), if atEnd a then c.low else if nonPos a then Flat.bot else c.all)
      -- the elements of the current `below` are below `p` only if `p` is its end
      let rest := if seg.any fun (_, a) => atEnd a then c.rest else c.all
      ((x, s), { rest, elems := idx.map fun k => (k, c.elemIn σ k), below, single := c.single })
  | none => []

/-- The term `n` of the function called, as a term here plus a constant: a term in a parameter
    is that in its argument (`pairs`, `argAt`). `none` if the argument has no such term. -/
def hereOf (pairs : List (Var × Expr)) (n : Node) : Option (Node × Int) :=
  match n.t.view with
  | some (p, path, l) =>
    match pairs.lookup p with
    | some a => (argAt [] a path l).map fun (t, d) => if n.pos then (t, d) else (t.neg, -d)
    | none => some (n, 0)
  | none => some (n, 0)

/-- For a call `e` of a function of `fns`: the relations here between the integers and the
    lengths in its parameters and free names (`FnInfo.free`), as facts at its start, the
    intervals of these terms apart (`termFact`), and the linear facts on these terms. -/
def relClaim (μ : AState A) (H : Hints A) (σ : AEnv A) (e : Expr) :
    Option (Var × List (Diff Node A) × List (Diff Node A) × List Lin) :=
  (μ.callee? e).map fun fn =>
    let args := fn.params.zip e.spine.2
    -- each integer or length `c` of a parameter is `t + d`, with `t` a term here
    let ps : List (Node × Node × Int) := args.flatMap fun (p, a) =>
      (argPaths σ [] a).filterMap fun (path, l) =>
        let c : Node := ⟨Term.at p path l, true⟩
        (hereOf args c).map fun (t, d) => (c, t, d)
    let free (n : Node) : Bool := fn.free.any n.mentions
    let fs := μ.linked (ps.map (·.2.1))
    -- the facts here between two terms of free names
    let between := μ.rels.filter fun f => free f.a && free f.b
    -- the interval of `c = t + d` is that of `t` plus `d`
    let zero : Node := ⟨.zero, true⟩
    let ivs := ps.filterMap fun (c, t, d) =>
      if t.t == .zero then some ⟨c, zero, const d⟩
      else ((termFact H σ ⟨t.t, true⟩).bind (Relation.orient · t)).map fun g =>
        ⟨c, zero, add g.d (const d)⟩
    let freeIvs := fn.free.flatMap fun x =>
      (argPaths σ [] (.var x)).filterMap fun (p, l) => termFact H σ ⟨Term.at x p l, true⟩
    -- a term `n` here as a term of the start, plus what it adds to the bound: `t = c - d`
    let atStart (n : Node) : Option (Node × Int) :=
      if free n then some (n, 0) else
      (ps.find? fun (_, t, _) => t.t == n.t && t.t != .zero).map fun (c, t, d) =>
        if t.pos == n.pos then (c, d) else (c.neg, -d)
    let lins := μ.lins.filterMap fun l =>
      (l.ns.mapM atStart).map fun ms => ⟨ms.map (·.1), l.k + (ms.map (·.2)).sum⟩
    (fn.last, between ++ ps.flatMap (fun (c, t, d) =>
      let chains := Relation.reach fs t
      -- `c - c'`, for `c' = t' + d'` after `c` (the flip gives `c' - c`): `t - t'` plus
      -- `d - d'`
      let after := ((ps.dropWhile fun (c', _, _) => c' != c).drop 1)
      let pairs := after.filterMap fun (c', t', d') =>
        if t' == t then some (Diff.eq c c' (d - d'))
        else (chains.find? (·.b == t')).map fun f => ⟨c, c', add f.d (const (d - d'))⟩
      -- `c - u`, for a term `u` of a free name: `t - u` plus `d`
      let frees := (chains.filter (free ·.b)).map fun f => ⟨c, f.b, add f.d (const d)⟩
      pairs ++ frees ++ (if free t then [Diff.eq c t d] else [])), ivs ++ freeIvs, lins)

/-- With `ext`, a fact at the start of the function that `e` calls (`entryRels`) may not hold at
    this call: it isn't given by the facts here about the arguments. -/
def relFails (ext : Bool) (μ : AState A) (H : Hints A) (σ : AEnv A) (e : Expr) : Bool :=
  ext && match μ.callee? e with
  | some fn =>
    let here (n : Node) := (hereOf (fn.params.zip e.spine.2) n).map μ.readTerm
    let (rs, ls) := (μ.entryRels.lookup fn.last).getD ([], [])
    -- each fact `a - b ∈ d`, with `a = ta + da` and `b = tb + db`: `ta - tb ∈ d - (da - db)`
    let qs := rs.map fun f =>
      match here f.a, here f.b with
      | some (a, da), some (b, db) => some (⟨a, b, sub f.d (const (da - db))⟩ : Diff Node A)
      | _, _ => none
    -- without relations, the intervals of the terms may still give the facts
    let fs := μ.factsOr H σ (qs.filterMap id |>.flatMap Relation.terms)
    qs.any (fun | some q => !Relation.gives fs q | none => true) ||
      -- each linear fact `Σ c ≤ k`, with `c = t + d`: `Σ t ≤ k - Σ d`
      ls.any fun l => match l.ns.mapM here with
        | some ts => !μ.givesSum H σ (cancel (ts.map (·.1))) (l.k - (ts.map (·.2)).sum)
        | none => true
  | none => false

/-- A claim of `entryClaims` at the call `e`, in `σ`, isn't in its entry. -/
def entryFails (ext : Bool) (μ : AState A) (H : Hints A) (σ : AEnv A) (e : Expr) : Bool :=
  if ext then
    (μ.entryClaims H σ e []).any fun (k, c) => match μ.entries.lookup k with
      | some h => !c.leq h
      | none => false
  else false

end AState

/-! Without `ext`, only the facts of the state change. -/

@[simp] theorem AState.body_false [NumDomain A] {x : Var} {b : Expr}
    {μ : AState A} : μ.body false x b = .start μ.relational := by simp [AState.body]

@[simp] theorem AState.direct_false [NumDomain A] {f : Var} {fn : Expr} {σ : AEnv A}
    {es : List Expr} {μ : AState A} : μ.direct false f fn σ es = μ := by simp [AState.direct]

@[simp] theorem AState.first_false [NumDomain A] {x : Var} {e1 e2 : Expr} {σ : AEnv A}
    {μ : AState A} : μ.first false x e1 e2 σ = μ := by simp [AState.first]

@[simp] theorem AState.entryFails_false [NumDomain A] {μ : AState A} {H : Hints A}
    {σ : AEnv A} {e : Expr} : μ.entryFails false H σ e = false := by simp [AState.entryFails]

@[simp] theorem AState.relFails_false [NumDomain A] {μ : AState A} {H : Hints A}
    {σ : AEnv A} {e : Expr} : μ.relFails false H σ e = false := by simp [AState.relFails]

/-! ## Constructors and exceptions (unproved, see `aevalM`)

An ADT value `C v` is a constructor `C` applied to an argument `v`: an exception or a
variant. The analysis describes it by `C` (`Flat.ctors`) and `v` (`Flat.args`).
-/

/-- The values `C v` that `a` may be. -/
def AVal.ctorPart [NumDomain A] (a : AVal A) : Flat A :=
  { Flat.bot with ctor := a.ctor, ctors := a.ctors, args := a.args }

/-- `a` is only values `C v`. -/
def AVal.ctorsOnly [NumDomain A] (a : AVal A) : Bool := a.flat.leq a.ctorPart

/-- The records whose fields are described by `fs` (`Flat.fields`). -/
def AVal.recordOf [NumDomain A] (fs : Fields A) : AVal A :=
  AVal.ofFlat { Flat.bot with record := true, fields := fs }

/-- `a` may only be records with known fields, and more than `i` of them. -/
def AVal.hasField [NumDomain A] (a : AVal A) (i : Nat) : Bool :=
  a.within { Flat.bot with record := true } &&
    match a.fields with
    | some ws => decide (i < ws.length)
    | none => false

/-- `a` may be a value `c v`. -/
def AVal.mayBeCtor [NumDomain A] (a : AVal A) (c : Var) : Bool := a.ctor || a.ctors.contains c

/-- `a` may be a value `C v` with another constructor `C` than `c`. -/
def AVal.mayBeOtherCtor [NumDomain A] (a : AVal A) (c : Var) : Bool :=
  a.ctor || a.ctors.any (· != c)

/-- `a`, except the values `c v`. If `a` may be any value `C v` (`a.ctor`),
    the result still may be a value `c v`. -/
def AVal.withoutCtor [NumDomain A] (a : AVal A) (c : Var) : AVal A :=
  AVal.ofFlat { a.flat with ctors := a.ctors.erase c, args := a.args.filter (·.1 != c) }

/-- The argument `v` of a value `c v` that `a` describes, or any value if `a` may be
    any value `C v`. -/
def ctorArg [NumDomain A] (a : AVal A) (c : Var) : AVal A :=
  if a.ctor then AVal.top else AVal.ofFlat ((a.args.lookup c).getD Flat.top)

/-- The exceptions a call of `af` on `aa` may raise: those of the first summary used, or
    any exception if the call isn't known. -/
def callRaises [NumDomain A] (opt : Bool) (af aa : AVal A) : Flat A :=
  let known := match af.sum, (af.usedSums opt aa).head? with
    | some _, some S => if S.rest.isEmpty then S.raises else Flat.bot
    | some _, none => Flat.ctorV
    | none, _ => Flat.bot
  if af.fn then known.join Flat.ctorV else known

/-- The environment of the branch `C x -> h` of `match s with C x -> h | _ -> m`, where
    `vs` describes `s`: `x` is the argument of `C`, and `s`, if it is a name, is a
    value `C v`. -/
def hitEnv [NumDomain A] (σ : AEnv A) (s : Expr) (vs : AVal A) (c : Var) (x : Var) :
    AEnv A :=
  (x, ctorArg vs c) ::
    σ.bind s (AVal.ofFlat { Flat.bot with ctors := [c], args := vs.args.filter (·.1 == c) })

/-! ## Mutually recursive functions

A group `let rec f x = b and g y = c ...` is a chain of `letand` that ends with a `letrec`
(`Expr.group`). The analysis checks the bodies of all the functions of the group
together. Each function `m = (g, y, c)` of the group is bound to the summary that the
hints claim for it (`groupClaim`), and each body is checked against its own summary.

The functions of a group share one flag "may fail", as `let rec` does for its function:
it is computed assuming that no function of the group fails. -/

/-- The summary that the hints claim for the function `m = (g, y, c)` of a group: the hints
    of its parameters and of its result. `F` says whether the functions of the group may
    fail, and `E m` gives the exceptions that `m` may raise. -/
def groupClaim [NumDomain A] (H : Hints A) (F : Bool) (E : Var × Var × Expr → Flat A)
    (m : Var × Var × Expr) : Summary A :=
  ⟨H.param m.2.1, restPres H m.2.2, H.result m.1, F, E m⟩

/-- `σ`, with each function `m` of the group `fs` bound to the summary `G m`. -/
def groupAEnv [NumDomain A] (fs : Group) (G : Var × Var × Expr → Summary A) (σ : AEnv A) :
    AEnv A :=
  fs.map (fun m => (m.1, AVal.summary (G m))) ++ σ

/-- What the analysis says about the body `c` of a function of a group: the result of its
    last body (after the `fun`s that `c` starts with), whether that body may fail, and its
    exceptions (only with `ext`). `v`, `mf` and `rs` are the value of `c`, whether `c` may
    fail, and the exceptions of `c`. -/
def bodyInfo [NumDomain A] (ext : Bool) (c : Expr) (v : AVal A) (mf : Bool) (rs : Flat A) :
    Flat A × Bool × Flat A :=
  (lastResOf c v, lastFailsOf c v mf,
    if !ext then Flat.bot
    else if c.isLam then (v.sum.map Summary.raises).getD Flat.ctorV else rs)

/-- The element of `is` for the function `m` of the group `fs`. `is` has one element for
    each function of `fs`, in the same order. -/
def infoAt (fs : Group) (is : List α) (m : Var × Var × Expr) : Option α :=
  ((fs.zip is).find? fun p => decide (p.1 = m)).map (·.2)

/-- `σ`, with each function of the group `fs` bound to the summary that the hints claim
    for it (`groupClaim`). -/
def claimEnv [NumDomain A] (H : Hints A) (σ : AEnv A) (fs : Group) (F : Bool)
    (E : Var × Var × Expr → Flat A) : AEnv A :=
  groupAEnv fs (groupClaim H F E) σ

/-- The exceptions that the functions of the group `fs` may raise (only with `ext`).
    `info σg` gives `bodyInfo` for each body, when the functions are bound as in `σg`.
    First assuming that the functions raise none, then those found. If these give more,
    any exception. -/
def groupE [NumDomain A] (ext : Bool) (H : Hints A) (σ : AEnv A) (fs : Group)
    (info : AEnv A → List (Flat A × Bool × Flat A)) : Var × Var × Expr → Flat A :=
  -- the exceptions of each body, when each function `m` raises `E m`
  let raises (E : Var × Var × Expr → Flat A) :=
    let is := info (claimEnv H σ fs false E)
    fun m => ((infoAt fs is m).map (·.2.2)).getD Flat.ctorV
  if ext then
    let E := raises fun _ => Flat.bot
    let now := raises E
    if fs.all fun m => (now m).leq (E m) then E else fun _ => Flat.ctorV
  else fun _ => Flat.bot

/-- Whether a body of the group `fs` may fail, assuming that no function of the group
    fails. Each function `m` raises `E m`. -/
def groupF [NumDomain A] (H : Hints A) (σ : AEnv A) (fs : Group)
    (info : AEnv A → List (Flat A × Bool × Flat A)) (E : Var × Var × Expr → Flat A) : Bool :=
  let is := info (claimEnv H σ fs false E)
  fs.any fun m => ((infoAt fs is m).map (·.2.1)).getD true

/-- The result of each body of the group `fs` is in the result that the hints claim, when
    the functions are bound to the summaries of `F` and `E`. -/
def groupOk [NumDomain A] (H : Hints A) (σ : AEnv A) (fs : Group)
    (info : AEnv A → List (Flat A × Bool × Flat A)) (F : Bool) (E : Var × Var × Expr → Flat A) :
    Bool :=
  let is := info (claimEnv H σ fs F E)
  fs.all fun m => ((infoAt fs is m).map (·.1.leq (H.result m.1))).getD false

/-- The abstract values of the functions of the group `fs`, defined in `σ`. `info σg`
    gives `bodyInfo` for each body, with the functions bound as in `σg`. Each function
    gets its claimed summary (`groupClaim`) if every body stays in its claimed result
    (`groupOk`, skipped with `opt`), and any closure (`fnV`) otherwise. -/
def groupVals [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) (fs : Group)
    (info : AEnv A → List (Flat A × Bool × Flat A)) : AEnv A :=
  let E := groupE ext H σ fs info
  let F := groupF H σ fs info E
  let ok := opt || groupOk H σ fs info F E
  fs.map fun m => (m.1, if ok then AVal.summary (groupClaim H F E m) else AVal.fnV)

mutual

/-- The analysis, checking the claims of `H`. `aeval` is the checker (`opt = false`).
    - `opt` (inference only, unsound): use a claim even if it fails its check. The first
      guesses of the inference are wrong, and checking them would give `top`.
    - `ext` (unproved): also analyze arrays, refs, exceptions and the elements of
      lists. Without it, a value read from the store is `top`, and `mayFail` says that a
      store operation, `raise` or `try` may fail. With it, `raisesM` gives the exceptions,
      and `mayFailM` doesn't count them. -/
def aevalM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) : Expr → AVal A
  | .int n => AVal.ofInt (const n)
  | .bool b => AVal.bools b !b
  | .unit => AVal.unitV
  | .nil => if ext then AVal.itemsOf [] else AVal.listOf Flat.bot
  | .cons a b =>
    if ext then (aevalM opt ext H μ σ a).consI (aevalM opt ext H μ σ b)
    else (aevalM opt ext H μ σ a).cons (aevalM opt ext H μ σ b)
  | .var x => σ.get x
  | .binop op a b => abinopE op a b (aevalM opt ext H μ σ a) (aevalM opt ext H μ σ b)
  -- after `assert c`, `c` holds (`AState.afterAssert`). If `c` can't hold, `e2` never runs.
  | .letin x e1 e2 =>
    let μ₁ := μ.first ext x e1 e2 σ
    match μ.afterAssert opt ext H σ e1 with
    | some σ' =>
      aevalM opt ext H ((if ext then (storeM opt ext H μ₁ σ e1).guard ext e2 else μ).bindLet ext σ x e1)
        ((x, aevalM opt ext H μ₁ σ e1) :: σ') e2
    | none => AVal.bot
  | .lam x b =>
    -- the summaries for the precondition `P` of `x`: the body, analyzed with `x` in `P`
    let summs (P : Flat A) : List (Summary A) :=
      let σb := (x, AVal.ofFlat P) :: σ
      match b with
      | .lam _ _ =>
        -- a curried function: `x`, then the parameters of the inner function, for each
        -- summary of the inner function
        (aevalM opt ext H (μ.body ext x b) σb b).sums.map fun T => ⟨P, T.pre :: T.rest, T.res, T.fails, T.raises⟩
      | _ =>
        [⟨P, [], (aevalM opt ext H (μ.body ext x b) σb b).flat, mayFailM opt ext H (μ.body ext x b) σb b,
          if ext then raisesM opt ext H (μ.body ext x b) σb b else Flat.bot⟩]
    -- the summaries for each precondition of `x` that the hints give
    match (H.param x :: H.moreParams x).flatMap summs with
    | S :: Ss => { AVal.summary S with more := Ss }
    | [] => AVal.fnV
  | .app f a => apply opt (aevalM opt ext H μ σ f) (aevalM opt ext H μ σ a)
  | .letrec f x b e2 =>
    -- the claimed summary, checked against the body (which may call `f`)
    let P := H.param x
    let Ps := restPres H b
    let R := H.result f
    -- with `ext`: `f` may be in `AState.fns`, and its last body starts with its `entries`
    let μ' := (μ.forgetName f).direct ext f (.lam x b) σ [b, e2]
    let μb := μ'.body ext x b
    let env (F : Bool) (E : Flat A) :=
      (x, AVal.ofFlat P) :: (f, AVal.summary ⟨P, Ps, R, F, E⟩) :: σ
    -- the exceptions the last body may raise (only with `ext`), assuming those `E` for the
    -- recursive calls
    let raisesIn (E : Flat A) :=
      if b.isLam then ((aevalM opt ext H μb (env false E) b).sum.map Summary.raises).getD Flat.ctorV
      else raisesM opt ext H μb (env false E) b
    -- first assuming none, then those found. If these give more, any exception.
    let E := if ext then
        let E₀ := raisesIn Flat.bot
        if E₀.leq Flat.bot then E₀
        else if (raisesIn E₀).leq E₀ then E₀ else Flat.ctorV
      else Flat.bot
    -- whether the last body may fail, assuming that the recursive calls don't
    let fails := lastFailsOf b (aevalM opt ext H μb (env false E) b) (mayFailM opt ext H μb (env false E) b)
    -- the last body's result, assuming the claimed summary for the recursive calls. The
    -- inference (`opt`) assumes that they don't fail: the checker checks its final hints.
    let res := lastResOf b (aevalM opt ext H μb (env (!opt && fails) E) b)
    let S : Summary A := ⟨P, Ps, R, fails, E⟩
    aevalM opt ext H μ' ((f, if opt || res.leq R then AVal.summary S else AVal.fnV) :: σ) e2
  | .letand f x b r =>
    -- the functions of the group, then the code after the group (`groupVals`)
    let σg := groupVals opt ext H σ (Expr.letand f x b r).group.1 (fun σ' =>
      let σb := (x, AVal.ofFlat (H.param x)) :: σ'
      bodyInfo ext b (aevalM opt ext H (μ.body ext x b) σb b) (mayFailM opt ext H (μ.body ext x b) σb b)
        (if ext then raisesM opt ext H (μ.body ext x b) σb b else Flat.bot) :: chainInfoM opt ext H μ σ' r) ++ σ
    aevalAfterM opt ext H (μ.forgetNames ((Expr.letand f x b r).group.1.map (·.1))) σg r
  | .ite c t e =>
    -- a branch is taken only if the condition may have that value
    joinOpt
      (if (aevalM opt ext H μ σ c).tt then (μ.branch opt ext H c true σ).map (aevalM opt ext H (μ.assumeRel ext c true) · t) else none)
      (if (aevalM opt ext H μ σ c).ff then (μ.branch opt ext H c false σ).map (aevalM opt ext H (μ.assumeRel ext c false) · e) else none)
  | .assert _ => AVal.unitV
  | .ctor c v =>
    if ext then AVal.ofFlat { Flat.bot with ctors := [c], args := [(c, (aevalM opt ext H μ σ v).flat)] }
    else AVal.ctorV
  | .raise _ => AVal.bot   -- never gives a value
  | .matchList s n x xs c =>
    -- a branch is taken only if the list may be `[]`, or may have a first element
    let vs := aevalM opt ext H μ σ s
    if ext then
      -- the same, using the elements one by one if they are known (`items`)
      joinOpt
        (if vs.mayBeNilI then some (aevalM opt ext H μ σ n) else none)
        (if vs.headsI.leq Flat.bot then none
         else some (aevalM opt ext H (μ.forgetNames [x, xs]) ((xs, vs.tailsI) :: (x, AVal.ofFlat vs.headsI) :: σ) c))
    else
    joinOpt
      (if vs.mayBeNil then some (aevalM opt ext H μ σ n) else none)
      (if vs.heads.leq Flat.bot then none
       else some (aevalM opt ext H (μ.forgetNames [x, xs]) ((xs, vs.tails) :: (x, AVal.ofFlat vs.heads) :: σ) c))
  -- the store, only with `ext`: a ref or an array is described by its allocation
  -- sites, and what it contains by the hints of these sites (`Hints.cell`), or for an
  -- array by its current elements (`AState.read`)
  | .ref site _ => if ext then AVal.ofFlat { Flat.bot with refs := [site] } else AVal.top
  | .alloc site _ _ => if ext then AVal.ofFlat { Flat.bot with arrs := [site] } else AVal.top
  | .deref r =>
    if ext then AVal.ofFlat (Hints.joinAt H.cell (aevalM opt ext H μ σ r).refs) else AVal.top
  | .get a i =>
    if ext then
      let ai := (aevalM opt ext H μ σ i).int
      AVal.ofFlat (Hints.joinAt (μ.read H σ · i ai) (aevalM opt ext H μ σ a).arrs)
    else AVal.top
  | .len a =>
    if ext then AVal.ofFlat (Hints.joinAt H.len (aevalM opt ext H μ σ a).arrs) else AVal.top
  -- the number of elements of a list: an integer, with `ext` one of the lengths of the
  -- lists `a` may be
  | .listLen a => AVal.ofInt (if ext then (aevalM opt ext H μ σ a).lenI else AbsDomain.top)
  | .assign _ _ | .set _ _ _ => if ext then AVal.unitV else AVal.top
  -- exceptions, only with `ext`: the value of `try a with k -> h` is that of `a`, or
  -- that of `h` if `a` may raise an exception
  | .tryw a k h =>
    if ext then
      let ea := raisesM opt ext H μ σ a
      (aevalM opt ext H μ σ a).join
        (if ea.leq Flat.bot then AVal.bot else aevalM opt ext H (μ.forgetName k) ((k, AVal.ofFlat ea) :: σ) h)
    else AVal.top
  | .ctorCase s c x h m =>
    if ext then
      let vs := aevalM opt ext H μ σ s
      joinOpt
        (if vs.mayBeCtor c then some (aevalM opt ext H (μ.forgetName x) (hitEnv σ s vs c x) h) else none)
        (if vs.mayBeOtherCtor c then some (aevalM opt ext H μ (σ.bind s (vs.withoutCtor c)) m)
         else none)
    else AVal.top
  -- records: the value of each field
  | .record fs => AVal.recordOf (some (fieldsOfM opt ext H μ σ fs))
  | .field e i =>
    let a := aevalM opt ext H μ σ e
    match a.fields with
    | some ws => AVal.ofFlat (ws[i]?.getD Flat.bot)
    | none => if a.record then AVal.top else AVal.ofFlat Flat.bot
  -- `{e with i = v}` where `e` is no record fails: no value
  | .setField e i v =>
    let a := aevalM opt ext H μ σ e
    if a.record then AVal.recordOf (a.fields.map (·.set i (aevalM opt ext H μ σ v).flat))
    else AVal.ofFlat Flat.bot

/-- Whether `e` may end in an error: division by zero, a failed `assert`, a type
    error (like `1 + true`), an unbound variable, or an exception. The checker is
    `mayFail` (`opt = false`). -/
def mayFailM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) : Expr → Bool
  | .int _ | .bool _ | .unit | .nil | .lam _ _ => false
  -- a variable `σ` knows is bound (see `AEnv.Bound`)
  | .var x => (σ.lookup x).isNone
  | .binop op a b =>
    mayFailM opt ext H μ σ a || mayFailM opt ext H μ σ b ||
      μ.binopMayFail ext H σ op b (aevalM opt ext H μ σ a) (aevalM opt ext H μ σ b)
  | .cons a b =>
    mayFailM opt ext H μ σ a || mayFailM opt ext H μ σ b || !(aevalM opt ext H μ σ b).within Flat.listV
  | .letin x e1 e2 =>
    -- the state as in `aevalM`
    let μ₁ := μ.first ext x e1 e2 σ
    mayFailM opt ext H μ₁ σ e1 ||
      match μ.afterAssert opt ext H σ e1 with
      | some σ' =>
        mayFailM opt ext H ((if ext then (storeM opt ext H μ₁ σ e1).guard ext e2 else μ).bindLet ext σ x e1)
          ((x, aevalM opt ext H μ₁ σ e1) :: σ') e2
      | none => false
  | .app f a =>
    mayFailM opt ext H μ σ f || mayFailM opt ext H μ σ a ||
      callMayFail (aevalM opt ext H μ σ f) (aevalM opt ext H μ σ a) ||
      -- with `ext`: the current elements fit the entries of the function called, and the facts
      -- at its start hold (not with `opt`: the checker checks them)
      μ.entryFails ext H σ (.app f a) || μ.relFails (ext && !opt) H σ (.app f a)
  | .letrec f x b e2 =>
    -- `f` as in `aevalM`
    let P := H.param x
    let Ps := restPres H b
    let R := H.result f
    -- with `ext`: `f` may be in `AState.fns`, and its last body starts with its `entries`
    let μ' := (μ.forgetName f).direct ext f (.lam x b) σ [b, e2]
    let μb := μ'.body ext x b
    let env (F : Bool) (E : Flat A) :=
      (x, AVal.ofFlat P) :: (f, AVal.summary ⟨P, Ps, R, F, E⟩) :: σ
    -- the exceptions the last body may raise (only with `ext`), assuming those `E` for the
    -- recursive calls
    let raisesIn (E : Flat A) :=
      if b.isLam then ((aevalM opt ext H μb (env false E) b).sum.map Summary.raises).getD Flat.ctorV
      else raisesM opt ext H μb (env false E) b
    -- first assuming none, then those found. If these give more, any exception.
    let E := if ext then
        let E₀ := raisesIn Flat.bot
        if E₀.leq Flat.bot then E₀
        else if (raisesIn E₀).leq E₀ then E₀ else Flat.ctorV
      else Flat.bot
    -- whether the last body may fail, assuming that the recursive calls don't
    let fails := lastFailsOf b (aevalM opt ext H μb (env false E) b) (mayFailM opt ext H μb (env false E) b)
    -- the last body's result, assuming the claimed summary for the recursive calls
    let res := lastResOf b (aevalM opt ext H μb (env (!opt && fails) E) b)
    let S : Summary A := ⟨P, Ps, R, fails, E⟩
    mayFailM opt ext H μ' ((f, if opt || res.leq R then AVal.summary S else AVal.fnV) :: σ) e2
  | .letand f x b r =>
    -- the functions of the group, then the code after the group (`groupVals`)
    let σg := groupVals opt ext H σ (Expr.letand f x b r).group.1 (fun σ' =>
      let σb := (x, AVal.ofFlat (H.param x)) :: σ'
      bodyInfo ext b (aevalM opt ext H (μ.body ext x b) σb b) (mayFailM opt ext H (μ.body ext x b) σb b)
        (if ext then raisesM opt ext H (μ.body ext x b) σb b else Flat.bot) :: chainInfoM opt ext H μ σ' r) ++ σ
    mayFailAfterM opt ext H (μ.forgetNames ((Expr.letand f x b r).group.1.map (·.1))) σg r
  | .ite c t e =>
    -- a branch counts only if it can be taken
    let ac := aevalM opt ext H μ σ c
    mayFailM opt ext H μ σ c || !ac.within Flat.anyBool ||
      (ac.tt && ((μ.branch opt ext H c true σ).map (mayFailM opt ext H (μ.assumeRel ext c true) · t)).getD false) ||
      (ac.ff && ((μ.branch opt ext H c false σ).map (mayFailM opt ext H (μ.assumeRel ext c false) · e)).getD false)
  | .assert c =>
    let ac := aevalM opt ext H μ σ c
    mayFailM opt ext H μ σ c || !ac.within Flat.anyBool || (ac.ff && !μ.proves ext H σ c)
  | .matchList s n x xs c =>
    -- a branch counts only if it can be taken (as in `aevalM`)
    let vs := aevalM opt ext H μ σ s
    if ext then
      mayFailM opt ext H μ σ s || !vs.within Flat.listV ||
        (vs.mayBeNilI && mayFailM opt ext H μ σ n) ||
        (!vs.headsI.leq Flat.bot &&
          mayFailM opt ext H (μ.forgetNames [x, xs]) ((xs, vs.tailsI) :: (x, AVal.ofFlat vs.headsI) :: σ) c)
    else
    mayFailM opt ext H μ σ s || !vs.within Flat.listV ||
      (vs.mayBeNil && mayFailM opt ext H μ σ n) ||
      (!vs.heads.leq Flat.bot &&
        mayFailM opt ext H (μ.forgetNames [x, xs]) ((xs, vs.tails) :: (x, AVal.ofFlat vs.heads) :: σ) c)
  | .ctor _ e => mayFailM opt ext H μ σ e
  -- the store, only with `ext` (as in `aevalM`). Each write checks that the value is
  -- in the contents of the sites written to. An array has a length of its site's
  -- hint, and an index must be in bounds.
  | .ref site v =>
    if ext then
      mayFailM opt ext H μ σ v || !fitsAt H [site] (aevalM opt ext H μ σ v)
    else true
  | .deref r =>
    if ext then mayFailM opt ext H μ σ r || !(aevalM opt ext H μ σ r).refsOnly else true
  | .assign r v =>
    if ext then
      let ar := aevalM opt ext H μ σ r
      mayFailM opt ext H μ σ r || mayFailM opt ext H μ σ v || !ar.refsOnly ||
        !fitsAt H ar.refs (aevalM opt ext H μ σ v)
    else true
  | .alloc site n v =>
    if ext then
      let an := aevalM opt ext H μ σ n
      mayFailM opt ext H μ σ n || mayFailM opt ext H μ σ v || !an.within Flat.ints ||
        -- `Array.make` fails on a negative length
        (cmpLe (const 0) an.int).2 ||
        !an.flat.leq (H.len site) || !fitsAt H [site] (aevalM opt ext H μ σ v)
    else true
  | .get a i =>
    if ext then
      let aa := aevalM opt ext H μ σ a
      mayFailM opt ext H μ σ a || mayFailM opt ext H μ σ i || !aa.arrsOnly ||
        !μ.inBoundsAt H σ a i aa (aevalM opt ext H μ σ i)
    else true
  | .set a i v =>
    if ext then
      let aa := aevalM opt ext H μ σ a
      mayFailM opt ext H μ σ a || mayFailM opt ext H μ σ i || mayFailM opt ext H μ σ v ||
        !aa.arrsOnly || !μ.inBoundsAt H σ a i aa (aevalM opt ext H μ σ i) ||
        !fitsAt H aa.arrs (aevalM opt ext H μ σ v)
    else true
  | .len a =>
    if ext then mayFailM opt ext H μ σ a || !(aevalM opt ext H μ σ a).arrsOnly else true
  | .listLen a => mayFailM opt ext H μ σ a || !(aevalM opt ext H μ σ a).within Flat.listV
  -- exceptions, only with `ext`. Then `mayFail` says whether `e` may stop with an error
  -- that isn't an exception, and `raisesM` gives the exceptions `e` may raise.
  | .raise v =>
    if ext then mayFailM opt ext H μ σ v || !(aevalM opt ext H μ σ v).ctorsOnly else true
  | .tryw a k h =>
    if ext then
      let ea := raisesM opt ext H μ σ a
      mayFailM opt ext H μ σ a ||
        (!ea.leq Flat.bot && mayFailM opt ext H (μ.forgetName k) ((k, AVal.ofFlat ea) :: σ) h)
    else true
  | .ctorCase s c x h m =>
    if ext then
      let vs := aevalM opt ext H μ σ s
      mayFailM opt ext H μ σ s || !vs.ctorsOnly ||
        (vs.mayBeCtor c && mayFailM opt ext H (μ.forgetName x) (hitEnv σ s vs c x) h) ||
        (vs.mayBeOtherCtor c && mayFailM opt ext H μ (σ.bind s (vs.withoutCtor c)) m)
    else true
  -- records: `record fs` fails if a field fails. `e.i` and `{e with i = v}` fail if `e`
  -- may not be a record with more than `i` fields.
  | .record fs => mayFailListM opt ext H μ σ fs
  | .field e i => mayFailM opt ext H μ σ e || !(aevalM opt ext H μ σ e).hasField i
  | .setField e i v =>
    mayFailM opt ext H μ σ e || mayFailM opt ext H μ σ v || !(aevalM opt ext H μ σ e).hasField i

/-- The exceptions `e` may raise, as values `C v` (only with `ext`, see `aevalM`). -/
def raisesM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) : Expr → Flat A
  | .int _ | .bool _ | .unit | .nil | .var _ | .lam _ _ => Flat.bot
  | .raise v => (raisesM opt ext H μ σ v).join (aevalM opt ext H μ σ v).ctorPart
  | .app f a =>
    ((raisesM opt ext H μ σ f).join (raisesM opt ext H μ σ a)).join
      (callRaises opt (aevalM opt ext H μ σ f) (aevalM opt ext H μ σ a))
  | .letin x e1 e2 =>
    -- the state as in `aevalM`
    let μ₁ := μ.first ext x e1 e2 σ
    (raisesM opt ext H μ₁ σ e1).join
      (match μ.afterAssert opt ext H σ e1 with
       | some σ' =>
         raisesM opt ext H ((if ext then (storeM opt ext H μ₁ σ e1).guard ext e2 else μ).bindLet ext σ x e1)
           ((x, aevalM opt ext H μ₁ σ e1) :: σ') e2
       | none => Flat.bot)
  | .letrec f x b e2 =>
    -- `f` as in `aevalM`
    let P := H.param x
    let Ps := restPres H b
    let R := H.result f
    -- with `ext`: `f` may be in `AState.fns`, and its last body starts with its `entries`
    let μ' := (μ.forgetName f).direct ext f (.lam x b) σ [b, e2]
    let μb := μ'.body ext x b
    let env (F : Bool) (E : Flat A) :=
      (x, AVal.ofFlat P) :: (f, AVal.summary ⟨P, Ps, R, F, E⟩) :: σ
    let raisesIn (E : Flat A) :=
      if b.isLam then ((aevalM opt ext H μb (env false E) b).sum.map Summary.raises).getD Flat.ctorV
      else raisesM opt ext H μb (env false E) b
    let E := if ext then
        let E₀ := raisesIn Flat.bot
        if E₀.leq Flat.bot then E₀
        else if (raisesIn E₀).leq E₀ then E₀ else Flat.ctorV
      else Flat.bot
    let fails := lastFailsOf b (aevalM opt ext H μb (env false E) b) (mayFailM opt ext H μb (env false E) b)
    let res := lastResOf b (aevalM opt ext H μb (env (!opt && fails) E) b)
    let S : Summary A := ⟨P, Ps, R, fails, E⟩
    raisesM opt ext H μ' ((f, if opt || res.leq R then AVal.summary S else AVal.fnV) :: σ) e2
  | .letand f x b r =>
    -- the functions of the group, then the code after the group (`groupVals`)
    let σg := groupVals opt ext H σ (Expr.letand f x b r).group.1 (fun σ' =>
      let σb := (x, AVal.ofFlat (H.param x)) :: σ'
      bodyInfo ext b (aevalM opt ext H (μ.body ext x b) σb b) (mayFailM opt ext H (μ.body ext x b) σb b)
        (if ext then raisesM opt ext H (μ.body ext x b) σb b else Flat.bot) :: chainInfoM opt ext H μ σ' r) ++ σ
    raisesAfterM opt ext H (μ.forgetNames ((Expr.letand f x b r).group.1.map (·.1))) σg r
  | .ite c t e =>
    let ac := aevalM opt ext H μ σ c
    ((raisesM opt ext H μ σ c).join
      (if ac.tt then ((μ.branch opt ext H c true σ).map (raisesM opt ext H (μ.assumeRel ext c true) · t)).getD Flat.bot
       else Flat.bot)).join
      (if ac.ff then ((μ.branch opt ext H c false σ).map (raisesM opt ext H (μ.assumeRel ext c false) · e)).getD Flat.bot
       else Flat.bot)
  | .matchList s n x xs c =>
    -- the branches as in `aevalM`
    let vs := aevalM opt ext H μ σ s
    if ext then
      ((raisesM opt ext H μ σ s).join
        (if vs.mayBeNilI then raisesM opt ext H μ σ n else Flat.bot)).join
        (if vs.headsI.leq Flat.bot then Flat.bot
         else raisesM opt ext H (μ.forgetNames [x, xs]) ((xs, vs.tailsI) :: (x, AVal.ofFlat vs.headsI) :: σ) c)
    else
    ((raisesM opt ext H μ σ s).join
      (if vs.mayBeNil then raisesM opt ext H μ σ n else Flat.bot)).join
      (if vs.heads.leq Flat.bot then Flat.bot
       else raisesM opt ext H (μ.forgetNames [x, xs]) ((xs, vs.tails) :: (x, AVal.ofFlat vs.heads) :: σ) c)
  | .tryw a k h =>
    -- the exceptions of `h`, called on those of `a`
    let ea := raisesM opt ext H μ σ a
    if ea.leq Flat.bot then Flat.bot else raisesM opt ext H (μ.forgetName k) ((k, AVal.ofFlat ea) :: σ) h
  | .ctorCase s c x h m =>
    let vs := aevalM opt ext H μ σ s
    ((raisesM opt ext H μ σ s).join
      (if vs.mayBeCtor c then raisesM opt ext H (μ.forgetName x) (hitEnv σ s vs c x) h else Flat.bot)).join
      (if vs.mayBeOtherCtor c then raisesM opt ext H μ (σ.bind s (vs.withoutCtor c)) m
       else Flat.bot)
  | .binop _ a b | .cons a b | .get a b | .assign a b | .alloc _ a b | .setField a _ b =>
    (raisesM opt ext H μ σ a).join (raisesM opt ext H μ σ b)
  | .set a i v =>
    ((raisesM opt ext H μ σ a).join (raisesM opt ext H μ σ i)).join (raisesM opt ext H μ σ v)
  | .assert b | .len b | .listLen b | .ref _ b | .deref b | .ctor _ b
  | .field b _ => raisesM opt ext H μ σ b
  | .record fs => raisesListM opt ext H μ σ fs

/-- The state after `e`: the current elements of the arrays (only with `ext`, see
    `AState.read`). Without them where `e` may change the store in other ways than
    `let`, `if`, `a.(i) <- v` and `Array.make`. -/
def storeM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) : Expr → AState A
  | .letin x e1 e2 =>
    -- the state as in `aevalM`
    let μ₁ := μ.first ext x e1 e2 σ
    match μ.afterAssert opt ext H σ e1 with
    | some σ' =>
      μ.defsOf <| storeM opt ext H
        ((if ext then (storeM opt ext H μ₁ σ e1).guard ext e2 else μ).bindLet ext σ x e1)
        ((x, aevalM opt ext H μ₁ σ e1) :: σ') e2
    -- `e1` fails, so the code after it never runs: any state will do
    | none => μ
  | .ite c t e =>
    if !c.pure then μ.forget
    else
      -- the branches that can be taken, as in `aevalM`
      let ac := aevalM opt ext H μ σ c
      let ht := if ac.tt then (μ.branch opt ext H c true σ).map (storeM opt ext H (μ.assumeRel ext c true) · t) else none
      let he := if ac.ff then (μ.branch opt ext H c false σ).map (storeM opt ext H (μ.assumeRel ext c false) · e) else none
      match ht, he with
      | some μ₁, some μ₂ => μ.defsOf (μ₁.join μ₂)
      | some μ₁, none => μ.defsOf μ₁
      | none, some μ₂ => μ.defsOf μ₂
      -- no branch runs: any state will do
      | none, none => μ
  -- a call of a function of `fns`, with arguments in its preconditions: its `exits`
  | .app f a =>
    match μ.callee? (.app f a), ((μ.callee? (.app f a)).map (·.params.reverse)).getD [] with
    | some fn, p :: ps =>
      if ext && (Expr.app f a).spine.2.all Expr.pure &&
          (aevalM opt ext H μ σ a).within (H.anyParam p) && argsFitM opt ext H μ σ ps f
      then μ.afterCall fn.last
      else μ.forget
    | _, _ => μ.forget
  -- a function of `fns`: the states at the end of its last body, one for each precondition of
  -- `y`, give its `exits`
  | .lam y b =>
    match (lamParams (.lam y b)).getLast? with
    | some x =>
      if ext && μ.fns.any (·.2.last == x) then
        let ends := (H.param y :: H.moreParams y).map fun P =>
          AState.lastState b x (storeM opt ext H (μ.body ext y b) ((y, AVal.ofFlat P) :: σ) b)
        μ.withExits (μ.joinAll ends) x (.lam y b)
      else μ
    | none => μ
  | .set a i v =>
    if a.pure && i.pure && v.pure then
      μ.write (aevalM opt ext H μ σ a).arrs i (aevalM opt ext H μ σ i).int (aevalM opt ext H μ σ v).flat
    else μ.forget
  | .alloc s n v =>
    if n.pure && v.pure then μ.alloc H σ s (aevalM opt ext H μ σ v).flat else μ.forget
  | e => if e.pure then μ else μ.forget


/-- Each argument of the call `e` is in the preconditions of its parameter. `ps` are the
    parameters, the last one first. -/
def argsFitM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) (ps : List Var) :
    Expr → Bool
  | .app g b =>
    match ps with
    | p :: ps => (aevalM opt ext H μ σ b).within (H.anyParam p) && argsFitM opt ext H μ σ ps g
    | [] => false
  | _ => ps.isEmpty

-- The functions on the fields `fs` of `record fs`. Each one gives what its function on
-- `Expr` gives for the list `Expr.ofList fs` (`aevalM_ofList`, ...), so the proofs of
-- `record` reuse those of `nil` and `cons`.

/-- The fields of `record fs`: the value of each field. -/
def fieldsOfM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) :
    List Expr → List (Flat A)
  | [] => []
  | f :: fs => (aevalM opt ext H μ σ f).flat :: fieldsOfM opt ext H μ σ fs

/-- `aevalM` of the list `Expr.ofList fs`. -/
def listM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) : List Expr → AVal A
  | [] => if ext then AVal.itemsOf [] else AVal.listOf Flat.bot
  | f :: fs =>
    if ext then (aevalM opt ext H μ σ f).consI (listM opt ext H μ σ fs)
    else (aevalM opt ext H μ σ f).cons (listM opt ext H μ σ fs)

/-- `mayFailM` of the list `Expr.ofList fs`: a field may fail. The check that the rest is a
    list always passes, but the proofs use it, as `mayFailM` of `cons` does. -/
def mayFailListM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) : List Expr → Bool
  | [] => false
  | f :: fs =>
    mayFailM opt ext H μ σ f || mayFailListM opt ext H μ σ fs ||
      !(listM opt ext H μ σ fs).within Flat.listV

/-- `raisesM` of the list `Expr.ofList fs`: the exceptions of the fields. -/
def raisesListM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) : List Expr → Flat A
  | [] => Flat.bot
  | f :: fs => (raisesM opt ext H μ σ f).join (raisesListM opt ext H μ σ fs)

/-- `bodyInfo` for each function of the chain `e` of a group (`Expr.group`), with the
    functions of the group bound as in `σ`. -/
def chainInfoM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) :
    Expr → List (Flat A × Bool × Flat A)
  | .letand _ y c r =>
    let σb := (y, AVal.ofFlat (H.param y)) :: σ
    bodyInfo ext c (aevalM opt ext H (μ.body ext y c) σb c) (mayFailM opt ext H (μ.body ext y c) σb c)
      (if ext then raisesM opt ext H (μ.body ext y c) σb c else Flat.bot) :: chainInfoM opt ext H μ σ r
  | .letrec _ y c _ =>
    let σb := (y, AVal.ofFlat (H.param y)) :: σ
    [bodyInfo ext c (aevalM opt ext H (μ.body ext y c) σb c) (mayFailM opt ext H (μ.body ext y c) σb c)
      (if ext then raisesM opt ext H (μ.body ext y c) σb c else Flat.bot)]
  | _ => []

/-- `aevalM` on the code after a group, whose chain goes on with `r` (`Expr.group`), with
    the functions of the group bound as in `σ`. A chain that doesn't end with a `letrec`
    isn't analyzed: `top`. The frontends don't make such chains. -/
def aevalAfterM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) : Expr → AVal A
  | .letand _ _ _ r => aevalAfterM opt ext H μ σ r
  | .letrec _ _ _ e2 => aevalM opt ext H μ σ e2
  | _ => AVal.top

/-- `mayFailM` on the code after a group, as `aevalAfterM`. -/
def mayFailAfterM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) : Expr → Bool
  | .letand _ _ _ r => mayFailAfterM opt ext H μ σ r
  | .letrec _ _ _ e2 => mayFailM opt ext H μ σ e2
  | _ => true

/-- `raisesM` on the code after a group, as `aevalAfterM`. -/
def raisesAfterM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) : Expr → Flat A
  | .letand _ _ _ r => raisesAfterM opt ext H μ σ r
  | .letrec _ _ _ e2 => raisesM opt ext H μ σ e2
  | _ => Flat.ctorV

end

/-! ## The analysis in one pass

`aevalM`, `mayFailM`, `raisesM` and `storeM` each analyze the parts of an expression again.
So the body of a `fun` in a `fun` is analyzed many times: three times per `fun`, and more
for a `let rec`. `runM` gives the four results in one pass. It is equal to them (`runM_eq`),
and the compiled code uses it in their place (`@[csimp]`). The proofs use the four functions.
-/

/-- What the analysis gives for an expression: its value (`aevalM`), whether it may fail
    (`mayFailM`), its exceptions (`raisesM`), and the state after it (`storeM`). -/
structure Run (A : Type) where
  val : AVal A
  fails : Bool
  raises : Flat A
  store : AState A

/-- What the analysis gives for the list `Expr.ofList fs`: the value of each field
    (`fieldsOfM`), its value (`listM`), whether it may fail and its exceptions. -/
structure RunList (A : Type) where
  fields : List (Flat A)
  val : AVal A
  fails : Bool
  raises : Flat A

/-- The state after `e`, when `e` isn't a `let`, an `if`, a call, a `fun`, `a.(i) <- v` or
    `Array.make`: `μ`, without the current elements if `e` may change the store (as in
    `storeM`). -/
def AState.stay (μ : AState A) (e : Expr) : AState A :=
  if e.pure then μ else μ.forget

/-- `g c`, where `v` is `g false`: `g` runs only if `c`. -/
def rerun (g : Bool → α) (c : Bool) (v : α) : α :=
  if c then g c else v

theorem rerun_self (g : Bool → α) (c : Bool) : rerun g c (g false) = g c := by
  cases c <;> rfl

mutual

/-- `aevalM`, `mayFailM`, `raisesM` and `storeM` in one pass (`runM_eq`). Each part is
    analyzed once. The body of a function is analyzed once for each precondition. A
    `let rec` body may be analyzed again: for its exceptions, and if it may fail. -/
def runM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) : Expr → Run A
  | .int n => ⟨AVal.ofInt (const n), false, Flat.bot, μ.stay (.int n)⟩
  | .bool b => ⟨AVal.bools b !b, false, Flat.bot, μ.stay (.bool b)⟩
  | .unit => ⟨AVal.unitV, false, Flat.bot, μ.stay .unit⟩
  | .nil => ⟨if ext then AVal.itemsOf [] else AVal.listOf Flat.bot, false, Flat.bot, μ.stay .nil⟩
  | .cons a b =>
    let ra := runM opt ext H μ σ a
    let rb := runM opt ext H μ σ b
    ⟨if ext then ra.val.consI rb.val else ra.val.cons rb.val,
     ra.fails || rb.fails || !rb.val.within Flat.listV, ra.raises.join rb.raises,
     μ.stay (.cons a b)⟩
  | .var x => ⟨σ.get x, (σ.lookup x).isNone, Flat.bot, μ.stay (.var x)⟩
  | .binop op a b =>
    let ra := runM opt ext H μ σ a
    let rb := runM opt ext H μ σ b
    ⟨abinopE op a b ra.val rb.val,
     ra.fails || rb.fails || μ.binopMayFail ext H σ op b ra.val rb.val,
     ra.raises.join rb.raises, μ.stay (.binop op a b)⟩
  | .letin x e1 e2 =>
    let μ₁ := μ.first ext x e1 e2 σ
    let r1 := runM opt ext H μ₁ σ e1
    match μ.afterAssert opt ext H σ e1 with
    | some σ' =>
      let r2 := runM opt ext H ((if ext then r1.store.guard ext e2 else μ).bindLet ext σ x e1)
        ((x, r1.val) :: σ') e2
      ⟨r2.val, r1.fails || r2.fails, r1.raises.join r2.raises, μ.defsOf r2.store⟩
    | none => ⟨AVal.bot, r1.fails || false, r1.raises.join Flat.bot, μ⟩
  | .lam x b =>
    -- one pass on the body for each summary
    let run (P : Flat A) := runM opt ext H (μ.body ext x b) ((x, AVal.ofFlat P) :: σ) b
    let summ (P : Flat A) (r : Run A) : List (Summary A) :=
      match b with
      | .lam _ _ => r.val.sums.map fun T => ⟨P, T.pre :: T.rest, T.res, T.fails, T.raises⟩
      | _ => [⟨P, [], r.val.flat, r.fails, if ext then r.raises else Flat.bot⟩]
    let rs := (H.param x :: H.moreParams x).map fun P => (P, run P)
    ⟨match rs.flatMap fun p => summ p.1 p.2 with
     | S :: Ss => { AVal.summary S with more := Ss }
     | [] => AVal.fnV,
     false, Flat.bot,
     match (lamParams (.lam x b)).getLast? with
     | some y =>
       if ext && μ.fns.any (·.2.last == y) then
         -- the runs of the summaries give the states at the end of the last body
         μ.withExits (μ.joinAll (rs.map fun p => AState.lastState b y p.2.store)) y (.lam x b)
       else μ
     | none => μ⟩
  | .app f a =>
    let rf := runM opt ext H μ σ f
    let ra := runM opt ext H μ σ a
    ⟨apply opt rf.val ra.val,
     rf.fails || ra.fails || callMayFail rf.val ra.val ||
       μ.entryFails ext H σ (.app f a) || μ.relFails (ext && !opt) H σ (.app f a),
     (rf.raises.join ra.raises).join (callRaises opt rf.val ra.val),
     match μ.callee? (.app f a), ((μ.callee? (.app f a)).map (·.params.reverse)).getD [] with
     | some fn, p :: ps =>
       if ext && (Expr.app f a).spine.2.all Expr.pure && ra.val.within (H.anyParam p) &&
           argsFitR opt ext H μ σ ps f
       then μ.afterCall fn.last
       else μ.forget
     | _, _ => μ.forget⟩
  | .letrec f x b e2 =>
    let P := H.param x
    let Ps := restPres H b
    let R := H.result f
    let μ' := (μ.forgetName f).direct ext f (.lam x b) σ [b, e2]
    let μb := μ'.body ext x b
    let env (F : Bool) (E : Flat A) :=
      (x, AVal.ofFlat P) :: (f, AVal.summary ⟨P, Ps, R, F, E⟩) :: σ
    let raisesIn (E : Flat A) :=
      let r := runM opt ext H μb (env false E) b
      if b.isLam then (r.val.sum.map Summary.raises).getD Flat.ctorV else r.raises
    let E := if ext then
        let E₀ := raisesIn Flat.bot
        if E₀.leq Flat.bot then E₀
        else if (raisesIn E₀).leq E₀ then E₀ else Flat.ctorV
      else Flat.bot
    -- one pass for whether the last body may fail, and for its result when it can't. The
    -- inference (`opt`) doesn't run the body again: the checker checks its final hints.
    let r := runM opt ext H μb (env false E) b
    let fails := lastFailsOf b r.val r.fails
    let res := lastResOf b (rerun (fun F => (runM opt ext H μb (env F E) b).val) (!opt && fails) r.val)
    let S : Summary A := ⟨P, Ps, R, fails, E⟩
    let r2 := runM opt ext H μ' ((f, if opt || res.leq R then AVal.summary S else AVal.fnV) :: σ) e2
    ⟨r2.val, r2.fails, r2.raises, μ.stay (.letrec f x b e2)⟩
  | .letand f x b r =>
    let σg := groupVals opt ext H σ (Expr.letand f x b r).group.1 (fun σ' =>
      let σb := (x, AVal.ofFlat (H.param x)) :: σ'
      let rb := runM opt ext H (μ.body ext x b) σb b
      bodyInfo ext b rb.val rb.fails (if ext then rb.raises else Flat.bot) ::
        chainR opt ext H μ σ' r) ++ σ
    let ra := afterR opt ext H (μ.forgetNames ((Expr.letand f x b r).group.1.map (·.1))) σg r
    ⟨ra.1, ra.2.1, ra.2.2, μ.stay (.letand f x b r)⟩
  | .ite c t e =>
    let rc := runM opt ext H μ σ c
    let ac := rc.val
    let rt := if ac.tt then (μ.branch opt ext H c true σ).map (runM opt ext H (μ.assumeRel ext c true) · t)
      else none
    let re := if ac.ff then (μ.branch opt ext H c false σ).map (runM opt ext H (μ.assumeRel ext c false) · e)
      else none
    ⟨joinOpt (rt.map (·.val)) (re.map (·.val)),
     rc.fails || !ac.within Flat.anyBool || (ac.tt && (rt.map (·.fails)).getD false) ||
       (ac.ff && (re.map (·.fails)).getD false),
     (rc.raises.join (if ac.tt then (rt.map (·.raises)).getD Flat.bot else Flat.bot)).join
       (if ac.ff then (re.map (·.raises)).getD Flat.bot else Flat.bot),
     if !c.pure then μ.forget
     else
       match rt.map (·.store), re.map (·.store) with
       | some μ₁, some μ₂ => μ.defsOf (μ₁.join μ₂)
       | some μ₁, none => μ.defsOf μ₁
       | none, some μ₂ => μ.defsOf μ₂
       | none, none => μ⟩
  | .assert c =>
    let rc := runM opt ext H μ σ c
    ⟨AVal.unitV, rc.fails || !rc.val.within Flat.anyBool || (rc.val.ff && !μ.proves ext H σ c),
     rc.raises, μ.stay (.assert c)⟩
  | .ctor c v =>
    let rv := runM opt ext H μ σ v
    ⟨if ext then AVal.ofFlat { Flat.bot with ctors := [c], args := [(c, rv.val.flat)] }
     else AVal.ctorV,
     rv.fails, rv.raises, μ.stay (.ctor c v)⟩
  | .raise v =>
    let rv := runM opt ext H μ σ v
    ⟨AVal.bot, if ext then rv.fails || !rv.val.ctorsOnly else true,
     rv.raises.join rv.val.ctorPart, μ.stay (.raise v)⟩
  | .matchList s n x xs c =>
    let rs := runM opt ext H μ σ s
    let vs := rs.val
    if ext then
      let rn := if vs.mayBeNilI then some (runM opt ext H μ σ n) else none
      let rc := if vs.headsI.leq Flat.bot then none
        else some (runM opt ext H (μ.forgetNames [x, xs]) ((xs, vs.tailsI) :: (x, AVal.ofFlat vs.headsI) :: σ) c)
      ⟨joinOpt (rn.map (·.val)) (rc.map (·.val)),
       rs.fails || !vs.within Flat.listV || (vs.mayBeNilI && (rn.map (·.fails)).getD false) ||
         (!vs.headsI.leq Flat.bot && (rc.map (·.fails)).getD false),
       (rs.raises.join ((rn.map (·.raises)).getD Flat.bot)).join ((rc.map (·.raises)).getD Flat.bot),
       μ.stay (.matchList s n x xs c)⟩
    else
      let rn := if vs.mayBeNil then some (runM opt ext H μ σ n) else none
      let rc := if vs.heads.leq Flat.bot then none
        else some (runM opt ext H (μ.forgetNames [x, xs]) ((xs, vs.tails) :: (x, AVal.ofFlat vs.heads) :: σ) c)
      ⟨joinOpt (rn.map (·.val)) (rc.map (·.val)),
       rs.fails || !vs.within Flat.listV || (vs.mayBeNil && (rn.map (·.fails)).getD false) ||
         (!vs.heads.leq Flat.bot && (rc.map (·.fails)).getD false),
       (rs.raises.join ((rn.map (·.raises)).getD Flat.bot)).join ((rc.map (·.raises)).getD Flat.bot),
       μ.stay (.matchList s n x xs c)⟩
  | .ref site v =>
    let rv := runM opt ext H μ σ v
    ⟨if ext then AVal.ofFlat { Flat.bot with refs := [site] } else AVal.top,
     if ext then rv.fails || !fitsAt H [site] rv.val else true,
     rv.raises, μ.stay (.ref site v)⟩
  | .alloc site n v =>
    let rn := runM opt ext H μ σ n
    let rv := runM opt ext H μ σ v
    ⟨if ext then AVal.ofFlat { Flat.bot with arrs := [site] } else AVal.top,
     if ext then
       rn.fails || rv.fails || !rn.val.within Flat.ints || (cmpLe (const 0) rn.val.int).2 ||
         !rn.val.flat.leq (H.len site) || !fitsAt H [site] rv.val
     else true,
     rn.raises.join rv.raises,
     if n.pure && v.pure then μ.alloc H σ site rv.val.flat else μ.forget⟩
  | .deref r =>
    let rr := runM opt ext H μ σ r
    ⟨if ext then AVal.ofFlat (Hints.joinAt H.cell rr.val.refs) else AVal.top,
     if ext then rr.fails || !rr.val.refsOnly else true, rr.raises, μ.stay (.deref r)⟩
  | .get a i =>
    let ra := runM opt ext H μ σ a
    let ri := runM opt ext H μ σ i
    ⟨if ext then AVal.ofFlat (Hints.joinAt (μ.read H σ · i ri.val.int) ra.val.arrs) else AVal.top,
     if ext then ra.fails || ri.fails || !ra.val.arrsOnly || !μ.inBoundsAt H σ a i ra.val ri.val
     else true,
     ra.raises.join ri.raises, μ.stay (.get a i)⟩
  | .len a =>
    let ra := runM opt ext H μ σ a
    ⟨if ext then AVal.ofFlat (Hints.joinAt H.len ra.val.arrs) else AVal.top,
     if ext then ra.fails || !ra.val.arrsOnly else true, ra.raises, μ.stay (.len a)⟩
  | .listLen a =>
    let ra := runM opt ext H μ σ a
    ⟨AVal.ofInt (if ext then ra.val.lenI else AbsDomain.top),
     ra.fails || !ra.val.within Flat.listV, ra.raises, μ.stay (.listLen a)⟩
  | .assign r v =>
    let rr := runM opt ext H μ σ r
    let rv := runM opt ext H μ σ v
    ⟨if ext then AVal.unitV else AVal.top,
     if ext then rr.fails || rv.fails || !rr.val.refsOnly || !fitsAt H rr.val.refs rv.val else true,
     rr.raises.join rv.raises, μ.stay (.assign r v)⟩
  | .set a i v =>
    let ra := runM opt ext H μ σ a
    let ri := runM opt ext H μ σ i
    let rv := runM opt ext H μ σ v
    ⟨if ext then AVal.unitV else AVal.top,
     if ext then
       ra.fails || ri.fails || rv.fails || !ra.val.arrsOnly ||
         !μ.inBoundsAt H σ a i ra.val ri.val || !fitsAt H ra.val.arrs rv.val
     else true,
     (ra.raises.join ri.raises).join rv.raises,
     if a.pure && i.pure && v.pure then μ.write ra.val.arrs i ri.val.int rv.val.flat
     else μ.forget⟩
  | .tryw a k h =>
    let ra := runM opt ext H μ σ a
    let ea := ra.raises
    let rh := if ea.leq Flat.bot then none else some (runM opt ext H (μ.forgetName k) ((k, AVal.ofFlat ea) :: σ) h)
    ⟨if ext then ra.val.join ((rh.map (·.val)).getD AVal.bot) else AVal.top,
     if ext then ra.fails || (!ea.leq Flat.bot && (rh.map (·.fails)).getD false) else true,
     (rh.map (·.raises)).getD Flat.bot, μ.stay (.tryw a k h)⟩
  | .ctorCase s c x h m =>
    let rs := runM opt ext H μ σ s
    let vs := rs.val
    let rh := if vs.mayBeCtor c then some (runM opt ext H (μ.forgetName x) (hitEnv σ s vs c x) h) else none
    let rm := if vs.mayBeOtherCtor c then some (runM opt ext H μ (σ.bind s (vs.withoutCtor c)) m)
      else none
    ⟨if ext then joinOpt (rh.map (·.val)) (rm.map (·.val)) else AVal.top,
     if ext then
       rs.fails || !vs.ctorsOnly || (vs.mayBeCtor c && (rh.map (·.fails)).getD false) ||
         (vs.mayBeOtherCtor c && (rm.map (·.fails)).getD false)
     else true,
     (rs.raises.join ((rh.map (·.raises)).getD Flat.bot)).join ((rm.map (·.raises)).getD Flat.bot),
     μ.stay (.ctorCase s c x h m)⟩
  | .record fs =>
    let rl := runListM opt ext H μ σ fs
    ⟨AVal.recordOf (some rl.fields), rl.fails, rl.raises, μ.stay (.record fs)⟩
  | .field e i =>
    let re := runM opt ext H μ σ e
    ⟨match re.val.fields with
     | some ws => AVal.ofFlat (ws[i]?.getD Flat.bot)
     | none => if re.val.record then AVal.top else AVal.ofFlat Flat.bot,
     re.fails || !re.val.hasField i, re.raises, μ.stay (.field e i)⟩
  | .setField e i v =>
    let re := runM opt ext H μ σ e
    let rv := runM opt ext H μ σ v
    ⟨if re.val.record then AVal.recordOf (re.val.fields.map (·.set i rv.val.flat))
     else AVal.ofFlat Flat.bot,
     re.fails || rv.fails || !re.val.hasField i, re.raises.join rv.raises, μ.stay (.setField e i v)⟩

/-- `runM` on the fields `fs` of a record, as `fieldsOfM`, `listM`, `mayFailListM` and
    `raisesListM` (`runListM_eq`). -/
def runListM [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) :
    List Expr → RunList A
  | [] => ⟨[], if ext then AVal.itemsOf [] else AVal.listOf Flat.bot, false, Flat.bot⟩
  | f :: fs =>
    let r := runM opt ext H μ σ f
    let rs := runListM opt ext H μ σ fs
    ⟨r.val.flat :: rs.fields, if ext then r.val.consI rs.val else r.val.cons rs.val,
     r.fails || rs.fails || !rs.val.within Flat.listV, r.raises.join rs.raises⟩

/-- `chainInfoM`, with `runM` (`chainR_eq`). -/
def chainR [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) :
    Expr → List (Flat A × Bool × Flat A)
  | .letand _ y c r =>
    let σb := (y, AVal.ofFlat (H.param y)) :: σ
    let rc := runM opt ext H (μ.body ext y c) σb c
    bodyInfo ext c rc.val rc.fails (if ext then rc.raises else Flat.bot) :: chainR opt ext H μ σ r
  | .letrec _ y c _ =>
    let σb := (y, AVal.ofFlat (H.param y)) :: σ
    let rc := runM opt ext H (μ.body ext y c) σb c
    [bodyInfo ext c rc.val rc.fails (if ext then rc.raises else Flat.bot)]
  | _ => []

/-- `aevalAfterM`, `mayFailAfterM` and `raisesAfterM`, with `runM` (`afterR_eq`). -/
def afterR [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) :
    Expr → AVal A × Bool × Flat A
  | .letand _ _ _ r => afterR opt ext H μ σ r
  | .letrec _ _ _ e2 =>
    let r := runM opt ext H μ σ e2
    (r.val, r.fails, r.raises)
  | _ => (AVal.top, true, Flat.ctorV)

/-- `argsFitM`, with `runM` (`argsFitR_eq`). -/
def argsFitR [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A)
    (ps : List Var) : Expr → Bool
  | .app g b =>
    match ps with
    | p :: ps => (runM opt ext H μ σ b).val.within (H.anyParam p) && argsFitR opt ext H μ σ ps g
    | [] => false
  | _ => ps.isEmpty


end

section Eq
variable [NumDomain A] (opt ext : Bool) (H : Hints A)

mutual

/-- `runM` gives what `aevalM`, `mayFailM`, `raisesM` and `storeM` give. -/
theorem runM_eq : ∀ (μ : AState A) (σ : AEnv A) (e : Expr),
    runM opt ext H μ σ e =
      ⟨aevalM opt ext H μ σ e, mayFailM opt ext H μ σ e, raisesM opt ext H μ σ e, storeM opt ext H μ σ e⟩
  | μ, σ, .int n => by simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay]
  | μ, σ, .bool b => by simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay]
  | μ, σ, .unit => by simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay]
  | μ, σ, .nil => by simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay]
  | μ, σ, .var x => by simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay]
  | μ, σ, .cons a b => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq μ σ a, runM_eq μ σ b]
  | μ, σ, .binop op a b => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq μ σ a, runM_eq μ σ b]
  | μ, σ, .letin x e1 e2 => by
    simp only [runM, aevalM, mayFailM, raisesM, storeM, runM_eq _ _ e1]
    rcases h : μ.afterAssert opt ext H σ e1 with _ | σ' <;> simp [runM_eq _ _ e2]
  | μ, σ, .lam x b => by
    simp only [runM, aevalM, mayFailM, raisesM, storeM, runM_eq _ _ b, List.map_cons, List.map_map,
      List.flatMap_cons, List.flatMap_map]
    rfl
  | μ, σ, .app f a => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, runM_eq μ σ f, runM_eq μ σ a, argsFitR_eq _ _ _ f]
  | μ, σ, .letrec f x b e2 => by
    simp only [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq _ _ b, runM_eq _ _ e2,
      rerun_self]
  | μ, σ, .letand f x b r => by
    simp only [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq _ _ b, chainR_eq _ _ r,
      afterR_eq _ _ r]
  | μ, σ, .ite c t e => by
    simp only [runM, aevalM, mayFailM, raisesM, storeM, runM_eq _ _ c]
    cases (aevalM opt ext H μ σ c).tt <;> cases (aevalM opt ext H μ σ c).ff <;>
      cases μ.branch opt ext H c true σ <;> cases μ.branch opt ext H c false σ <;>
      simp [runM_eq _ _ t, runM_eq _ _ e]
  | μ, σ, .assert c => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq μ σ c]
  | μ, σ, .ctor c v => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq μ σ v]
  | μ, σ, .raise v => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq μ σ v]
  | μ, σ, .matchList s n x xs c => by
    simp only [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq _ _ s]
    by_cases hx : ext = true
    · simp only [ite_eq_left hx]
      cases (aevalM opt ext H μ σ s).mayBeNilI <;> cases (aevalM opt ext H μ σ s).headsI.leq Flat.bot <;>
        simp [runM_eq _ _ n, runM_eq _ _ c]
    · simp only [ite_eq_right hx]
      cases (aevalM opt ext H μ σ s).mayBeNil <;> cases (aevalM opt ext H μ σ s).heads.leq Flat.bot <;>
        simp [runM_eq _ _ n, runM_eq _ _ c]
  | μ, σ, .ref site v => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq μ σ v]
  | μ, σ, .alloc site n v => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, runM_eq μ σ n, runM_eq μ σ v]
  | μ, σ, .deref r => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq μ σ r]
  | μ, σ, .get a i => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq μ σ a, runM_eq μ σ i]
  | μ, σ, .len a => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq μ σ a]
  | μ, σ, .listLen a => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq μ σ a]
  | μ, σ, .assign r v => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq μ σ r, runM_eq μ σ v]
  | μ, σ, .set a i v => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, runM_eq μ σ a, runM_eq μ σ i,
      runM_eq μ σ v]
  | μ, σ, .tryw a k h => by
    simp only [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq _ _ a]
    cases (raisesM opt ext H μ σ a).leq Flat.bot <;> simp [runM_eq _ _ h]
  | μ, σ, .ctorCase s c x h m => by
    simp only [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq _ _ s]
    cases (aevalM opt ext H μ σ s).mayBeCtor c <;> cases (aevalM opt ext H μ σ s).mayBeOtherCtor c <;>
      simp [runM_eq _ _ h, runM_eq _ _ m]
  | μ, σ, .record fs => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runListM_eq μ σ fs]
  | μ, σ, .field e i => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq μ σ e]
  | μ, σ, .setField e i v => by
    simp [runM, aevalM, mayFailM, raisesM, storeM, AState.stay, runM_eq μ σ e, runM_eq μ σ v]

/-- `runListM` gives what `fieldsOfM`, `listM`, `mayFailListM` and `raisesListM` give. -/
theorem runListM_eq : ∀ (μ : AState A) (σ : AEnv A) (fs : List Expr),
    runListM opt ext H μ σ fs =
      ⟨fieldsOfM opt ext H μ σ fs, listM opt ext H μ σ fs, mayFailListM opt ext H μ σ fs,
        raisesListM opt ext H μ σ fs⟩
  | μ, σ, [] => by simp [runListM, fieldsOfM, listM, mayFailListM, raisesListM]
  | μ, σ, f :: fs => by
    simp [runListM, fieldsOfM, listM, mayFailListM, raisesListM, runM_eq μ σ f, runListM_eq μ σ fs]

theorem chainR_eq : ∀ (μ : AState A) (σ : AEnv A) (e : Expr),
    chainR opt ext H μ σ e = chainInfoM opt ext H μ σ e
  | μ, σ, e => by
    cases e with
    | letand _ y c r => simp [chainR, chainInfoM, runM_eq _ _ c, chainR_eq μ σ r]
    | letrec _ y c _ => simp [chainR, chainInfoM, runM_eq _ _ c]
    | _ => simp [chainR, chainInfoM]

theorem afterR_eq : ∀ (μ : AState A) (σ : AEnv A) (e : Expr),
    afterR opt ext H μ σ e =
      (aevalAfterM opt ext H μ σ e, mayFailAfterM opt ext H μ σ e, raisesAfterM opt ext H μ σ e)
  | μ, σ, e => by
    cases e with
    | letand _ _ _ r => simp [afterR, aevalAfterM, mayFailAfterM, raisesAfterM, afterR_eq μ σ r]
    | letrec _ _ _ e2 => simp [afterR, aevalAfterM, mayFailAfterM, raisesAfterM, runM_eq μ σ e2]
    | _ => simp [afterR, aevalAfterM, mayFailAfterM, raisesAfterM]

theorem argsFitR_eq : ∀ (μ : AState A) (σ : AEnv A) (ps : List Var) (e : Expr),
    argsFitR opt ext H μ σ ps e = argsFitM opt ext H μ σ ps e
  | μ, σ, ps, e => by
    cases e with
    | app g b => cases ps <;> simp [argsFitR, argsFitM, runM_eq μ σ b, argsFitR_eq μ σ _ g]
    | _ => simp [argsFitR, argsFitM]



end

end Eq

/-- `aevalM`, as the compiled code computes it (`aevalM_eq_run`). -/
def aevalRun [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) (e : Expr) :
    AVal A :=
  (runM opt ext H μ σ e).val

/-- `mayFailM`, as the compiled code computes it. -/
def mayFailRun [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) (e : Expr) :
    Bool :=
  (runM opt ext H μ σ e).fails

/-- `raisesM`, as the compiled code computes it. -/
def raisesRun [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) (e : Expr) :
    Flat A :=
  (runM opt ext H μ σ e).raises

/-- `storeM`, as the compiled code computes it. -/
def storeRun [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) (e : Expr) :
    AState A :=
  (runM opt ext H μ σ e).store

@[csimp] theorem aevalM_eq_run : @aevalM = @aevalRun := by
  funext A _ opt ext H μ σ e
  simp [aevalRun, runM_eq]

@[csimp] theorem mayFailM_eq_run : @mayFailM = @mayFailRun := by
  funext A _ opt ext H μ σ e
  simp [mayFailRun, runM_eq]

@[csimp] theorem raisesM_eq_run : @raisesM = @raisesRun := by
  funext A _ opt ext H μ σ e
  simp [raisesRun, runM_eq]

@[csimp] theorem storeM_eq_run : @storeM = @storeRun := by
  funext A _ opt ext H μ σ e
  simp [storeRun, runM_eq]

/-- The value of `e` and the state after it, in one pass. -/
def aevalStore [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) (e : Expr) :
    AVal A × AState A :=
  let r := runM opt ext H μ σ e
  (r.val, r.store)


section OfList
variable [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A)

/-- `listM fs` is `aevalM` of the list `Expr.ofList fs`. -/
theorem aevalM_ofList (fs : List Expr) :
    aevalM opt ext H μ σ (Expr.ofList fs) = listM opt ext H μ σ fs := by
  induction fs with
  | nil => simp [aevalM, listM]
  | cons f fs ih => simp [aevalM, listM, ih]

/-- `mayFailListM fs` is `mayFailM` of the list `Expr.ofList fs`. -/
theorem mayFailM_ofList (fs : List Expr) :
    mayFailM opt ext H μ σ (Expr.ofList fs) = mayFailListM opt ext H μ σ fs := by
  induction fs with
  | nil => simp [mayFailM, mayFailListM]
  | cons f fs ih => simp [mayFailM, mayFailListM, ih, aevalM_ofList]

/-- The fields of a list written `a :: b :: ... :: []`, one per element. Only the proofs use
    it: `aeval_sound` gets the fields of `record fs` from the list `Expr.ofList fs`. -/
def fieldsM : Expr → Fields A
  | .nil => some []
  | .cons a b => (fieldsM b).map ((aevalM opt ext H μ σ a).flat :: ·)
  | _ => none

/-- `fieldsM` knows the fields of `Expr.ofList fs`: `fieldsOfM fs`. -/
theorem fieldsM_ofList (fs : List Expr) :
    fieldsM opt ext H μ σ (Expr.ofList fs) = some (fieldsOfM opt ext H μ σ fs) := by
  induction fs with
  | nil => simp [fieldsM, fieldsOfM]
  | cons f fs ih => simp [fieldsM, fieldsOfM, ih]

/-- `raisesListM fs` is `raisesM` of the list `Expr.ofList fs`. -/
theorem raisesM_ofList (fs : List Expr) :
    raisesM opt ext H μ σ (Expr.ofList fs) = raisesListM opt ext H μ σ fs := by
  induction fs with
  | nil => simp [raisesM, raisesListM]
  | cons f fs ih => simp [raisesM, raisesListM, ih]

end OfList

/-- The abstract environment of the code after the group of `letand f x b r`: the
    functions of the group (`groupVals`), then `σ`. -/
def letandEnv [NumDomain A] (opt ext : Bool) (H : Hints A) (μ : AState A) (σ : AEnv A) (f x : Var)
    (b r : Expr) : AEnv A :=
  groupVals opt ext H σ (Expr.letand f x b r).group.1 (fun σ' =>
    let σb := (x, AVal.ofFlat (H.param x)) :: σ'
    bodyInfo ext b (aevalM opt ext H (μ.body ext x b) σb b) (mayFailM opt ext H (μ.body ext x b) σb b)
      (if ext then raisesM opt ext H (μ.body ext x b) σb b else Flat.bot) :: chainInfoM opt ext H μ σ' r) ++ σ

theorem aevalM_letand [NumDomain A] {opt ext : Bool} {H : Hints A} {μ : AState A} {σ : AEnv A} {f x : Var}
    {b r : Expr} :
    aevalM opt ext H μ σ (.letand f x b r) =
      aevalAfterM opt ext H (μ.forgetNames ((Expr.letand f x b r).group.1.map (·.1)))
        (letandEnv opt ext H μ σ f x b r) r := by
  rw [aevalM]
  rfl

theorem mayFailM_letand [NumDomain A] {opt ext : Bool} {H : Hints A} {μ : AState A} {σ : AEnv A} {f x : Var}
    {b r : Expr} :
    mayFailM opt ext H μ σ (.letand f x b r) =
      mayFailAfterM opt ext H (μ.forgetNames ((Expr.letand f x b r).group.1.map (·.1)))
        (letandEnv opt ext H μ σ f x b r) r := by
  rw [mayFailM]
  rfl

/-- The checker. -/
abbrev aeval [NumDomain A] (H : Hints A) (σ : AEnv A) (e : Expr) : AVal A :=
  aevalM false false H .empty σ e

/-- The checker for errors. Without `rels`, it doesn't use the facts (`AState.relational`). -/
abbrev mayFail [NumDomain A] (H : Hints A) (σ : AEnv A) (e : Expr) (rels : Bool := true) : Bool :=
  mayFailM false false H (.start rels) σ e

/-- `aeval` with arrays, refs, exceptions and the elements of lists (unproved).
    `diva analyze` and the inference use it. -/
abbrev aevalExt [NumDomain A] (H : Hints A) (μ : AState A) (σ : AEnv A) (e : Expr) :
    AVal A :=
  aevalM false true H μ σ e

/-- The exceptions `e` may raise, with arrays, refs and exceptions analyzed (unproved). -/
abbrev raisesExt [NumDomain A] (H : Hints A) (μ : AState A) (σ : AEnv A) (e : Expr) :
    Flat A :=
  raisesM false true H μ σ e

/-- Whether `e` may fail, or raise an exception that it doesn't catch, with arrays, refs
    and exceptions analyzed (unproved). -/
def mayFailExt [NumDomain A] (H : Hints A) (μ : AState A) (σ : AEnv A) (e : Expr) : Bool :=
  mayFailM false true H μ σ e || !(raisesExt H μ σ e).leq Flat.bot

/-- The result of the last body of `b`, after the `fun`s it starts with, with the facts if
    `r`. -/
def lastRes [NumDomain A] (H : Hints A) (σ : AEnv A) (b : Expr) (r : Bool := true) : Flat A :=
  lastResOf b (aevalM false false H (.start r) σ b)

/-- Whether the last body of `b`, after the `fun`s it starts with, may fail, with the facts if
    `r`. -/
def lastFails [NumDomain A] (H : Hints A) (σ : AEnv A) (b : Expr) (r : Bool := true) : Bool :=
  lastFailsOf b (aevalM false false H (.start r) σ b) (mayFailM false false H (.start r) σ b)

/-- The value `aeval` gives `f` in `let rec f x = b in ...` (see `aevalM`), with the facts if
    `r`. -/
def letrecVal [NumDomain A] (H : Hints A) (σ : AEnv A) (f x : Var) (b : Expr)
    (r : Bool := true) : AVal A :=
  let P := H.param x
  let Ps := restPres H b
  let R := H.result f
  let env (F : Bool) := (x, AVal.ofFlat P) :: (f, AVal.summary ⟨P, Ps, R, F, Flat.bot⟩) :: σ
  let fails := lastFails H (env false) b r
  let S : Summary A := ⟨P, Ps, R, fails, Flat.bot⟩
  if false || (lastRes H (env fails) b r).leq R then AVal.summary S else AVal.fnV

end Diva.AbsInt
