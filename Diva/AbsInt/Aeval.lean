import Diva.AbsInt.AVal

/-!
# Abstract evaluation (proved, except the `ext` part)

`aeval H σ e` over-approximates the values of `e` (`AVal`), in any `NumDomain`.
Integers and booleans are tracked by value, other kinds only by kind.

An `if` narrows the variables that its condition compares (`AEnv.assume`), and skips
a branch that can't be taken.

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

/-- `e` as `x + k`: a constant expression gives `(.int k, 0)`, `x + k` and `k + x` give
    `(x, k)`, `x - k` gives `(x, -k)`, and any other `e` gives `(e, 0)`. -/
def withOffset (e : Expr) : Expr × Int :=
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
  -- `a && b` (`if a then b else false`) is true: both are. `a || b` (`if a then true else
  -- b`) is false: both are.
  | .ite a t e, true =>
    if e = .bool false then (σ.assume a true).bind (·.assume t true) else some σ
  | .ite a t e, false =>
    if t = .bool true then (σ.assume a false).bind (·.assume e false) else some σ
  | _, _ => some σ

/-- `σ` for the code after `e1`: after `assert c`, `c` holds, so `σ` is narrowed by it, as
    in the branch of an `if`. `none` if `c` can't hold: the code after `e1` never runs. -/
def afterAssert (σ : AEnv A) : Expr → Option (AEnv A)
  | .assert c => σ.assume c true
  | _ => some σ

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
  | [] => AVal.top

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
  | .ge, a, b => !(a.within Flat.ints && b.within Flat.ints)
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

/-- `a.(i)` is in bounds: `i` is an integer, `0 <= i`, and `i` is less than
    the length of the arrays of each site of `a`. -/
def inBounds [NumDomain A] (H : Hints A) (a i : AVal A) : Bool :=
  i.within Flat.ints && !(cmpLe (const 0) i.int).2 &&
    a.arrs.all fun s => !(cmpLt i.int (H.len s).int).2

/-- `v` fits in the contents of each site of `ss`. -/
def fitsAt [NumDomain A] (H : Hints A) (ss : List Nat) (v : AVal A) : Bool :=
  ss.all fun s => v.flat.leq (H.cell s)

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
def aevalM [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) : Expr → AVal A
  | .int n => AVal.ofInt (const n)
  | .bool b => AVal.bools b !b
  | .unit => AVal.unitV
  | .nil => if ext then AVal.itemsOf [] else AVal.listOf Flat.bot
  | .cons a b =>
    if ext then (aevalM opt ext H σ a).consI (aevalM opt ext H σ b)
    else (aevalM opt ext H σ a).cons (aevalM opt ext H σ b)
  | .var x => σ.get x
  | .binop op a b => abinopE op a b (aevalM opt ext H σ a) (aevalM opt ext H σ b)
  -- after `assert c`, `c` holds (`afterAssert`). If `c` can't hold, `e2` never runs.
  | .letin x e1 e2 =>
    match σ.afterAssert e1 with
    | some σ' => aevalM opt ext H ((x, aevalM opt ext H σ e1) :: σ') e2
    | none => AVal.bot
  | .lam x b =>
    -- the summaries for the precondition `P` of `x`: the body, analyzed with `x` in `P`
    let summs (P : Flat A) : List (Summary A) :=
      let σb := (x, AVal.ofFlat P) :: σ
      match b with
      | .lam _ _ =>
        -- a curried function: `x`, then the parameters of the inner function, for each
        -- summary of the inner function
        (aevalM opt ext H σb b).sums.map fun T => ⟨P, T.pre :: T.rest, T.res, T.fails, T.raises⟩
      | _ =>
        [⟨P, [], (aevalM opt ext H σb b).flat, mayFailM opt ext H σb b,
          if ext then raisesM opt ext H σb b else Flat.bot⟩]
    -- the summaries for each precondition of `x` that the hints give
    match (H.param x :: H.moreParams x).flatMap summs with
    | S :: Ss => { AVal.summary S with more := Ss }
    | [] => AVal.fnV
  | .app f a => apply opt (aevalM opt ext H σ f) (aevalM opt ext H σ a)
  | .letrec f x b e2 =>
    -- the claimed summary, checked against the body (which may call `f`)
    let P := H.param x
    let Ps := restPres H b
    let R := H.result f
    let env (F : Bool) (E : Flat A) :=
      (x, AVal.ofFlat P) :: (f, AVal.summary ⟨P, Ps, R, F, E⟩) :: σ
    -- the exceptions the last body may raise (only with `ext`), assuming those `E` for the
    -- recursive calls
    let raisesIn (E : Flat A) :=
      if b.isLam then ((aevalM opt ext H (env false E) b).sum.map Summary.raises).getD Flat.ctorV
      else raisesM opt ext H (env false E) b
    -- first assuming none, then those found. If these give more, any exception.
    let E := if ext then
        let E₀ := raisesIn Flat.bot
        if E₀.leq Flat.bot then E₀
        else if (raisesIn E₀).leq E₀ then E₀ else Flat.ctorV
      else Flat.bot
    -- whether the last body may fail, assuming that the recursive calls don't
    let fails := lastFailsOf b (aevalM opt ext H (env false E) b) (mayFailM opt ext H (env false E) b)
    -- the last body's result, assuming the claimed summary for the recursive calls
    let res := lastResOf b (aevalM opt ext H (env fails E) b)
    let S : Summary A := ⟨P, Ps, R, fails, E⟩
    aevalM opt ext H ((f, if opt || res.leq R then AVal.summary S else AVal.fnV) :: σ) e2
  | .letand f x b r =>
    -- the functions of the group, then the code after the group (`groupVals`)
    let σg := groupVals opt ext H σ (Expr.letand f x b r).group.1 (fun σ' =>
      let σb := (x, AVal.ofFlat (H.param x)) :: σ'
      bodyInfo ext b (aevalM opt ext H σb b) (mayFailM opt ext H σb b)
        (if ext then raisesM opt ext H σb b else Flat.bot) :: chainInfoM opt ext H σ' r) ++ σ
    aevalAfterM opt ext H σg r
  | .ite c t e =>
    -- a branch is taken only if the condition may have that value
    joinOpt
      (if (aevalM opt ext H σ c).tt then (σ.assume c true).map (aevalM opt ext H · t) else none)
      (if (aevalM opt ext H σ c).ff then (σ.assume c false).map (aevalM opt ext H · e) else none)
  | .assert _ => AVal.unitV
  | .ctor c v =>
    if ext then AVal.ofFlat { Flat.bot with ctors := [c], args := [(c, (aevalM opt ext H σ v).flat)] }
    else AVal.ctorV
  | .raise _ => AVal.bot   -- never gives a value
  | .matchList s n x xs c =>
    -- a branch is taken only if the list may be `[]`, or may have a first element
    let vs := aevalM opt ext H σ s
    if ext then
      -- the same, using the elements one by one if they are known (`items`)
      joinOpt
        (if vs.mayBeNilI then some (aevalM opt ext H σ n) else none)
        (if vs.headsI.leq Flat.bot then none
         else some (aevalM opt ext H ((xs, vs.tailsI) :: (x, AVal.ofFlat vs.headsI) :: σ) c))
    else
    joinOpt
      (if vs.mayBeNil then some (aevalM opt ext H σ n) else none)
      (if vs.heads.leq Flat.bot then none
       else some (aevalM opt ext H ((xs, vs.tails) :: (x, AVal.ofFlat vs.heads) :: σ) c))
  -- the store, only with `ext`: a ref or an array is described by its allocation
  -- sites, and what it contains by the hints of these sites (`Hints.cell`)
  | .ref site _ => if ext then AVal.ofFlat { Flat.bot with refs := [site] } else AVal.top
  | .alloc site _ _ => if ext then AVal.ofFlat { Flat.bot with arrs := [site] } else AVal.top
  | .deref r =>
    if ext then AVal.ofFlat (Hints.joinAt H.cell (aevalM opt ext H σ r).refs) else AVal.top
  | .get a _ =>
    if ext then AVal.ofFlat (Hints.joinAt H.cell (aevalM opt ext H σ a).arrs) else AVal.top
  | .len a =>
    if ext then AVal.ofFlat (Hints.joinAt H.len (aevalM opt ext H σ a).arrs) else AVal.top
  -- the number of elements of a list: an integer, with `ext` one of the lengths of the
  -- lists `a` may be
  | .listLen a => AVal.ofInt (if ext then (aevalM opt ext H σ a).lenI else AbsDomain.top)
  | .assign _ _ | .set _ _ _ => if ext then AVal.unitV else AVal.top
  -- exceptions, only with `ext`: the value of `try a with k -> h` is that of `a`, or
  -- that of `h` if `a` may raise an exception
  | .tryw a k h =>
    if ext then
      let ea := raisesM opt ext H σ a
      (aevalM opt ext H σ a).join
        (if ea.leq Flat.bot then AVal.bot else aevalM opt ext H ((k, AVal.ofFlat ea) :: σ) h)
    else AVal.top
  | .ctorCase s c x h m =>
    if ext then
      let vs := aevalM opt ext H σ s
      joinOpt
        (if vs.mayBeCtor c then some (aevalM opt ext H (hitEnv σ s vs c x) h) else none)
        (if vs.mayBeOtherCtor c then some (aevalM opt ext H (σ.bind s (vs.withoutCtor c)) m)
         else none)
    else AVal.top
  -- records: the fields of `record e` are known if `e` is a list written element by
  -- element (`fieldsM`)
  | .record e =>
    AVal.recordOf (fieldsM opt ext H σ e)
  | .field e i =>
    match (aevalM opt ext H σ e).fields with
    | some ws => AVal.ofFlat (ws[i]?.getD Flat.bot)
    | none => AVal.top
  -- `{e with i = v}` where `e` is no record fails: no value
  | .setField e i v =>
    let a := aevalM opt ext H σ e
    if a.record then AVal.recordOf (a.fields.map (·.set i (aevalM opt ext H σ v).flat))
    else AVal.ofFlat Flat.bot
  | .recordOf fs => AVal.recordOf (some (fieldsOfM opt ext H σ fs))

/-- Whether `e` may end in an error: division by zero, a failed `assert`, a type
    error (like `1 + true`), an unbound variable, or an exception. The checker is
    `mayFail` (`opt = false`). -/
def mayFailM [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) : Expr → Bool
  | .int _ | .bool _ | .unit | .nil | .lam _ _ => false
  -- a variable `σ` knows is bound (see `AEnv.Bound`)
  | .var x => (σ.lookup x).isNone
  | .binop op a b =>
    mayFailM opt ext H σ a || mayFailM opt ext H σ b ||
      opMayFail op (aevalM opt ext H σ a) (aevalM opt ext H σ b)
  | .cons a b =>
    mayFailM opt ext H σ a || mayFailM opt ext H σ b || !(aevalM opt ext H σ b).within Flat.listV
  | .letin x e1 e2 =>
    mayFailM opt ext H σ e1 ||
      match σ.afterAssert e1 with
      | some σ' => mayFailM opt ext H ((x, aevalM opt ext H σ e1) :: σ') e2
      | none => false
  | .app f a =>
    mayFailM opt ext H σ f || mayFailM opt ext H σ a ||
      callMayFail (aevalM opt ext H σ f) (aevalM opt ext H σ a)
  | .letrec f x b e2 =>
    -- `f` as in `aevalM`
    let P := H.param x
    let Ps := restPres H b
    let R := H.result f
    let env (F : Bool) (E : Flat A) :=
      (x, AVal.ofFlat P) :: (f, AVal.summary ⟨P, Ps, R, F, E⟩) :: σ
    -- the exceptions the last body may raise (only with `ext`), assuming those `E` for the
    -- recursive calls
    let raisesIn (E : Flat A) :=
      if b.isLam then ((aevalM opt ext H (env false E) b).sum.map Summary.raises).getD Flat.ctorV
      else raisesM opt ext H (env false E) b
    -- first assuming none, then those found. If these give more, any exception.
    let E := if ext then
        let E₀ := raisesIn Flat.bot
        if E₀.leq Flat.bot then E₀
        else if (raisesIn E₀).leq E₀ then E₀ else Flat.ctorV
      else Flat.bot
    -- whether the last body may fail, assuming that the recursive calls don't
    let fails := lastFailsOf b (aevalM opt ext H (env false E) b) (mayFailM opt ext H (env false E) b)
    -- the last body's result, assuming the claimed summary for the recursive calls
    let res := lastResOf b (aevalM opt ext H (env fails E) b)
    let S : Summary A := ⟨P, Ps, R, fails, E⟩
    mayFailM opt ext H ((f, if opt || res.leq R then AVal.summary S else AVal.fnV) :: σ) e2
  | .letand f x b r =>
    -- the functions of the group, then the code after the group (`groupVals`)
    let σg := groupVals opt ext H σ (Expr.letand f x b r).group.1 (fun σ' =>
      let σb := (x, AVal.ofFlat (H.param x)) :: σ'
      bodyInfo ext b (aevalM opt ext H σb b) (mayFailM opt ext H σb b)
        (if ext then raisesM opt ext H σb b else Flat.bot) :: chainInfoM opt ext H σ' r) ++ σ
    mayFailAfterM opt ext H σg r
  | .ite c t e =>
    -- a branch counts only if it can be taken
    let ac := aevalM opt ext H σ c
    mayFailM opt ext H σ c || !ac.within Flat.anyBool ||
      (ac.tt && ((σ.assume c true).map (mayFailM opt ext H · t)).getD false) ||
      (ac.ff && ((σ.assume c false).map (mayFailM opt ext H · e)).getD false)
  | .assert c =>
    let ac := aevalM opt ext H σ c
    mayFailM opt ext H σ c || !ac.within Flat.anyBool || ac.ff
  | .matchList s n x xs c =>
    -- a branch counts only if it can be taken (as in `aevalM`)
    let vs := aevalM opt ext H σ s
    if ext then
      mayFailM opt ext H σ s || !vs.within Flat.listV ||
        (vs.mayBeNilI && mayFailM opt ext H σ n) ||
        (!vs.headsI.leq Flat.bot &&
          mayFailM opt ext H ((xs, vs.tailsI) :: (x, AVal.ofFlat vs.headsI) :: σ) c)
    else
    mayFailM opt ext H σ s || !vs.within Flat.listV ||
      (vs.mayBeNil && mayFailM opt ext H σ n) ||
      (!vs.heads.leq Flat.bot &&
        mayFailM opt ext H ((xs, vs.tails) :: (x, AVal.ofFlat vs.heads) :: σ) c)
  | .ctor _ e => mayFailM opt ext H σ e
  -- the store, only with `ext` (as in `aevalM`). Each write checks that the value is
  -- in the contents of the sites written to. An array has a length of its site's
  -- hint, and an index must be in bounds.
  | .ref site v =>
    if ext then
      mayFailM opt ext H σ v || !fitsAt H [site] (aevalM opt ext H σ v)
    else true
  | .deref r =>
    if ext then mayFailM opt ext H σ r || !(aevalM opt ext H σ r).refsOnly else true
  | .assign r v =>
    if ext then
      let ar := aevalM opt ext H σ r
      mayFailM opt ext H σ r || mayFailM opt ext H σ v || !ar.refsOnly ||
        !fitsAt H ar.refs (aevalM opt ext H σ v)
    else true
  | .alloc site n v =>
    if ext then
      let an := aevalM opt ext H σ n
      mayFailM opt ext H σ n || mayFailM opt ext H σ v || !an.within Flat.ints ||
        -- `Array.make` fails on a negative length
        (cmpLe (const 0) an.int).2 ||
        !an.flat.leq (H.len site) || !fitsAt H [site] (aevalM opt ext H σ v)
    else true
  | .get a i =>
    if ext then
      let aa := aevalM opt ext H σ a
      mayFailM opt ext H σ a || mayFailM opt ext H σ i || !aa.arrsOnly ||
        !inBounds H aa (aevalM opt ext H σ i)
    else true
  | .set a i v =>
    if ext then
      let aa := aevalM opt ext H σ a
      mayFailM opt ext H σ a || mayFailM opt ext H σ i || mayFailM opt ext H σ v ||
        !aa.arrsOnly || !inBounds H aa (aevalM opt ext H σ i) ||
        !fitsAt H aa.arrs (aevalM opt ext H σ v)
    else true
  | .len a =>
    if ext then mayFailM opt ext H σ a || !(aevalM opt ext H σ a).arrsOnly else true
  | .listLen a => mayFailM opt ext H σ a || !(aevalM opt ext H σ a).within Flat.listV
  -- exceptions, only with `ext`. Then `mayFail` says whether `e` may stop with an error
  -- that isn't an exception, and `raisesM` gives the exceptions `e` may raise.
  | .raise v =>
    if ext then mayFailM opt ext H σ v || !(aevalM opt ext H σ v).ctorsOnly else true
  | .tryw a k h =>
    if ext then
      let ea := raisesM opt ext H σ a
      mayFailM opt ext H σ a ||
        (!ea.leq Flat.bot && mayFailM opt ext H ((k, AVal.ofFlat ea) :: σ) h)
    else true
  | .ctorCase s c x h m =>
    if ext then
      let vs := aevalM opt ext H σ s
      mayFailM opt ext H σ s || !vs.ctorsOnly ||
        (vs.mayBeCtor c && mayFailM opt ext H (hitEnv σ s vs c x) h) ||
        (vs.mayBeOtherCtor c && mayFailM opt ext H (σ.bind s (vs.withoutCtor c)) m)
    else true
  -- records: `record e` fails if `e` isn't written element by element (`fieldsM`): `e`
  -- may not be a list. `e.i` and `{e with i = v}` fail if `e` may not be a record with
  -- more than `i` fields.
  | .record e => mayFailM opt ext H σ e || (fieldsM opt ext H σ e).isNone
  | .field e i => mayFailM opt ext H σ e || !(aevalM opt ext H σ e).hasField i
  | .setField e i v =>
    mayFailM opt ext H σ e || mayFailM opt ext H σ v || !(aevalM opt ext H σ e).hasField i
  -- `recordOf fs` fails if a field fails
  | .recordOf fs => mayFailListM opt ext H σ fs

/-- The exceptions `e` may raise, as values `C v` (only with `ext`, see `aevalM`). -/
def raisesM [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) : Expr → Flat A
  | .int _ | .bool _ | .unit | .nil | .var _ | .lam _ _ => Flat.bot
  | .raise v => (raisesM opt ext H σ v).join (aevalM opt ext H σ v).ctorPart
  | .app f a =>
    ((raisesM opt ext H σ f).join (raisesM opt ext H σ a)).join
      (callRaises opt (aevalM opt ext H σ f) (aevalM opt ext H σ a))
  | .letin x e1 e2 =>
    (raisesM opt ext H σ e1).join
      (match σ.afterAssert e1 with
       | some σ' => raisesM opt ext H ((x, aevalM opt ext H σ e1) :: σ') e2
       | none => Flat.bot)
  | .letrec f x b e2 =>
    -- `f` as in `aevalM`
    let P := H.param x
    let Ps := restPres H b
    let R := H.result f
    let env (F : Bool) (E : Flat A) :=
      (x, AVal.ofFlat P) :: (f, AVal.summary ⟨P, Ps, R, F, E⟩) :: σ
    let raisesIn (E : Flat A) :=
      if b.isLam then ((aevalM opt ext H (env false E) b).sum.map Summary.raises).getD Flat.ctorV
      else raisesM opt ext H (env false E) b
    let E := if ext then
        let E₀ := raisesIn Flat.bot
        if E₀.leq Flat.bot then E₀
        else if (raisesIn E₀).leq E₀ then E₀ else Flat.ctorV
      else Flat.bot
    let fails := lastFailsOf b (aevalM opt ext H (env false E) b) (mayFailM opt ext H (env false E) b)
    let res := lastResOf b (aevalM opt ext H (env fails E) b)
    let S : Summary A := ⟨P, Ps, R, fails, E⟩
    raisesM opt ext H ((f, if opt || res.leq R then AVal.summary S else AVal.fnV) :: σ) e2
  | .letand f x b r =>
    -- the functions of the group, then the code after the group (`groupVals`)
    let σg := groupVals opt ext H σ (Expr.letand f x b r).group.1 (fun σ' =>
      let σb := (x, AVal.ofFlat (H.param x)) :: σ'
      bodyInfo ext b (aevalM opt ext H σb b) (mayFailM opt ext H σb b)
        (if ext then raisesM opt ext H σb b else Flat.bot) :: chainInfoM opt ext H σ' r) ++ σ
    raisesAfterM opt ext H σg r
  | .ite c t e =>
    let ac := aevalM opt ext H σ c
    ((raisesM opt ext H σ c).join
      (if ac.tt then ((σ.assume c true).map (raisesM opt ext H · t)).getD Flat.bot
       else Flat.bot)).join
      (if ac.ff then ((σ.assume c false).map (raisesM opt ext H · e)).getD Flat.bot
       else Flat.bot)
  | .matchList s n x xs c =>
    let vs := aevalM opt ext H σ s
    ((raisesM opt ext H σ s).join
      (if vs.mayBeNilI then raisesM opt ext H σ n else Flat.bot)).join
      (if vs.headsI.leq Flat.bot then Flat.bot
       else raisesM opt ext H ((xs, vs.tailsI) :: (x, AVal.ofFlat vs.headsI) :: σ) c)
  | .tryw a k h =>
    -- the exceptions of `h`, called on those of `a`
    let ea := raisesM opt ext H σ a
    if ea.leq Flat.bot then Flat.bot else raisesM opt ext H ((k, AVal.ofFlat ea) :: σ) h
  | .ctorCase s c x h m =>
    let vs := aevalM opt ext H σ s
    ((raisesM opt ext H σ s).join
      (if vs.mayBeCtor c then raisesM opt ext H (hitEnv σ s vs c x) h else Flat.bot)).join
      (if vs.mayBeOtherCtor c then raisesM opt ext H (σ.bind s (vs.withoutCtor c)) m
       else Flat.bot)
  | .binop _ a b | .cons a b | .get a b | .assign a b | .alloc _ a b | .setField a _ b =>
    (raisesM opt ext H σ a).join (raisesM opt ext H σ b)
  | .set a i v =>
    ((raisesM opt ext H σ a).join (raisesM opt ext H σ i)).join (raisesM opt ext H σ v)
  | .assert b | .len b | .listLen b | .ref _ b | .deref b | .ctor _ b
  | .record b | .field b _ => raisesM opt ext H σ b
  | .recordOf fs => raisesListM opt ext H σ fs


/-- The fields of `record e`, one per element of `e`, if `e` is written
    `a :: b :: ... :: []`. -/
def fieldsM [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) : Expr → Fields A
  | .nil => some []
  | .cons a b => (fieldsM opt ext H σ b).map ((aevalM opt ext H σ a).flat :: ·)
  | _ => none

-- The functions on the fields `fs` of `recordOf fs`. Each one gives what its function on
-- `Expr` gives for the list `Expr.ofList fs` (`aevalM_ofList`, ...), so the proofs of
-- `recordOf` reuse those of `nil` and `cons`.

/-- The fields of `recordOf fs`: the value of each field. -/
def fieldsOfM [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) :
    List Expr → List (Flat A)
  | [] => []
  | f :: fs => (aevalM opt ext H σ f).flat :: fieldsOfM opt ext H σ fs

/-- `aevalM` of the list `Expr.ofList fs`. -/
def listM [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) : List Expr → AVal A
  | [] => if ext then AVal.itemsOf [] else AVal.listOf Flat.bot
  | f :: fs =>
    if ext then (aevalM opt ext H σ f).consI (listM opt ext H σ fs)
    else (aevalM opt ext H σ f).cons (listM opt ext H σ fs)

/-- `mayFailM` of the list `Expr.ofList fs`: a field may fail. The check that the rest is a
    list always passes, but the proofs use it, as `mayFailM` of `cons` does. -/
def mayFailListM [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) : List Expr → Bool
  | [] => false
  | f :: fs =>
    mayFailM opt ext H σ f || mayFailListM opt ext H σ fs ||
      !(listM opt ext H σ fs).within Flat.listV

/-- `raisesM` of the list `Expr.ofList fs`: the exceptions of the fields. -/
def raisesListM [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) : List Expr → Flat A
  | [] => Flat.bot
  | f :: fs => (raisesM opt ext H σ f).join (raisesListM opt ext H σ fs)

/-- `bodyInfo` for each function of the chain `e` of a group (`Expr.group`), with the
    functions of the group bound as in `σ`. -/
def chainInfoM [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) :
    Expr → List (Flat A × Bool × Flat A)
  | .letand _ y c r =>
    let σb := (y, AVal.ofFlat (H.param y)) :: σ
    bodyInfo ext c (aevalM opt ext H σb c) (mayFailM opt ext H σb c)
      (if ext then raisesM opt ext H σb c else Flat.bot) :: chainInfoM opt ext H σ r
  | .letrec _ y c _ =>
    let σb := (y, AVal.ofFlat (H.param y)) :: σ
    [bodyInfo ext c (aevalM opt ext H σb c) (mayFailM opt ext H σb c)
      (if ext then raisesM opt ext H σb c else Flat.bot)]
  | _ => []

/-- `aevalM` on the code after a group, whose chain goes on with `r` (`Expr.group`), with
    the functions of the group bound as in `σ`. A chain that doesn't end with a `letrec`
    isn't analyzed: `top`. The frontends don't make such chains. -/
def aevalAfterM [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) : Expr → AVal A
  | .letand _ _ _ r => aevalAfterM opt ext H σ r
  | .letrec _ _ _ e2 => aevalM opt ext H σ e2
  | _ => AVal.top

/-- `mayFailM` on the code after a group, as `aevalAfterM`. -/
def mayFailAfterM [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) : Expr → Bool
  | .letand _ _ _ r => mayFailAfterM opt ext H σ r
  | .letrec _ _ _ e2 => mayFailM opt ext H σ e2
  | _ => true

/-- `raisesM` on the code after a group, as `aevalAfterM`. -/
def raisesAfterM [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) : Expr → Flat A
  | .letand _ _ _ r => raisesAfterM opt ext H σ r
  | .letrec _ _ _ e2 => raisesM opt ext H σ e2
  | _ => Flat.ctorV

end

section OfList
variable [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A)

/-- `listM fs` is `aevalM` of the list `Expr.ofList fs`. -/
theorem aevalM_ofList (fs : List Expr) :
    aevalM opt ext H σ (Expr.ofList fs) = listM opt ext H σ fs := by
  induction fs with
  | nil => simp [aevalM, listM]
  | cons f fs ih => simp [aevalM, listM, ih]

/-- `mayFailListM fs` is `mayFailM` of the list `Expr.ofList fs`. -/
theorem mayFailM_ofList (fs : List Expr) :
    mayFailM opt ext H σ (Expr.ofList fs) = mayFailListM opt ext H σ fs := by
  induction fs with
  | nil => simp [mayFailM, mayFailListM]
  | cons f fs ih => simp [mayFailM, mayFailListM, ih, aevalM_ofList]

/-- `fieldsM` knows the fields of `Expr.ofList fs`: `fieldsOfM fs`. -/
theorem fieldsM_ofList (fs : List Expr) :
    fieldsM opt ext H σ (Expr.ofList fs) = some (fieldsOfM opt ext H σ fs) := by
  induction fs with
  | nil => simp [fieldsM, fieldsOfM]
  | cons f fs ih => simp [fieldsM, fieldsOfM, ih]

/-- `raisesListM fs` is `raisesM` of the list `Expr.ofList fs`. -/
theorem raisesM_ofList (fs : List Expr) :
    raisesM opt ext H σ (Expr.ofList fs) = raisesListM opt ext H σ fs := by
  induction fs with
  | nil => simp [raisesM, raisesListM]
  | cons f fs ih => simp [raisesM, raisesListM, ih]

end OfList

/-- The abstract environment of the code after the group of `letand f x b r`: the
    functions of the group (`groupVals`), then `σ`. -/
def letandEnv [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) (f x : Var)
    (b r : Expr) : AEnv A :=
  groupVals opt ext H σ (Expr.letand f x b r).group.1 (fun σ' =>
    let σb := (x, AVal.ofFlat (H.param x)) :: σ'
    bodyInfo ext b (aevalM opt ext H σb b) (mayFailM opt ext H σb b)
      (if ext then raisesM opt ext H σb b else Flat.bot) :: chainInfoM opt ext H σ' r) ++ σ

theorem aevalM_letand [NumDomain A] {opt ext : Bool} {H : Hints A} {σ : AEnv A} {f x : Var}
    {b r : Expr} :
    aevalM opt ext H σ (.letand f x b r) = aevalAfterM opt ext H (letandEnv opt ext H σ f x b r) r := by
  rw [aevalM]
  rfl

theorem mayFailM_letand [NumDomain A] {opt ext : Bool} {H : Hints A} {σ : AEnv A} {f x : Var}
    {b r : Expr} :
    mayFailM opt ext H σ (.letand f x b r) =
      mayFailAfterM opt ext H (letandEnv opt ext H σ f x b r) r := by
  rw [mayFailM]
  rfl

/-- The checker. -/
abbrev aeval [NumDomain A] (H : Hints A) (σ : AEnv A) (e : Expr) : AVal A :=
  aevalM false false H σ e

/-- The checker for errors. -/
abbrev mayFail [NumDomain A] (H : Hints A) (σ : AEnv A) (e : Expr) : Bool :=
  mayFailM false false H σ e

/-- `aeval` with arrays, refs, exceptions and the elements of lists (unproved).
    `diva analyze` and the inference use it. -/
abbrev aevalExt [NumDomain A] (H : Hints A) (σ : AEnv A) (e : Expr) : AVal A :=
  aevalM false true H σ e

/-- The exceptions `e` may raise, with arrays, refs and exceptions analyzed (unproved). -/
abbrev raisesExt [NumDomain A] (H : Hints A) (σ : AEnv A) (e : Expr) : Flat A :=
  raisesM false true H σ e

/-- Whether `e` may fail, or raise an exception that it doesn't catch, with arrays, refs
    and exceptions analyzed (unproved). -/
def mayFailExt [NumDomain A] (H : Hints A) (σ : AEnv A) (e : Expr) : Bool :=
  mayFailM false true H σ e || !(raisesExt H σ e).leq Flat.bot

/-- The result of the last body of `b`, after the `fun`s it starts with. -/
def lastRes [NumDomain A] (H : Hints A) (σ : AEnv A) (b : Expr) : Flat A :=
  lastResOf b (aeval H σ b)

/-- Whether the last body of `b`, after the `fun`s it starts with, may fail. -/
def lastFails [NumDomain A] (H : Hints A) (σ : AEnv A) (b : Expr) : Bool :=
  lastFailsOf b (aeval H σ b) (mayFail H σ b)

/-- The value `aeval` gives `f` in `let rec f x = b in ...` (see `aevalM`). -/
def letrecVal [NumDomain A] (H : Hints A) (σ : AEnv A) (f x : Var) (b : Expr) :
    AVal A :=
  let P := H.param x
  let Ps := restPres H b
  let R := H.result f
  let env (F : Bool) := (x, AVal.ofFlat P) :: (f, AVal.summary ⟨P, Ps, R, F, Flat.bot⟩) :: σ
  let fails := lastFails H (env false) b
  let S : Summary A := ⟨P, Ps, R, fails, Flat.bot⟩
  if false || (lastRes H (env fails) b).leq R then AVal.summary S else AVal.fnV

end Diva.AbsInt
