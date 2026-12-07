import Diva.AbsInt.AVal

/-!
# Abstract evaluation

`aeval H σ e` over-approximates the values `e` can evaluate to (`AVal`), in any
`NumDomain`. Integers and booleans are tracked by value, the other kinds only by
kind; what isn't analysed yet (the store, catching exceptions) gives `top`.

A comparison `l < r` (or `≤`, `>`, `≥`) in an `if` narrows the variables it
compares in each branch, and a branch that can't be taken is skipped. `l = r`
narrows only in the branch where it holds, and `l <> r` only in the branch where
it doesn't: there, both sides keep only the values they share. In the branch where
`l ≠ r` on integers, a side that is a constant is taken out of the other side's values
(`assumeNe`). Only
variables and constants narrow, but a constant added to a side moves to the other
side: `x + 1 < 5` narrows `x` as `x < 4` does. `x + y < 5` doesn't narrow.

Functions are not iterated. The hints `H` claim each parameter's range `P` and each
recursive function's result `R`. `aeval` only checks these claims.
- `fun x -> b` gives `⟨P, [], R, fails⟩`: `b`'s result and failure, with `x ∈ P`.
- `fun x -> fun y -> b` gives `⟨P, [Q], R, fails⟩`, with `Q` for `y`.
- A call gives `R` if the argument is in `P`, else `⊤`. With more parameters, it
  gives `⟨Q, [], R, fails⟩`.
- `let rec f` keeps `R` only if the body stays in `R`, assuming `R` for the
  recursive calls.
A wrong claim gives `⊤`.

`mayFail H σ e` says whether `e` may end in an error. It is defined with `aevalM`,
because each needs the other: a `fun` needs to know whether its body may fail, and
`mayFail` needs the values of the parts of `e`. Its soundness is in
`MayFail.lean`.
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

/-- The value of a call of `af` on `aa`. `af`'s summary `S` says: for an argument
    in `S.pre`, the function returns a value in `S.res`, or, if it has more
    parameters (`S.rest`), a closure for them.

    Normally, the call uses `S` if two checks pass: `af` is certainly a function
    described by this summary, and `aa` is in `S.pre`. Otherwise it gives `top`.

    With `opt`, which only the inference uses, the checks are skipped. -/
def apply [NumDomain A] (opt : Bool) (af aa : AVal A) : AVal A :=
  match af.sum with
  | some S =>
    if opt || (!af.fn && aa.flat.leq S.pre) then
      match S.rest with
      | [] => AVal.ofFlat S.res
      -- a curried function: the closure for the next parameters
      | P :: Ps => AVal.summary ⟨P, Ps, S.res, S.fails, S.raises⟩
    else AVal.top
  | none => AVal.top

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

/-- Whether a call of `af` on `aa` may fail. It can't if `af` is only closures
    described by its summary `S`, `aa` is in `S.pre`, and either the function has
    more parameters (the call only builds a closure) or `S` says that the body
    doesn't fail. -/
def callMayFail [NumDomain A] (af aa : AVal A) : Bool :=
  match af.sum with
  | some S =>
    !(af.toFlat.leq Flat.bot && af.elems.isNone && aa.flat.leq S.pre &&
      (!S.rest.isEmpty || !S.fails))
  | none => true

/-! ## The store (untrusted, see `aevalM`) -/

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

/-! ## Constructors and exceptions (untrusted, see `aevalM`)

An ADT value `C v` is a constructor `C` applied to an argument `v`: an exception, a
variant or a tuple. The analysis describes it by `C` (`Flat.ctors`) and `v` (`Flat.args`).
The tuple `(a, b)` is `%2` applied to the list `[a; b]`, described element by element
(`Flat.items`).
-/

/-- The values `C v` that `a` may be. -/
def AVal.ctorPart [NumDomain A] (a : AVal A) : Flat A :=
  { Flat.bot with ctor := a.ctor, ctors := a.ctors, args := a.args }

/-- `a` is only values `C v`. -/
def AVal.ctorsOnly [NumDomain A] (a : AVal A) : Bool := a.flat.leq a.ctorPart

/-- `a` may be a value `c v`. -/
def AVal.mayBeCtor [NumDomain A] (a : AVal A) (c : String) : Bool := a.ctor || a.ctors.contains c

/-- `a` may be a value `C v` with another constructor `C` than `c`. -/
def AVal.mayBeOtherCtor [NumDomain A] (a : AVal A) (c : String) : Bool :=
  a.ctor || a.ctors.any (· != c)

/-- `a`, except the values `c v`. If `a` may be any value `C v` (`a.ctor`),
    the result still may be a value `c v`. -/
def AVal.withoutCtor [NumDomain A] (a : AVal A) (c : String) : AVal A :=
  AVal.ofFlat { a.flat with ctors := a.ctors.erase c, args := a.args.filter (·.1 != c) }

/-- The argument `v` of a value `c v` that `a` describes, or any value if `a` may be
    any value `C v`. -/
def ctorArg [NumDomain A] (a : AVal A) (c : String) : AVal A :=
  if a.ctor then AVal.top else AVal.ofFlat ((a.args.lookup c).getD Flat.top)

/-- The exceptions a call of `af` on `aa` may raise: those of the summary of `af`, or
    any exception if the call isn't known (`af` may be any closure, or `aa` isn't in the
    precondition). A call that only builds a closure raises none. With `opt`, the
    precondition isn't checked, as in `apply`. -/
def callRaises [NumDomain A] (opt : Bool) (af aa : AVal A) : Flat A :=
  let known := match af.sum with
    | some S =>
      if opt || aa.flat.leq S.pre then (if S.rest.isEmpty then S.raises else Flat.bot)
      else Flat.ctorV
    | none => Flat.bot
  if af.fn then known.join Flat.ctorV else known

/-- The environment of the branch `C x -> h` of `match s with C x -> h | _ -> m`, where
    `vs` describes `s`: `x` is the argument of `C`, and `s`, if it is a name, is a
    value `C v`. -/
def hitEnv [NumDomain A] (σ : AEnv A) (s : Expr) (vs : AVal A) (c : String) (x : Var) :
    AEnv A :=
  (x, ctorArg vs c) ::
    σ.bind s (AVal.ofFlat { Flat.bot with ctors := [c], args := vs.args.filter (·.1 == c) })

/-! ## Mutually recursive functions

A group `let rec f x = b and g y = c ...` is a chain of `letand` that ends with a `letrec`
(`ExprOf.group`). The analysis checks the bodies of all the functions of the group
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

/-- The abstract values of the functions of the group `fs`, defined in `σ`.
    `info σg` gives `bodyInfo` for the body of each function of `fs`, when the functions
    are bound as in `σg`.

    Each function `m` gets the summary that the hints claim (`groupClaim`), with the
    exceptions of `groupE` and the flag "may fail" of `groupF`. The result of each body
    must be in the claimed result (`groupOk`). Otherwise each function of the group is
    any closure (`fnV`). With `opt`, this isn't checked (see `aevalM`). -/
def groupVals [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) (fs : Group)
    (info : AEnv A → List (Flat A × Bool × Flat A)) : AEnv A :=
  let E := groupE ext H σ fs info
  let F := groupF H σ fs info E
  let ok := opt || groupOk H σ fs info F E
  fs.map fun m => (m.1, if ok then AVal.summary (groupClaim H F E m) else AVal.fnV)

mutual

/-- The analysis, checking the claims of `H`. The checker is `aeval` (`opt = false`).

    With `opt`, a claim is used even if it fails its check: a call gives the
    summary's result even if the argument isn't in the precondition. This isn't
    sound. Only the inference uses it, because its first guesses are always wrong:
    with checking, they would give `top`, and the next guesses would be `top`.

    With `ext`, arrays, refs, exceptions, tuples and the elements of lists are analysed
    too (`aevalExt`, and `Flat.elem`, `AVal.items`, `Flat.ctors`). This isn't
    proved yet: the proofs are about the checker, which has no `ext`. Without `ext`, a
    value read from the store is `top`, and `mayFail` says that a store operation, a
    `raise` or a `try` may fail.

    With `ext`, an exception that `e` may raise isn't counted by `mayFailM`: `raisesM`
    gives these exceptions. A summary has both: `fails` and `raises`. -/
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
    -- the body, analysed with `x` in its precondition
    let P := H.param x
    let σb := (x, AVal.ofFlat P) :: σ
    match b with
    | .lam _ _ =>
      -- a curried function: `x`, then the parameters of the inner function
      match (aevalM opt ext H σb b).sum with
      | some T => AVal.summary ⟨P, T.pre :: T.rest, T.res, T.fails, T.raises⟩
      | none => AVal.fnV   -- doesn't happen: a `fun` has a summary
    | _ =>
      AVal.summary ⟨P, [], (aevalM opt ext H σb b).flat, mayFailM opt ext H σb b,
        if ext then raisesM opt ext H σb b else Flat.bot⟩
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
    let σg := groupVals opt ext H σ (ExprOf.letand f x b r).group.1 (fun σ' =>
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
    let σg := groupVals opt ext H σ (ExprOf.letand f x b r).group.1 (fun σ' =>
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
    let σg := groupVals opt ext H σ (ExprOf.letand f x b r).group.1 (fun σ' =>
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
  | .binop _ a b | .cons a b | .get a b | .assign a b | .alloc _ a b =>
    (raisesM opt ext H σ a).join (raisesM opt ext H σ b)
  | .set a i v =>
    ((raisesM opt ext H σ a).join (raisesM opt ext H σ i)).join (raisesM opt ext H σ v)
  | .assert b | .len b | .listLen b | .ref _ b | .deref b | .ctor _ b => raisesM opt ext H σ b


/-- `bodyInfo` for each function of the chain `e` of a group (`ExprOf.group`), with the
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

/-- `aevalM` on the code after a group, whose chain goes on with `r` (`ExprOf.group`), with
    the functions of the group bound as in `σ`. A chain that doesn't end with a `letrec`
    isn't analysed: `top`. The frontends don't make such chains. -/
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

/-- The abstract environment of the code after the group of `letand f x b r`: the
    functions of the group (`groupVals`), then `σ`. -/
def letandEnv [NumDomain A] (opt ext : Bool) (H : Hints A) (σ : AEnv A) (f x : Var)
    (b r : Expr) : AEnv A :=
  groupVals opt ext H σ (ExprOf.letand f x b r).group.1 (fun σ' =>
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

/-- The analysis with arrays, refs, exceptions and the elements of lists (untrusted: not
    proved yet). `diva check` and the inference use it. -/
abbrev aevalExt [NumDomain A] (H : Hints A) (σ : AEnv A) (e : Expr) : AVal A :=
  aevalM false true H σ e

/-- The exceptions `e` may raise, with arrays, refs and exceptions analysed (untrusted:
    not proved yet). -/
abbrev raisesExt [NumDomain A] (H : Hints A) (σ : AEnv A) (e : Expr) : Flat A :=
  raisesM false true H σ e

/-- Whether `e` may fail, or raise an exception that it doesn't catch, with arrays, refs
    and exceptions analysed (untrusted: not proved yet). -/
def mayFailExt [NumDomain A] (H : Hints A) (σ : AEnv A) (e : Expr) : Bool :=
  mayFailM false true H σ e || !(raisesExt H σ e).leq Flat.bot

/-! ## Concretisation -/

/-- Every variable that `σ` knows is bound in `ρ`. -/
def AEnv.Bound (σ : AEnv A) (ρ : Env) : Prop :=
  ∀ x, (σ.lookup x).isSome = true → (ρ.lookup x).isSome = true

/-- The abstract environment that the body of a closure `fun x -> b` of the group `s` is
    checked in: `x` in the precondition `P`, and each function `m` of `s` bound to its
    summary `G m`. -/
def bodyEnv [NumDomain A] (s : Group) (G : Var × Var × Expr → Summary A) (x : Var)
    (P : Flat A) (σ : AEnv A) : AEnv A :=
  (x, AVal.ofFlat P) :: groupAEnv s G σ

/-- The body of `let rec f x = b` is checked with `f` bound to its summary. -/
theorem bodyEnv_self [NumDomain A] (f x : Var) (b : Expr) (S : Summary A) (σ : AEnv A) :
    bodyEnv [(f, x, b)] (fun _ => S) x S.pre σ =
      (x, AVal.ofFlat S.pre) :: (f, AVal.summary S) :: σ := by
  simp [bodyEnv, groupAEnv]

/-- The checks of a closure's body `b`, analysed in `σ`, against the preconditions
    `Ps` of its other parameters, the result `R` and `F` (whether it may fail).

    `b` must start with one `fun` per precondition in `Ps`. Each parameter is
    analysed in its precondition. The last body's result must be in `R`, and if
    `F` is `false`, the last body must not fail. -/
def Checked [NumDomain A] (H : Hints A) :
    AEnv A → Expr → List (Flat A) → Flat A → Bool → Prop
  | σ, b, [], R, F => (aeval H σ b).flat.sub R ∧ (F = false → mayFail H σ b = false)
  | σ, .lam y b, P :: Ps, R, F => Checked H ((y, AVal.ofFlat P) :: σ) b Ps R F
  | _, _, _ :: _, _, _ => False

/-- Each function `m = (g, y, c)` of the group `s` was checked against its summary `G m`:
    its body `c`, in the abstract environment where `y` is in the precondition of `G m`
    and each function of `s` has its summary (`bodyEnv`). -/
def GroupChecked [NumDomain A] (H : Hints A) (s : Group) (G : Var × Var × Expr → Summary A)
    (σ : AEnv A) : Prop :=
  ∀ m ∈ s, Checked H (bodyEnv s G m.2.1 (G m).pre σ) m.2.2 (G m).rest (G m).res (G m).fails

/-- The empty group, of a closure `fun x -> b`, has nothing to check. -/
theorem GroupChecked.nil [NumDomain A] {H : Hints A} {G : Var × Var × Expr → Summary A}
    {σ : AEnv A} : GroupChecked H [] G σ := by
  intro m hm
  cases hm


/-- The group of `let rec f x = b` is `f` alone: checking the group is checking `b`. -/
theorem GroupChecked.single [NumDomain A] {H : Hints A} {f x : Var} {b : Expr}
    {S : Summary A} {σ : AEnv A}
    (hchk : Checked H (bodyEnv [(f, x, b)] (fun _ => S) x S.pre σ) b S.rest S.res S.fails) :
    GroupChecked H [(f, x, b)] (fun _ => S) σ := by
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  exact hchk
/-- Concretisation: the values `a` describes.

    A closure is described by `a`'s summary `S` if its body was checked against a
    summary `S₀` that promises at least as much, in an abstract environment `σ`
    describing the closure's own. This records the checks rather than stating `Sat`
    directly: soundness can then be proved by induction on the evaluation, and `Sat`
    follows (`letrec_sat`). -/
inductive AVal.mem {A : Type} [NumDomain A] : AVal A → Value → Prop where
  -- a value described by the flags and the integers of `a`
  | flat {a : AVal A} {v : Value} : a.toFlat.mem v → AVal.mem a v
  -- a closure described by the summary `a.sum`. `G` gives the summary of each function
  -- of the closure's group `s`.
  | sum {a : AVal A} {S S₀ : Summary A} {s : Group} {x : Var} {b : Expr}
      {ρ : Env} (H : Hints A) (σ : AEnv A) (G : Var × Var × Expr → Summary A) :
      a.sum = some S →
      -- `S₀` promises at least as much as `S`: it accepts at least the same
      -- arguments, returns at most the same values, and fails only if `S` may
      S.pre.sub S₀.pre → Flat.subs S.rest S₀.rest → S₀.res.sub S.res →
      (S.fails = false → S₀.fails = false) →
      -- `σ` describes `ρ`
      (∀ y w, ρ.lookup y = some w → AVal.mem (σ.get y) w) → σ.Bound ρ →
      -- the body was checked against `S₀`, and each function of the group against its
      -- summary
      Checked H (bodyEnv s G x S₀.pre σ) b S₀.rest S₀.res S₀.fails → GroupChecked H s G σ →
      AVal.mem a (.clos s x b ρ)
  -- a list whose elements are in `a.elems`, and that is `[]` only if `a.mayNil`
  | list {a : AVal A} {e : Flat A} {v : Value} :
      a.elems = some e → e.listMem v → (v = .nil → a.mayNil = true) → AVal.mem a v

namespace AVal

variable {A : Type} [NumDomain A]

theorem mem_ofFlat {f : Flat A} {v : Value} (h : f.mem v) : (ofFlat f).mem v := .flat h

theorem mem_top (v : Value) : (top : AVal A).mem v := .flat (Flat.mem_top v)

theorem mem_bool (b : Bool) : (bools b !b : AVal A).mem (.bool b) := by
  cases b <;> exact .flat rfl

theorem mem_bools {p : Bool × Bool} {P : Prop} [Decidable P]
    (h : (P → p.1 = true) ∧ (¬ P → p.2 = true)) :
    (bools p.1 p.2 : AVal A).mem (.bool (decide P)) := .flat (Flat.mem_bools h)

theorem mem_int {a : AVal A} {n : Int} (h : a.mem (.int n)) : γ a.int n := by
  cases h with
  | flat h => exact h
  | list _ hm _ => exact hm.elim   -- not a list

theorem mem_tt {a : AVal A} (h : a.mem (.bool true)) : a.tt = true := by
  cases h with
  | flat h => exact h
  | list _ hm _ => exact hm.elim   -- not a list

theorem mem_ff {a : AVal A} (h : a.mem (.bool false)) : a.ff = true := by
  cases h with
  | flat h => exact h
  | list _ hm _ => exact hm.elim   -- not a list

theorem mem_unit {a : AVal A} (h : a.mem .unit) : a.unit = true := by
  cases h with
  | flat h => exact h
  | list _ hm _ => exact hm.elim   -- not a list

theorem mem_flat {a : AVal A} {v : Value} (h : a.mem v) : a.flat.mem v := by
  cases h with
  | flat h =>
    -- the same values, and possibly more closures
    cases v
    case bool c => cases c <;> simp_all [Flat.mem, flat]
    all_goals simp_all [Flat.mem, flat]
  | sum _ _ _ hS =>
    -- a closure of the summary: now "any closure"
    simp [Flat.mem, flat, hS]
  | list hE hm _ =>
    -- a list of `a.elems`: now "any list"
    cases v
    case nil | cons => simp [Flat.mem, flat, hE]
    all_goals exact hm.elim

/-- A list described by `a.elems` is described by an `AVal` whose `elems` and
    `mayNil` are those of `join a b`. -/
theorem mem_elems_l {a b : AVal A} {t : Flat A} {s : Option (Summary A)} {e : Flat A}
    {v : Value} (he : a.elems = some e) (hm : e.listMem v) (hn : v = .nil → a.mayNil = true) :
    ({ toFlat := t, sum := s, elems := Option.merge Flat.join a.elems b.elems,
       mayNil := (a.elems.isSome && a.mayNil) || (b.elems.isSome && b.mayNil) } : AVal A).mem v := by
  rw [he]
  -- `[]` only if `a.mayNil`
  cases b.elems with
  | none => exact .list rfl hm (fun hv => by simp [hn hv])
  | some e' =>
    exact .list rfl (Flat.listMem_mono (fun w hw => Flat.mem_join_l hw) v hm)
      (fun hv => by simp [hn hv])

/-- A list described by `b.elems` is described by an `AVal` whose `elems` and
    `mayNil` are those of `join a b`. -/
theorem mem_elems_r {a b : AVal A} {t : Flat A} {s : Option (Summary A)} {e : Flat A}
    {v : Value} (he : b.elems = some e) (hm : e.listMem v) (hn : v = .nil → b.mayNil = true) :
    ({ toFlat := t, sum := s, elems := Option.merge Flat.join a.elems b.elems,
       mayNil := (a.elems.isSome && a.mayNil) || (b.elems.isSome && b.mayNil) } : AVal A).mem v := by
  rw [he]
  -- `[]` only if `b.mayNil`
  cases a.elems with
  | none => exact .list rfl hm (fun hv => by simp [hn hv])
  | some e' =>
    exact .list rfl (Flat.listMem_mono (fun w hw => Flat.mem_join_r hw) v hm)
      (fun hv => by simp [hn hv])

theorem mem_join_l {a b : AVal A} {v : Value} (h : a.mem v) : (a.join b).mem v := by
  dsimp only [join, join.joinSum]
  split
  next S T hS hT =>
    split
    next hpre =>
      cases h with
      | flat h => exact .flat (Flat.mem_join_l h)
      | list hE hm hn => exact mem_elems_l hE hm hn
      | sum H σ G hS' hP hPs hR hF hd hB hchk hgrp =>
        -- The closure is described by `a`'s summary `S`. We show that it is also
        -- described by the joined summary
        -- `⟨S.pre, S.rest, S.res ⊔ T.res, S.fails || T.fails⟩`.
        rw [hS] at hS'
        cases hS'
        -- Same preconditions. A result in `S.res` is also in `S.res ⊔ T.res`.
        refine .sum H σ G rfl hP hPs (fun w hw => Flat.mem_join_l (hR w hw)) ?_ hd hB hchk hgrp
        -- If `S.fails || T.fails` is `false`, then `S.fails` is `false`.
        intro h
        simp only [Bool.or_eq_false_iff] at h
        exact hF h.1
    next => exact .flat (Flat.mem_join_l (mem_flat h))
  next S hS hT =>
    cases h with
    | flat h => exact .flat (Flat.mem_join_l h)
    | list hE hm hn => exact mem_elems_l hE hm hn
    | sum H σ G hS' hP hPs hR hF hd hB hchk hgrp =>
      -- the summary is kept
      rw [hS] at hS'
      exact .sum H σ G hS' hP hPs hR hF hd hB hchk hgrp
  next _ _ hS =>
    cases h with
    | flat h => exact .flat (Flat.mem_join_l h)
    | list hE hm hn => exact mem_elems_l hE hm hn
    | sum _ _ _ hS' =>
      -- `a` has no summary
      rw [hS] at hS'
      cases hS'

theorem mem_join_r {a b : AVal A} {v : Value} (h : b.mem v) : (a.join b).mem v := by
  dsimp only [join, join.joinSum]
  split
  next S T hS hT =>
    split
    next hpre =>
      simp only [Bool.and_eq_true] at hpre
      cases h with
      | flat h => exact .flat (Flat.mem_join_r h)
      | list hE hm hn => exact mem_elems_r hE hm hn
      | sum H σ G hT' hP hPs hR hF hd hB hchk hgrp =>
        -- The closure is described by `b`'s summary `T`. We show that it is also
        -- described by the joined summary
        -- `⟨S.pre, S.rest, S.res ⊔ T.res, S.fails || T.fails⟩`.
        rw [hT] at hT'
        cases hT'
        -- `S`'s preconditions are equal to `T`'s (checked by `join`). A result in
        -- `T.res` is also in `S.res ⊔ T.res`.
        have hP' : S.pre.sub _ := fun w hw => hP w (Flat.mem_leq hw hpre.1.1.1)
        have hPs' := Flat.subs_of_leqs _ _ _ hpre.1.2 hPs
        refine .sum H σ G rfl hP' hPs' (fun w hw => Flat.mem_join_r (hR w hw)) ?_ hd hB hchk hgrp
        -- If `S.fails || T.fails` is `false`, then `T.fails` is `false`.
        intro h
        simp only [Bool.or_eq_false_iff] at h
        exact hF h.2
    next => exact .flat (Flat.mem_join_r (mem_flat h))
  next S hS hT =>
    cases h with
    | flat h => exact .flat (Flat.mem_join_r h)
    | list hE hm hn => exact mem_elems_r hE hm hn
    | sum _ _ _ hT' =>
      -- `b` has no summary
      rw [hT] at hT'
      cases hT'
  next =>
    cases h with
    | flat h => exact .flat (Flat.mem_join_r h)
    | list hE hm hn => exact mem_elems_r hE hm hn
    | sum H σ G hT' hP hPs hR hF hd hB hchk hgrp =>
      -- the summary is kept
      exact .sum H σ G hT' hP hPs hR hF hd hB hchk hgrp

/-! ### Lists -/

/-- `cons` describes `vh :: vt`. -/
theorem mem_cons {h t : AVal A} {vh vt : Value} (hh : h.mem vh) (ht : t.mem vt)
    (hl : vt.isList = true) : (h.cons t).mem (.cons vh vt) := by
  unfold cons
  split
  case isTrue =>
    exact .flat rfl
  case isFalse hnl =>
    cases ht
    case flat ht =>
      -- `vt` is a list, so `t` may be any list: excluded by the `if`
      cases vt
      case nil | cons => exact absurd ht hnl
      all_goals simp [Value.isList] at hl
    case sum =>
      -- `vt` is a closure, not a list
      simp [Value.isList] at hl
    case list hE hm hn =>
      -- the elements of `t`, joined with `h`
      rw [hE]
      refine AVal.mem.list rfl ?_ ?_
      · -- `listMem` of `vh :: vt`: `vh` and the elements of `vt` are in the join
        unfold Flat.listMem
        constructor
        · -- `vh` is in `h`, so in the join
          exact Flat.mem_join_r (mem_flat hh)
        · -- the elements of `vt` are in `e`, so in the join
          exact Flat.listMem_mono (fun w hw => Flat.mem_join_l hw) vt hm
      · -- `vh :: vt` is not `[]`
        intro hv
        cases hv

/-- `heads` describes the first element of a list. -/
theorem mem_heads {a : AVal A} {vh vt : Value} (h : a.mem (.cons vh vt)) :
    a.heads.mem vh := by
  unfold heads
  split
  case isTrue => exact Flat.mem_top vh
  case isFalse hnl =>
    cases h
    case flat h => exact absurd h hnl   -- `a` may be any list: excluded by the `if`
    case list hE hm hn =>
      -- the elements of `a`
      rw [hE]
      exact hm.1

/-- `tails` describes the tail of a list. -/
theorem mem_tails {a : AVal A} {vh vt : Value} (h : a.mem (.cons vh vt)) :
    a.tails.mem vt := by
  unfold tails
  split
  case isTrue => exact mem_top vt
  case isFalse hnl =>
    cases h
    case flat h => exact absurd h hnl   -- `a` may be any list: excluded by the `if`
    case list hE hm hn =>
      -- a list of the elements of `a`
      rw [hE]
      exact .list rfl hm.2 (fun _ => rfl)

/-- If `a` describes `[]`, `a` may be `[]`. -/
theorem mayBeNil_of_mem {a : AVal A} (h : a.mem .nil) : a.mayBeNil = true := by
  cases h
  case flat h =>
    -- `a` may be any list
    have hl : a.list = true := h
    simp [mayBeNil, hl]
  case list hE _ hn => simp [mayBeNil, hE, hn rfl]

/-- If `a` describes a list `vh :: vt`, the first elements of `a` are not `⊥`. -/
theorem heads_not_bot {a : AVal A} {vh vt : Value} (h : a.mem (.cons vh vt)) :
    a.heads.leq Flat.bot = false := by
  cases hb : a.heads.leq Flat.bot
  case false => rfl
  case true => exact absurd (Flat.mem_leq (mem_heads h) hb) Flat.not_mem_bot

end AVal

/-! ## Soundness -/

/-- `σ` describes the values of `ρ`. -/
def AEnv.Describes [NumDomain A] (σ : AEnv A) (ρ : Env) : Prop :=
  ∀ x v, ρ.lookup x = some v → (σ.get x).mem v

theorem within_mem [NumDomain A] {a : AVal A} {k : Flat A} {v : Value}
    (hw : a.within k = true) (h : a.mem v) : k.mem v :=
  Flat.mem_leq (AVal.mem_flat h) hw

theorem int_of_within [NumDomain A] {a : AVal A} {v : Value} (hw : a.within Flat.ints = true)
    (h : a.mem v) : ∃ n, v = .int n := by
  have hm := within_mem hw h
  cases v
  case int n => exact ⟨n, rfl⟩
  case bool b => cases b <;> simp [Flat.mem, Flat.ints, Flat.ofInt, Flat.bot] at hm
  all_goals simp [Flat.mem, Flat.ints, Flat.ofInt, Flat.bot] at hm

namespace AEnv

variable [NumDomain A] {σ : AEnv A} {ρ : Env}

/-- If `σ` describes `ρ`, adding `x ↦ a` to `σ` and `x ↦ v` to `ρ` keeps it so,
    provided `a` describes `v`. -/
theorem Describes.cons {x : Var} {a : AVal A} {v : Value} (hσ : σ.Describes ρ)
    (hv : a.mem v) : AEnv.Describes ((x, a) :: σ) ((x, v) :: ρ) := by
  unfold AEnv.Describes
  intro y w hy
  by_cases hxy : x = y
  · subst hxy
    simp [List.lookup] at hy
    subst hy
    simpa [get, List.lookup] using hv
  · have hyx : (y == x) = false := by simp; exact Ne.symm hxy
    simp [List.lookup, hyx] at hy
    simpa [get, List.lookup, hyx] using hσ y w hy

omit [NumDomain A] in
theorem Bound.cons {x : Var} {a : AVal A} {v : Value} (hb : σ.Bound ρ) :
    AEnv.Bound ((x, a) :: σ) ((x, v) :: ρ) := by
  intro y hy
  by_cases hxy : y = x
  · subst hxy
    simp [List.lookup]
  · have hne : (y == x) = false := by simpa using hxy
    simp only [List.lookup, hne] at hy ⊢
    exact hb y hy

omit [NumDomain A] in
/-- A variable that isn't bound is unknown to `σ`. -/
theorem Bound.none {x : Var} (hb : σ.Bound ρ) (hx : ρ.lookup x = none) :
    (σ.lookup x).isNone = true := by
  cases hs : σ.lookup x
  · rfl
  · have h := hb x (by simp [hs])
    simp [hx] at h

/-- The functions `ms` of a group `s`, bound to the abstract values `val m` and to their
    closures, keep `σ` bound in `ρ`. -/
theorem Bound.group {s : Group} {val : Var × Var × Expr → AVal A} (hb : σ.Bound ρ) :
    ∀ ms : Group,
      AEnv.Bound (ms.map (fun m => (m.1, val m)) ++ σ)
        (ms.map (fun (g, y, c) => (g, .clos s y c ρ)) ++ ρ)
  | [] => hb
  | (_, _, _) :: ms => (Bound.group hb ms).cons

/-- A closure's body is checked in an abstract environment that knows only
    variables bound in its call environment. -/
theorem Bound.body {s : Group} {G : Var × Var × Expr → Summary A} {x : Var} {b : Expr}
    {P : Flat A} {va : Value} (hb : σ.Bound ρ) :
    (bodyEnv s G x P σ).Bound (callEnv s x b ρ va) :=
  (Bound.group hb s).cons

/-- The functions `ms` of a group `s`, bound to the abstract values `val m` and to their
    closures, keep `σ` describing `ρ`, if `val m` describes the closure of each `m`. -/
theorem Describes.group {s : Group} {val : Var × Var × Expr → AVal A} (hσ : σ.Describes ρ) :
    ∀ ms : Group, (∀ m ∈ ms, (val m).mem (.clos s m.2.1 m.2.2 ρ)) →
      AEnv.Describes (ms.map (fun m => (m.1, val m)) ++ σ)
        (ms.map (fun (g, y, c) => (g, .clos s y c ρ)) ++ ρ)
  | [], _ => hσ
  | (g, y, c) :: ms, hm =>
    have hrest : ∀ m ∈ ms, (val m).mem (.clos s m.2.1 m.2.2 ρ) :=
      fun m hm' => hm m (List.mem_cons_of_mem _ hm')
    (Describes.group hσ ms hrest).cons (hm (g, y, c) (by simp))

/-- A closure's body is checked in an abstract environment that describes its call
    environment, if the argument meets the precondition `P`. -/
theorem Describes.body {H : Hints A} {s : Group} {G : Var × Var × Expr → Summary A}
    {x : Var} {b : Expr} {P : Flat A} {va : Value} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (hgrp : GroupChecked H s G σ) (hv : P.mem va) :
    (bodyEnv s G x P σ).Describes (callEnv s x b ρ va) := by
  -- each function of the group is described by its summary, by the checks of the group
  have hm : ∀ m ∈ s, (AVal.summary (G m)).mem (.clos s m.2.1 m.2.2 ρ) := fun m hm =>
    .sum H σ G rfl (Flat.sub_refl _) (Flat.subs_refl _) (Flat.sub_refl _) id hσ hB (hgrp m hm)
      hgrp
  exact (Describes.group hσ s hm).cons (.flat hv)

omit [NumDomain A] in
theorem bind_bound {e : Expr} {a : AVal A} (hb : σ.Bound ρ) : (σ.bind e a).Bound ρ := by
  cases e
  case var x =>
    by_cases hk : (σ.lookup x).isSome
    · -- `x` was already known
      simp only [bind, hk, ↓reduceIte]
      intro y hy
      by_cases hxy : y = x
      · subst hxy
        exact hb y hk
      · have hne : (y == x) = false := by simpa using hxy
        simp only [List.lookup, hne] at hy
        exact hb y hy
    · simp only [bind, hk]
      exact hb
  all_goals exact hb

theorem narrowLt_bound {σ' : AEnv A} {l r : Expr} (hb : σ.Bound ρ)
    (h : σ.narrowLt l r = some σ') : σ'.Bound ρ := by
  unfold narrowLt at h
  split at h
  · cases h
    exact bind_bound (bind_bound hb)
  · cases h

theorem refineLt_bound {σ' : AEnv A} {l r : Expr} (hb : σ.Bound ρ)
    (h : σ.refineLt l r = some σ') : σ'.Bound ρ :=
  narrowLt_bound hb h

theorem narrowLe_bound {σ' : AEnv A} {l r : Expr} (hb : σ.Bound ρ)
    (h : σ.narrowLe l r = some σ') : σ'.Bound ρ := by
  unfold narrowLe at h
  split at h
  · cases h
    exact bind_bound (bind_bound hb)
  · cases h

theorem refineLe_bound {σ' : AEnv A} {l r : Expr} (hb : σ.Bound ρ)
    (h : σ.refineLe l r = some σ') : σ'.Bound ρ :=
  narrowLe_bound hb h

theorem refineEq_bound {σ' : AEnv A} {l r : Expr} (hb : σ.Bound ρ)
    (h : σ.refineEq l r = some σ') : σ'.Bound ρ := by
  unfold refineEq at h
  cases h
  exact bind_bound (bind_bound hb)

theorem narrowNe_bound {σ' : AEnv A} {l r : Expr} (hb : σ.Bound ρ)
    (h : σ.narrowNe l r = some σ') : σ'.Bound ρ := by
  unfold narrowNe at h
  split at h
  next =>
    split at h
    next =>
      cases h
      exact bind_bound (bind_bound hb)
    next => cases h
  next =>
    cases h
    exact hb

/-- Narrowing doesn't add variables. -/
theorem assume_bound {σ' : AEnv A} {c : Expr} {b : Bool} (hb : σ.Bound ρ)
    (h : σ.assume c b = some σ') : σ'.Bound ρ := by
  induction c generalizing σ σ' b
  case binop op l r _ _ =>
    cases op <;> cases b <;> simp only [assume] at h
    case lt.true  => exact refineLt_bound hb h
    case lt.false => exact refineLe_bound hb h
    case le.true  => exact refineLe_bound hb h
    case le.false => exact refineLt_bound hb h
    case gt.true  => exact refineLt_bound hb h
    case gt.false => exact refineLe_bound hb h
    case ge.true  => exact refineLe_bound hb h
    case ge.false => exact refineLt_bound hb h
    case eq.true  => exact refineEq_bound hb h
    case ne.false => exact refineEq_bound hb h
    case eq.false => exact narrowNe_bound hb h
    case ne.true  => exact narrowNe_bound hb h
    -- the other conditions don't narrow
    all_goals
      cases h
      exact hb
  -- `a && b` true, or `a || b` false: narrowed by `a`, then by the other side
  case ite a t e iha iht ihe =>
    cases b
    case true =>
      by_cases he : e = .bool false
      · simp only [assume, he, ↓reduceIte, Option.bind_eq_some_iff] at h
        obtain ⟨σ1, h1, h2⟩ := h
        exact iht (iha hb h1) h2
      · simp only [assume, he, ↓reduceIte] at h
        cases h
        exact hb
    case false =>
      by_cases ht : t = .bool true
      · simp only [assume, ht, ↓reduceIte, Option.bind_eq_some_iff] at h
        obtain ⟨σ1, h1, h2⟩ := h
        exact ihe (iha hb h1) h2
      · simp only [assume, ht, ↓reduceIte] at h
        cases h
        exact hb
  all_goals
    simp only [assume] at h
    cases h
    exact hb

theorem atom_sound {e : Expr} {μ μ' : Store} {v : Value} (hσ : σ.Describes ρ)
    (h : Eval ρ μ e (.ok v) μ') : (σ.atom e).mem v := by
  cases e
  case var x => cases h with | var hx => exact hσ x v hx
  case int => cases h; exact .flat (const_sound _)
  all_goals exact AVal.mem_top _

/-- Recording `a` for `e` keeps the description, if `a` describes `e`'s value. -/
theorem bind_sound {e : Expr} {a : AVal A} {μ μ' : Store} {v : Value} (hσ : σ.Describes ρ)
    (h : Eval ρ μ e (.ok v) μ') (ha : a.mem v) : (σ.bind e a).Describes ρ := by
  cases e
  case var x =>
    cases h with
    | var hx =>
      by_cases hk : (σ.lookup x).isSome
      · -- `x` is recorded with `a`
        simp only [bind, hk, ↓reduceIte]
        intro y w hy
        by_cases hxy : x = y
        · subst hxy
          rw [hx] at hy; cases hy
          simpa [get, List.lookup] using ha
        · have hyx : (y == x) = false := by simp; exact Ne.symm hxy
          simpa [get, List.lookup, hyx] using hσ y w hy
      · -- `σ` doesn't know `x`: nothing changes
        simp only [bind, hk]
        exact hσ
  all_goals exact hσ

/-- If `x = y` holds, `x` and `y` are the same value, and `eqMeet` describes it. -/
theorem eqMeet_sound {a b : AVal A} {va vb : Value} (ha : a.mem va) (hb : b.mem vb)
    (h : BinOp.eq.denote va vb = .ok (.bool true)) : va = vb ∧ (eqMeet a b).mem va := by
  cases va <;> cases vb <;> simp only [BinOp.denote] at h
  case int.int x y =>
    have hxy : x = y := by simpa using h
    subst hxy
    exact ⟨rfl, .flat (meet_sound (AVal.mem_int ha) (AVal.mem_int hb))⟩
  case bool.bool x y =>
    have hxy : x = y := by simpa using h
    subst hxy
    cases x
    · exact ⟨rfl, .flat (by simp [eqMeet, AVal.ofFlat, Flat.mem, AVal.mem_ff ha, AVal.mem_ff hb])⟩
    · exact ⟨rfl, .flat (by simp [eqMeet, AVal.ofFlat, Flat.mem, AVal.mem_tt ha, AVal.mem_tt hb])⟩
  case unit.unit =>
    exact ⟨rfl, .flat (by simp [eqMeet, AVal.ofFlat, Flat.mem, AVal.mem_unit ha, AVal.mem_unit hb])⟩
  all_goals cases h

theorem refineEq_sound {l r : Expr} {μ₁ μ₂ μ₃ μ₄ : Store} {va vb : Value}
    (hσ : σ.Describes ρ) (hl : Eval ρ μ₁ l (.ok va) μ₂) (hr : Eval ρ μ₃ r (.ok vb) μ₄)
    (h : BinOp.eq.denote va vb = .ok (.bool true)) :
    ∃ σ', σ.refineEq l r = some σ' ∧ σ'.Describes ρ := by
  -- both sides are the same value, which `eqMeet` describes
  obtain ⟨rfl, hm⟩ := eqMeet_sound (atom_sound hσ hl) (atom_sound hσ hr) h
  exact ⟨_, rfl, bind_sound (bind_sound hσ hr hm) hl hm⟩

theorem narrowLt_sound {l r : Expr} {μ₁ μ₂ μ₃ μ₄ : Store} {n m : Int}
    (hσ : σ.Describes ρ) (hl : Eval ρ μ₁ l (.ok (.int n)) μ₂)
    (hr : Eval ρ μ₃ r (.ok (.int m)) μ₄) (h : n < m) :
    ∃ σ', σ.narrowLt l r = some σ' ∧ σ'.Describes ρ := by
  have ha : γ (σ.atom l).int n := AVal.mem_int (atom_sound hσ hl)
  have hb : γ (σ.atom r).int m := AVal.mem_int (atom_sound hσ hr)
  -- `l < r` is possible, so `narrowLt` narrows instead of giving `none`
  have hmay := (cmpLt_sound ha hb).1 h
  unfold narrowLt
  rw [ite_eq_left hmay]
  -- the narrowed values still describe `l` and `r`
  have hp := assumeLt_sound ha hb h
  exact ⟨_, rfl, bind_sound (bind_sound hσ hr (.flat hp.2)) hl (.flat hp.1)⟩

theorem narrowNe_sound {l r : Expr} {μ₁ μ₂ μ₃ μ₄ : Store} {va vb : Value}
    (hσ : σ.Describes ρ) (hl : Eval ρ μ₁ l (.ok va) μ₂) (hr : Eval ρ μ₃ r (.ok vb) μ₄)
    (h : BinOp.eq.denote va vb = .ok (.bool false)) :
    ∃ σ', σ.narrowNe l r = some σ' ∧ σ'.Describes ρ := by
  unfold narrowNe
  split
  next hw =>
    simp only [Bool.and_eq_true] at hw
    -- both sides are integers, and they differ
    obtain ⟨n, rfl⟩ := int_of_within hw.1 (atom_sound hσ hl)
    obtain ⟨m, rfl⟩ := int_of_within hw.2 (atom_sound hσ hr)
    have hne : n ≠ m := by simpa [BinOp.denote] using h
    have ha : γ (σ.atom l).int n := AVal.mem_int (atom_sound hσ hl)
    have hb : γ (σ.atom r).int m := AVal.mem_int (atom_sound hσ hr)
    -- `l ≠ r` is possible, so `narrowNe` narrows instead of giving `none`
    have hmay := (cmpEq_sound ha hb).2 hne
    rw [ite_eq_left hmay]
    -- the narrowed values still describe `l` and `r`
    have hp := assumeNe_sound ha hb hne
    exact ⟨_, rfl, bind_sound (bind_sound hσ hr (.flat hp.2)) hl (.flat hp.1)⟩
  next => exact ⟨σ, rfl, hσ⟩

theorem narrowLe_sound {l r : Expr} {μ₁ μ₂ μ₃ μ₄ : Store} {n m : Int}
    (hσ : σ.Describes ρ) (hl : Eval ρ μ₁ l (.ok (.int n)) μ₂)
    (hr : Eval ρ μ₃ r (.ok (.int m)) μ₄) (h : n ≤ m) :
    ∃ σ', σ.narrowLe l r = some σ' ∧ σ'.Describes ρ := by
  have ha : γ (σ.atom l).int n := AVal.mem_int (atom_sound hσ hl)
  have hb : γ (σ.atom r).int m := AVal.mem_int (atom_sound hσ hr)
  -- `l ≤ r` is possible, so `narrowLe` narrows instead of giving `none`
  have hmay := (cmpLe_sound ha hb).1 h
  unfold narrowLe
  rw [ite_eq_left hmay]
  -- the narrowed values still describe `l` and `r`
  have hp := assumeLe_sound ha hb h
  exact ⟨_, rfl, bind_sound (bind_sound hσ hr (.flat hp.2)) hl (.flat hp.1)⟩

omit [NumDomain A] in
/-- The parts of a `binop` that gives a value: its two operands and their values. -/
theorem binop_ok {op : BinOp} {a b : Expr} {μ μ' : Store} {v : Value}
    (h : Eval ρ μ (.binop op a b) (.ok v) μ') :
    ∃ va vb μ₁ μ₂ μ₃, Eval ρ μ a (.ok va) μ₁ ∧ Eval ρ μ₂ b (.ok vb) μ₃ ∧
      op.denote va vb = .ok v := by
  generalize hres : Outcome.ok v = res at h
  cases h with
  | binop ha hb => exact ⟨_, _, _, _, _, ha, hb, rfl⟩
  | _ => cases hres

omit [NumDomain A] in
/-- A constant expression evaluates to the value that `intConst` gives. -/
theorem intConst_eval {e : Expr} {k : Int} {μ μ' : Store} {v : Value}
    (hk : intConst e = some k) (h : Eval ρ μ e (.ok v) μ') : v = .int k := by
  induction e generalizing k v μ μ'
  case int n =>
    cases h
    simp only [intConst, Option.some.injEq] at hk
    rw [hk]
  case binop op a b iha ihb =>
    obtain ⟨va, vb, _, _, _, ha, hb, hd⟩ := binop_ok h
    cases op
    case add =>
      simp only [intConst] at hk
      split at hk
      next x y hx hy =>
        cases hk
        cases iha hx ha
        cases ihb hy hb
        simp only [BinOp.denote, Outcome.ok.injEq] at hd
        exact hd.symm
      next => cases hk
    case sub =>
      simp only [intConst] at hk
      split at hk
      next x y hx hy =>
        cases hk
        cases iha hx ha
        cases ihb hy hb
        simp only [BinOp.denote, Outcome.ok.injEq] at hd
        exact hd.symm
      next => cases hk
    all_goals simp [intConst] at hk
  all_goals simp [intConst] at hk

omit [NumDomain A] in
/-- If `e` gives `n`, the expression of `withOffset e` gives `n` minus the offset. -/
theorem withOffset_eval {e : Expr} {n : Int} {μ μ' : Store}
    (h : Eval ρ μ e (.ok (.int n)) μ') :
    ∃ μ₁ μ₂, Eval ρ μ₁ (withOffset e).1 (.ok (.int (n - (withOffset e).2))) μ₂ := by
  unfold withOffset
  split
  next k hk =>
    cases intConst_eval hk h
    exact ⟨μ, μ, by simpa using Eval.int⟩
  next a b _ =>
    obtain ⟨va, vb, _, _, _, ha, hb, hd⟩ := binop_ok h
    split
    next k hk =>
      cases intConst_eval hk hb
      cases va <;> simp [BinOp.denote] at hd
      case int x =>
        have hx : n - k = x := by omega
        rw [hx]
        exact ⟨_, _, ha⟩
    next k _ hk =>
      cases intConst_eval hk ha
      cases vb <;> simp [BinOp.denote] at hd
      case int y =>
        have hy : n - k = y := by omega
        rw [hy]
        exact ⟨_, _, hb⟩
    next => exact ⟨_, _, by simpa using h⟩
  next a b _ =>
    obtain ⟨va, vb, _, _, _, ha, hb, hd⟩ := binop_ok h
    split
    next k hk =>
      cases intConst_eval hk hb
      cases va <;> simp [BinOp.denote] at hd
      case int x =>
        have hx : n - -k = x := by omega
        rw [hx]
        exact ⟨_, _, ha⟩
    next => exact ⟨_, _, by simpa using h⟩
  next => exact ⟨_, _, by simpa using h⟩

omit [NumDomain A] in
/-- The sides of `cmpSides l r` give values whose difference is the difference of the values
    of `l` and `r`. -/
theorem cmpSides_eval {l r : Expr} {μ₁ μ₂ μ₃ μ₄ : Store} {n m : Int}
    (hl : Eval ρ μ₁ l (.ok (.int n)) μ₂) (hr : Eval ρ μ₃ r (.ok (.int m)) μ₄) :
    ∃ n' m' μa μb μc μd, Eval ρ μa (cmpSides l r).1 (.ok (.int n')) μb ∧
      Eval ρ μc (cmpSides l r).2 (.ok (.int m')) μd ∧ n' - m' = n - m := by
  obtain ⟨_, _, hx⟩ := withOffset_eval hl
  obtain ⟨_, _, hy⟩ := withOffset_eval hr
  unfold cmpSides
  dsimp only
  split
  next k hk =>
    rw [hk] at hx
    cases hx
    exact ⟨_, _, μ₁, μ₁, _, _, Eval.int, hy, by omega⟩
  next k hk _ =>
    rw [hk] at hy
    cases hy
    exact ⟨_, _, _, _, μ₁, μ₁, hx, Eval.int, by omega⟩
  next => exact ⟨_, _, _, _, _, _, hl, hr, rfl⟩

theorem refineLt_sound {l r : Expr} {μ₁ μ₂ μ₃ μ₄ : Store} {n m : Int}
    (hσ : σ.Describes ρ) (hl : Eval ρ μ₁ l (.ok (.int n)) μ₂)
    (hr : Eval ρ μ₃ r (.ok (.int m)) μ₄) (h : n < m) :
    ∃ σ', σ.refineLt l r = some σ' ∧ σ'.Describes ρ := by
  obtain ⟨_, _, _, _, _, _, hl', hr', hd⟩ := cmpSides_eval hl hr
  exact narrowLt_sound hσ hl' hr' (by omega)

theorem refineLe_sound {l r : Expr} {μ₁ μ₂ μ₃ μ₄ : Store} {n m : Int}
    (hσ : σ.Describes ρ) (hl : Eval ρ μ₁ l (.ok (.int n)) μ₂)
    (hr : Eval ρ μ₃ r (.ok (.int m)) μ₄) (h : n ≤ m) :
    ∃ σ', σ.refineLe l r = some σ' ∧ σ'.Describes ρ := by
  obtain ⟨_, _, _, _, _, _, hl', hr', hd⟩ := cmpSides_eval hl hr
  exact narrowLe_sound hσ hl' hr' (by omega)

end AEnv

/-- Every operator but `=` and `<>` needs two integers. -/
theorem denote_ints {op : BinOp} {va vb v : Value} (hop : op ≠ .eq ∧ op ≠ .ne)
    (h : op.denote va vb = .ok v) : ∃ x y, va = .int x ∧ vb = .int y := by
  cases va <;> cases vb
  case int.int x y => exact ⟨x, y, rfl, rfl⟩
  all_goals cases op <;> simp_all [BinOp.denote]

/-- `=` gives a boolean. -/
theorem denote_eq_bool {va vb v : Value} (h : BinOp.eq.denote va vb = .ok v) :
    ∃ r, v = .bool r := by
  cases va <;> cases vb <;> simp only [BinOp.denote] at h
  case int.int => cases h; exact ⟨_, rfl⟩
  case bool.bool => cases h; exact ⟨_, rfl⟩
  case unit.unit => cases h; exact ⟨_, rfl⟩
  all_goals cases h

/-- `<>` gives a boolean, the opposite of what `=` gives. -/
theorem denote_ne {va vb v : Value} (h : BinOp.ne.denote va vb = .ok v) :
    ∃ r, v = .bool r ∧ BinOp.eq.denote va vb = .ok (.bool !r) := by
  cases va <;> cases vb <;> simp only [BinOp.denote] at h
  case int.int => cases h; exact ⟨_, rfl, by simp [BinOp.denote, bne]⟩
  case bool.bool => cases h; exact ⟨_, rfl, by simp [BinOp.denote, bne]⟩
  case unit.unit => cases h; exact ⟨_, rfl, rfl⟩
  all_goals cases h

theorem eqCmp_sound [NumDomain A] {a b : AVal A} {va vb : Value} {r : Bool}
    (ha : a.mem va) (hb : b.mem vb) (h : BinOp.eq.denote va vb = .ok (.bool r)) :
    (r = true → (eqCmp a b).1 = true) ∧ (r = false → (eqCmp a b).2 = true) := by
  cases va <;> cases vb <;> simp only [BinOp.denote] at h
  case int.int x y =>
    cases h
    have hi := cmpEq_sound (AVal.mem_int ha) (AVal.mem_int hb)
    constructor
    · intro hr
      simp [eqCmp, hi.1 (by simpa using hr)]
    · intro hr
      simp [eqCmp, hi.2 (by simpa using hr)]
  case bool.bool x y =>
    cases h
    cases x <;> cases y
    case true.true => simp [eqCmp, AVal.mem_tt ha, AVal.mem_tt hb]
    case true.false => simp [eqCmp, AVal.mem_tt ha, AVal.mem_ff hb]
    case false.true => simp [eqCmp, AVal.mem_ff ha, AVal.mem_tt hb]
    case false.false => simp [eqCmp, AVal.mem_ff ha, AVal.mem_ff hb]
  case unit.unit =>
    cases h
    simp [eqCmp, AVal.mem_unit ha, AVal.mem_unit hb]
  all_goals cases h

theorem mem_ofCmp [NumDomain A] {p : Bool × Bool} {r : Bool}
    (h : (r = true → p.1 = true) ∧ (r = false → p.2 = true)) :
    (ofCmp p : AVal A).mem (.bool r) := by
  cases r
  · exact .flat (h.2 rfl)
  · exact .flat (h.1 rfl)

theorem abinop_sound [NumDomain A] {op : BinOp} {a b : AVal A} {va vb v : Value}
    (ha : a.mem va) (hb : b.mem vb) (h : op.denote va vb = .ok v) :
    (abinop op a b).mem v := by
  cases op
  case eq =>
    obtain ⟨r, rfl⟩ := denote_eq_bool h
    exact mem_ofCmp (eqCmp_sound ha hb h)
  case ne =>
    obtain ⟨r, rfl, he⟩ := denote_ne h
    -- `<>` is `true` exactly when `=` is `false`
    have hc := eqCmp_sound ha hb he
    exact mem_ofCmp ⟨fun hr => hc.2 (by simp [hr]), fun hr => hc.1 (by simp [hr])⟩
  all_goals
    obtain ⟨x, y, rfl, rfl⟩ := denote_ints (by simp) h
    replace ha := AVal.mem_int ha
    replace hb := AVal.mem_int hb
    simp only [BinOp.denote] at h
  case add => cases h; exact .flat (add_sound ha hb)
  case sub => cases h; exact .flat (sub_sound ha hb)
  case mul => cases h; exact .flat (mul_sound ha hb)
  case div =>
    split at h
    next => cases h   -- division by zero: an error
    next hy => cases h; exact .flat (div_sound ha hb hy)
  case mod =>
    split at h
    next => cases h
    next hy => cases h; exact .flat (mod_sound ha hb hy)
  case lt => cases h; exact AVal.mem_bools (cmpLt_sound ha hb)
  case le => cases h; exact AVal.mem_bools (cmpLe_sound ha hb)
  case gt => cases h; exact AVal.mem_bools (cmpLt_sound hb ha)
  case ge => cases h; exact AVal.mem_bools (cmpLe_sound hb ha)

/-- A square is `≥ 0`. -/
theorem mul_self_nonneg (n : Int) : 0 ≤ n * n := by
  cases Int.le_total 0 n with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem sqInt_sound [NumDomain A] {a : A} {n : Int} (h : γ a n) : γ (sqInt a) (n * n) := by
  have hmul := mul_sound h h
  -- `n * n ≥ 0`, so `n * n` is in what `assumeLe` keeps of `top`
  have hpos := (assumeLe_sound (const_sound (A := A) 0) (top_sound (A := A) (n * n))
    (mul_self_nonneg n)).2
  exact meet_sound hmul hpos

/-- `abinopE` is sound. `hea` and `heb` are the runs of `ea` and `eb`. For `x * x`, they
    give the same value, because they look up the same name. -/
theorem abinopE_sound [NumDomain A] {op : BinOp} {ea eb : Expr} {a b : AVal A}
    {ρ : Env} {μ μ₁ μ₂ : Store} {va vb v : Value}
    (hea : Eval ρ μ ea (.ok va) μ₁) (heb : Eval ρ μ₁ eb (.ok vb) μ₂)
    (ha : a.mem va) (hb : b.mem vb) (h : op.denote va vb = .ok v) :
    (abinopE op ea eb a b).mem v := by
  unfold abinopE
  split
  next x y =>
    split
    next hxy =>
      subst hxy
      -- both sides look up `x`, so they have the same value
      cases hea with
      | var hx =>
        cases heb with
        | var hy =>
          rw [hx] at hy
          cases hy
          obtain ⟨n, m, rfl, hm⟩ := denote_ints (by simp) h
          cases hm
          simp only [BinOp.denote] at h
          cases h
          exact .flat (sqInt_sound (AVal.mem_int ha))
    next => exact abinop_sound ha hb h
  next => exact abinop_sound ha hb h

/-- If `c` evaluates to `b`, `σ.assume c b` is possible and still describes `ρ`. -/
theorem AEnv.assume_sound [NumDomain A] {σ : AEnv A} {ρ : Env} {μ μ' : Store} {c : Expr}
    {b : Bool} (hσ : σ.Describes ρ) (h : Eval ρ μ c (.ok (.bool b)) μ') :
    ∃ σ', σ.assume c b = some σ' ∧ σ'.Describes ρ := by
  induction c generalizing σ b μ μ'
  case binop op l r _ _ =>
    generalize hres : Outcome.ok (.bool b) = res at h
    cases h with
    | binop hl hr =>
      cases op
      -- arithmetic doesn't narrow
      case add | sub | mul | div | mod => exact ⟨σ, by cases b <;> rfl, hσ⟩
      -- `=` and `<>` narrow both when they are `true` and when they are `false`
      case eq =>
        cases b
        · exact narrowNe_sound hσ hl hr hres.symm
        · exact refineEq_sound hσ hl hr hres.symm
      case ne =>
        obtain ⟨r, hr, he⟩ := denote_ne hres.symm
        cases hr
        cases b
        · exact refineEq_sound hσ hl hr he
        · exact narrowNe_sound hσ hl hr he
      -- comparisons: both sides are integers, and `hd` says how they compare
      all_goals
        obtain ⟨x, y, rfl, rfl⟩ := denote_ints (by simp) hres.symm
        cases b <;> simp [BinOp.denote] at hres <;> simp only [assume]
      case lt.true  => exact refineLt_sound hσ hl hr hres
      case lt.false => exact refineLe_sound hσ hr hl (by omega)
      case le.true  => exact refineLe_sound hσ hl hr hres
      case le.false => exact refineLt_sound hσ hr hl (by omega)
      case gt.true  => exact refineLt_sound hσ hr hl hres
      case gt.false => exact refineLe_sound hσ hl hr (by omega)
      case ge.true  => exact refineLe_sound hσ hr hl hres
      case ge.false => exact refineLt_sound hσ hl hr (by omega)
    | _ => cases hres
  -- `a && b` true, or `a || b` false: narrowed by `a`, then by the other side, which ran
  -- after `a`
  case ite a t e iha iht ihe =>
    cases b
    case true =>
      by_cases he : e = .bool false
      · subst he
        cases h with
        | ifT ha ht =>
          obtain ⟨σ1, h1, d1⟩ := iha hσ ha
          obtain ⟨σ2, h2, d2⟩ := iht d1 ht
          exact ⟨σ2, by simp only [assume, ↓reduceIte, h1, Option.bind_some, h2], d2⟩
        | ifF _ he => cases he
      · exact ⟨σ, by simp only [assume, he, ↓reduceIte], hσ⟩
    case false =>
      by_cases ht : t = .bool true
      · subst ht
        cases h with
        | ifT _ ht => cases ht
        | ifF ha he =>
          obtain ⟨σ1, h1, d1⟩ := iha hσ ha
          obtain ⟨σ2, h2, d2⟩ := ihe d1 he
          exact ⟨σ2, by simp only [assume, ↓reduceIte, h1, Option.bind_some, h2], d2⟩
      · exact ⟨σ, by simp only [assume, ht, ↓reduceIte], hσ⟩
  -- any other condition doesn't narrow
  all_goals exact ⟨σ, by cases b <;> rfl, hσ⟩

/-- After `e1` gives a value, `σ.afterAssert e1` is some `σ'` that still describes the run,
    and has no other variables: after `assert c`, `c` gave `true`. -/
theorem AEnv.afterAssert_sound [NumDomain A] {σ : AEnv A} {ρ : Env} {μ μ' : Store} {e1 : Expr}
    {v : Value} (hσ : σ.Describes ρ) (hB : σ.Bound ρ) (h : Eval ρ μ e1 (.ok v) μ') :
    ∃ σ', σ.afterAssert e1 = some σ' ∧ σ'.Describes ρ ∧ σ'.Bound ρ := by
  cases e1
  case assert c =>
    cases h with
    | assert hc =>
      obtain ⟨σ', hs, hd⟩ := σ.assume_sound hσ hc
      exact ⟨σ', hs, hd, AEnv.assume_bound hB hs⟩
  all_goals exact ⟨σ, rfl, hσ, hB⟩

theorem joinOpt_sound_l [NumDomain A] {a : AVal A} {o : Option (AVal A)} {v : Value}
    (h : a.mem v) : (joinOpt (some a) o).mem v := by
  cases o
  · exact h
  · exact AVal.mem_join_l h

theorem joinOpt_sound_r [NumDomain A] {a : AVal A} {o : Option (AVal A)} {v : Value}
    (h : a.mem v) : (joinOpt o (some a)).mem v := by
  cases o
  · exact h
  · exact AVal.mem_join_r h

/-- A check against `R` and `F` still holds against an `R'` containing `R` and an
    `F'` that is `false` only if `F` is. -/
theorem Checked.mono [NumDomain A] {H : Hints A} {R R' : Flat A} {F F' : Bool}
    (hR : R.sub R') (hF : F' = false → F = false) {σ : AEnv A} {b : Expr}
    {Ps : List (Flat A)} (h : Checked H σ b Ps R F) : Checked H σ b Ps R' F' := by
  induction Ps generalizing σ b with
  | nil =>
    simp only [Checked] at h ⊢
    exact ⟨fun w hw => hR w (h.1 w hw), fun h' => h.2 (hF h')⟩
  | cons P Ps ih =>
    cases b
    case lam y b' => exact ih h
    -- any other body: `Checked` is `False`
    all_goals simp only [Checked] at h

/-- What `aeval` does on `fun x -> fun y -> b`. It analyses `fun y -> b` with `x` in
    its precondition. Then it puts the precondition of `x` in front of the
    preconditions of the summary of `fun y -> b`. -/
theorem aeval_lam_lam [NumDomain A] {H : Hints A} {σ : AEnv A} {x y : Var}
    {b : Expr} :
    aeval H σ (.lam x (.lam y b)) =
      match (aeval H ((x, AVal.ofFlat (H.param x)) :: σ) (.lam y b)).sum with
      | some T => AVal.summary ⟨H.param x, T.pre :: T.rest, T.res, T.fails, T.raises⟩
      | none => AVal.fnV := by
  rw [aeval, aevalM]

/-- What `aeval` does on `fun x -> b`, when `b` isn't a `fun`: the summary of `b`, with `x`
    in its precondition. -/
theorem aeval_lam_body [NumDomain A] {H : Hints A} {σ : AEnv A} {x : Var} {b : Expr}
    (hb : b.isLam = false) :
    (aeval H σ (.lam x b)).sum = some ⟨H.param x, [],
      (aeval H ((x, AVal.ofFlat (H.param x)) :: σ) b).flat,
      mayFail H ((x, AVal.ofFlat (H.param x)) :: σ) b, Flat.bot⟩ := by
  rw [aeval, aevalM]
  · simp [AVal.summary]
  · -- `b` isn't a `fun`
    intro y c h
    subst h
    simp [ExprOf.isLam] at hb

/-- `fun x -> b` gets a summary `S` whose preconditions are the hints for `x` and for
    the parameters of the `fun`s `b` starts with. `b` passes `Checked` against `S`. -/
theorem lam_checked [NumDomain A] {H : Hints A} :
    ∀ (b : Expr) {σ : AEnv A} {x : Var}, ∃ S, (aeval H σ (.lam x b)).sum = some S ∧
      S.pre = H.param x ∧ S.rest = restPres H b ∧
      Checked H (bodyEnv [] (fun _ => S) x S.pre σ) b S.rest S.res S.fails := by
  intro b
  induction b with
  | lam y b' ih =>
    intro σ x
    -- the summary of the inner `fun`, with `x` in front
    obtain ⟨T, hT, hpre, hrest, hchk⟩ := ih (σ := (x, AVal.ofFlat (H.param x)) :: σ) (x := y)
    refine ⟨⟨H.param x, T.pre :: T.rest, T.res, T.fails, T.raises⟩, ?_, rfl, ?_, ?_⟩
    · rw [aeval_lam_lam, hT]
      rfl
    · simp only [restPres, hpre, hrest]
    · -- checking `fun y -> b'` against it is checking `b'` against `T`
      exact hchk
  -- a body that isn't a `fun`: the result and `fails` are the body's
  | _ =>
    intro σ x
    exact ⟨_, aeval_lam_body (by rfl), rfl, rfl, ⟨Flat.sub_refl _, id⟩⟩

/-- The result of the last body of `b`, after the `fun`s it starts with. -/
def lastRes [NumDomain A] (H : Hints A) (σ : AEnv A) (b : Expr) : Flat A :=
  lastResOf b (aeval H σ b)

/-- Whether the last body of `b`, after the `fun`s it starts with, may fail. -/
def lastFails [NumDomain A] (H : Hints A) (σ : AEnv A) (b : Expr) : Bool :=
  lastFailsOf b (aeval H σ b) (mayFail H σ b)

/-- `b` passes the checks against its own analysis. -/
theorem checked_last [NumDomain A] {H : Hints A} {σ : AEnv A} {b : Expr} :
    Checked H σ b (restPres H b) (lastRes H σ b) (lastFails H σ b) := by
  cases b
  case lam y b' =>
    obtain ⟨T, hT, hpre, hrest, hchk⟩ := lam_checked (H := H) b' (σ := σ) (x := y)
    simp only [lastRes, lastFails, lastResOf, lastFailsOf, ExprOf.isLam, hT, Option.map_some, Option.getD_some,
      ↓reduceIte, restPres]
    rw [← hpre, ← hrest]
    exact hchk
  all_goals
    simp only [lastRes, lastFails, lastResOf, lastFailsOf, ExprOf.isLam, restPres, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Flat.sub_refl _, id⟩

/-- `apply` describes the value of a call whose body evaluates to `v` (`hev`).
    `hb` says `aeval` describes `v` (induction hypothesis). -/
theorem apply_sound [NumDomain A] {af aa : AVal A} {s : Group} {x : Var}
    {b : Expr} {ρ' : Env} {va v : Value} {μ μ' : Store}
    (hf : af.mem (.clos s x b ρ')) (ha : aa.mem va)
    (hev : Eval (callEnv s x b ρ' va) μ b (.ok v) μ')
    (hb : ∀ (H : Hints A) (σ : AEnv A), σ.Describes (callEnv s x b ρ' va) →
      σ.Bound (callEnv s x b ρ' va) → (aeval H σ b).mem v) :
    (apply false af aa).mem v := by
  unfold apply
  split
  next S hS =>
    split
    next hcall =>
      simp only [Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hcall
      cases hf with
      | flat hf =>
        -- "any closure" is impossible, since `af.fn = false`: `hf` is `False`
        simp [Flat.mem, hcall.1] at hf
      | list _ hm _ => exact hm.elim   -- a closure is not a list
      | @sum _ _ S₀ _ _ _ _ H σ G hS' hP hPs hR hF hd hB hchk hgrp =>
        -- the closure's summary is `S`
        rw [hS] at hS'
        cases hS'
        -- the argument meets `S.pre`, so the precondition `S₀.pre` the body was
        -- checked with
        have hv := hP va (Flat.mem_leq (AVal.mem_flat ha) hcall.2)
        have hd' := AEnv.Describes.body (x := x) (b := b) hd hB hgrp hv
        split
        next hrest =>
          -- no more parameters: the body was checked against `S₀.res`
          have h0 : S₀.rest = [] := by
            rw [hrest] at hPs
            cases h : S₀.rest with
            | nil => rfl
            | cons _ _ => rw [h] at hPs; exact hPs.elim
          have hchk' := hchk
          rw [h0] at hchk'
          simp only [Checked] at hchk'
          have hres := hb H _ hd' (AEnv.Bound.body hB)
          exact .flat (hR v (hchk'.1 v (AVal.mem_flat hres)))
        next P Ps hrest =>
          -- more parameters: `S₀` has them too
          obtain ⟨P₀, Ps₀, h0, hP₀, hPs₀⟩ :
              ∃ P₀ Ps₀, S₀.rest = P₀ :: Ps₀ ∧ P.sub P₀ ∧ Flat.subs Ps Ps₀ := by
            rw [hrest] at hPs
            cases h : S₀.rest with
            | nil => rw [h] at hPs; exact hPs.elim
            | cons P₀ Ps₀ => rw [h] at hPs; exact ⟨P₀, Ps₀, rfl, hPs.1, hPs.2⟩
          have hchk' := hchk
          rw [h0] at hchk'
          -- so the body is a `fun`, whose value is the closure for them
          cases b
          case lam y b' =>
            cases hev
            exact .sum (S₀ := ⟨P₀, Ps₀, S₀.res, S₀.fails, S₀.raises⟩) H _ G rfl hP₀ hPs₀ hR hF hd'
              (AEnv.Bound.body hB) hchk' GroupChecked.nil
          all_goals exact hchk'.elim
    next => exact AVal.mem_top _
  next => exact AVal.mem_top _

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

/-- The summary `S` of `let rec f x = b` describes its closure, if `b` was checked against
    `S`, with `f` bound to `S`. -/
theorem summary_mem_single [NumDomain A] {H : Hints A} {σ : AEnv A} {ρ : Env} {f x : Var}
    {b : Expr} {S : Summary A} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (hchk : Checked H (bodyEnv [(f, x, b)] (fun _ => S) x S.pre σ) b S.rest S.res S.fails) :
    (AVal.summary S).mem (.clos [(f, x, b)] x b ρ) :=
  .sum H σ _ rfl (Flat.sub_refl _) (Flat.subs_refl _) (Flat.sub_refl _) id hσ hB hchk
    (GroupChecked.single hchk)

/-- The value of `f` in `let rec f x = b in ...` describes its closure. -/
theorem letrecVal_mem [NumDomain A] {H : Hints A} {σ : AEnv A} {ρ : Env} {f x : Var}
    {b : Expr} (hσ : σ.Describes ρ) (hB : σ.Bound ρ) :
    (letrecVal H σ f x b).mem (.clos [(f, x, b)] x b ρ) := by
  dsimp only [letrecVal]
  split
  next hholds =>
    -- the summary: the last body's result was checked against the claim
    refine summary_mem_single (H := H) hσ hB ?_
    rw [bodyEnv_self]
    refine Checked.mono (fun w hw => Flat.mem_leq hw hholds) ?_ checked_last
    -- if `fails` is `false`, the body was checked assuming that the recursive
    -- calls don't fail, which is this summary
    intro hF
    simp only at hF
    rw [hF]
    exact hF
  next =>
    -- `fnV`: any closure
    exact .flat rfl

/-! ### Mutually recursive functions -/

/-- What the checker says about the body of the function `m = (g, y, c)` of a group, when
    the functions of the group are bound as in `σ` (`bodyInfo`). -/
def memberInfo [NumDomain A] (H : Hints A) (σ : AEnv A) (m : Var × Var × Expr) :
    Flat A × Bool × Flat A :=
  let σb := (m.2.1, AVal.ofFlat (H.param m.2.1)) :: σ
  bodyInfo false m.2.2 (aeval H σb m.2.2) (mayFail H σb m.2.2) Flat.bot

/-- The checker's `chainInfoM` is `memberInfo` for each function of the chain. -/
theorem chainInfo_eq [NumDomain A] {H : Hints A} {σ : AEnv A} (r : Expr) :
    chainInfoM false false H σ r = r.group.1.map (memberInfo H σ) := by
  induction r
  case letand g y c r _ ih =>
    rw [chainInfoM, ih]
    simp [ExprOf.group, memberInfo]
  case letrec =>
    rw [chainInfoM]
    simp [ExprOf.group, memberInfo]
  all_goals simp [chainInfoM, ExprOf.group]

/-- `infoAt` finds the element of each function of the group. -/
theorem infoAt_map {α : Type} (g : Var × Var × Expr → α) :
    ∀ {fs : Group} {m : Var × Var × Expr}, m ∈ fs → infoAt fs (fs.map g) m = some (g m)
  | [], _, hm => by cases hm
  | m' :: fs, m, hm => by
    by_cases h : m' = m
    · subst h
      simp [infoAt]
    · have hm' : m ∈ fs := by
        simp only [List.mem_cons] at hm
        exact hm.resolve_left (Ne.symm h)
      have ih := infoAt_map g hm'
      simp only [infoAt] at ih
      simp [infoAt, h, ih]

/-- If `groupF` says that no body of the group may fail, each body doesn't fail, assuming
    that no function of the group fails. -/
theorem groupF_spec [NumDomain A] {H : Hints A} {σ : AEnv A} {fs : Group}
    {info : AEnv A → List (Flat A × Bool × Flat A)} {E : Var × Var × Expr → Flat A}
    (h : groupF H σ fs info E = false) :
    ∀ m ∈ fs, ((infoAt fs (info (claimEnv H σ fs false E)) m).map (·.2.1)).getD true = false := by
  intro m hm
  unfold groupF at h
  simp only [List.any_eq_false] at h
  simpa using h m hm

/-- Each body of the group passes the checks against its claimed summary, if the results
    are in the claimed results (`groupOk`), and if the flag `F` is `false` only when no body
    may fail (`groupF`). -/
theorem groupChecked_of [NumDomain A] {H : Hints A} {σ : AEnv A} {fs : Group}
    {info : AEnv A → List (Flat A × Bool × Flat A)} {F : Bool} {E : Var × Var × Expr → Flat A}
    (hinfo : ∀ σ', info σ' = fs.map (memberInfo H σ'))
    (hok : groupOk H σ fs info F E = true) (hF : F = false → groupF H σ fs info E = false) :
    GroupChecked H fs (groupClaim H F E) σ := by
  intro m hm
  refine Checked.mono ?_ ?_ checked_last
  · -- the result is in the claimed result
    have h := List.all_eq_true.mp hok m hm
    simp only [hinfo, infoAt_map _ hm, Option.map_some, Option.getD_some] at h
    exact fun w hw => Flat.mem_leq hw h
  · -- the flag is `false`: the body doesn't fail, assuming that no function fails
    intro hfails
    have h0 : F = false := hfails
    subst h0
    have h := groupF_spec (hF rfl) m hm
    rw [hinfo, infoAt_map _ hm] at h
    simp only [Option.map_some, Option.getD_some] at h
    exact h

/-- The functions of a group, as the checker binds them (`groupVals`), describe their
    closures. -/
theorem groupVals_describes [NumDomain A] {H : Hints A} {σ : AEnv A} {ρ : Env} {fs : Group}
    {info : AEnv A → List (Flat A × Bool × Flat A)} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (hinfo : ∀ σ', info σ' = fs.map (memberInfo H σ')) :
    (groupVals false false H σ fs info ++ σ).Describes (groupEnv fs ρ) := by
  let E := groupE false H σ fs info
  let F := groupF H σ fs info E
  let G := groupClaim H F E
  -- each function of the group: its summary, or any closure
  have hm : ∀ m ∈ fs, (if (false || groupOk H σ fs info F E) = true then AVal.summary (G m)
      else AVal.fnV).mem (.clos fs m.2.1 m.2.2 ρ) := by
    intro m hm
    split
    next hok =>
      simp only [Bool.false_or] at hok
      have hgrp : GroupChecked H fs G σ := groupChecked_of hinfo hok id
      exact .sum H σ G rfl (Flat.sub_refl _) (Flat.subs_refl _) (Flat.sub_refl _) id hσ hB
        (hgrp m hm) hgrp
    next => exact .flat rfl
  exact AEnv.Describes.group hσ fs hm

/-- The functions of a group, as the checker binds them, keep `σ` bound in `ρ`. -/
theorem groupVals_bound [NumDomain A] {H : Hints A} {σ : AEnv A} {ρ : Env} {fs : Group}
    {info : AEnv A → List (Flat A × Bool × Flat A)} (hB : σ.Bound ρ) :
    (groupVals false false H σ fs info ++ σ).Bound (groupEnv fs ρ) :=
  AEnv.Bound.group hB fs

/-- The checker's `info` for the group of `letand f x b r` is `memberInfo` for each
    function. -/
theorem letand_info [NumDomain A] {H : Hints A} {f x : Var} {b r : Expr} (σ' : AEnv A) :
    (let σb := (x, AVal.ofFlat (H.param x)) :: σ'
     bodyInfo false b (aevalM false false H σb b) (mayFailM false false H σb b)
       (if false = true then raisesM false false H σb b else Flat.bot) ::
       chainInfoM false false H σ' r) =
      (ExprOf.letand f x b r).group.1.map (memberInfo H σ') := by
  simp [chainInfo_eq, ExprOf.group, memberInfo]

/-- The environment of the code after a group describes the environment of its
    evaluation (`Eval.letand`). -/
theorem letandEnv_describes [NumDomain A] {H : Hints A} {σ : AEnv A} {ρ : Env} {f x : Var}
    {b r : Expr} (hσ : σ.Describes ρ) (hB : σ.Bound ρ) :
    (letandEnv false false H σ f x b r).Describes (groupEnv (ExprOf.letand f x b r).group.1 ρ) ∧
      (letandEnv false false H σ f x b r).Bound (groupEnv (ExprOf.letand f x b r).group.1 ρ) :=
  ⟨groupVals_describes hσ hB letand_info, groupVals_bound hB⟩

/-- The code after a group: `aevalAfterM` describes its values. A chain that doesn't end
    with a `letrec` gives `top`. -/
theorem aevalAfter_mem [NumDomain A] {H : Hints A} {σ : AEnv A} {v : Value} (r : Expr)
    (h : (aeval H σ r.group.2).mem v) : (aevalAfterM false false H σ r).mem v := by
  induction r
  case letand _ _ _ r _ ih =>
    rw [aevalAfterM]
    exact ih (by simpa [ExprOf.group] using h)
  case letrec =>
    rw [aevalAfterM]
    simpa [ExprOf.group] using h
  all_goals
    simp only [aevalAfterM]
    exact AVal.mem_top _

/-- Soundness, for any outcome `r`: by induction on the evaluation, so that a call's
    body, whose evaluation is part of the call's, can use the induction hypothesis. -/
theorem aeval_sound_aux [NumDomain A] {ρ : Env} {μ μ' : Store} {e : Expr} {r : Outcome}
    (h : Eval ρ μ e r μ') :
    ∀ {H : Hints A} {σ : AEnv A} {v : Value}, σ.Describes ρ → σ.Bound ρ → r = .ok v →
      (aeval H σ e).mem v := by
  induction h with
  | int => intro H σ v hσ hB hr; cases hr; exact .flat (const_sound _)
  | bool => intro H σ v hσ hB hr; cases hr; exact AVal.mem_bool _
  | unit => intro H σ v hσ hB hr; cases hr; exact .flat rfl
  | nil => intro H σ v hσ hB hr; cases hr; exact .list (e := Flat.bot) rfl trivial (fun _ => rfl)
  | cons _ _ hl iha ihb =>
    intro H σ v hσ hB hr
    cases hr
    exact AVal.mem_cons (iha hσ hB rfl) (ihb hσ hB rfl) hl
  | matchNil _ _ ihs ihn =>
    intro H σ v hσ hB hr
    -- the list is `[]`, so the `[]` branch is taken
    have hnil : (aevalM false false H σ _).mayBeNil = true := AVal.mayBeNil_of_mem (ihs hσ hB rfl)
    simp only [aeval, aevalM, hnil, ↓reduceIte]
    exact joinOpt_sound_l (ihn hσ hB hr)
  | @matchCons _ _ _ _ _ _ xs x _ _ _ _ _ _ ihs ihc =>
    intro H σ v hσ hB hr
    -- `x` is in the heads of the list, and `xs` in its tails
    have hs := ihs (H := H) hσ hB rfl
    have hd := (hσ.cons (x := x) (AVal.mem_ofFlat (AVal.mem_heads hs))).cons (x := xs)
      (AVal.mem_tails hs)
    -- the list has a first element, so the `::` branch is taken
    have hcons : (aevalM false false H σ _).heads.leq Flat.bot = false := AVal.heads_not_bot hs
    simp only [aeval, aevalM, hcons, Bool.false_eq_true, ↓reduceIte]
    exact joinOpt_sound_r (ihc hd hB.cons.cons hr)
  | var hx => intro H σ v hσ hB hr; cases hr; exact hσ _ _ hx
  | @lam _ _ x b =>
    intro H σ v hσ hB hr
    cases hr
    -- the body was checked against the summary
    obtain ⟨S, hS, _, _, hchk⟩ := lam_checked (H := H) b (σ := σ) (x := x)
    exact .sum H σ _ hS (Flat.sub_refl _) (Flat.subs_refl _) (Flat.sub_refl _) id hσ hB hchk
      GroupChecked.nil
  | app _ _ hbody ihf iha ihb =>
    intro H σ v hσ hB hr
    cases hr
    exact apply_sound (ihf hσ hB rfl) (iha hσ hB rfl) hbody (fun _ _ hd hb => ihb hd hb rfl)
  | binop hea heb iha ihb =>
    intro H σ v hσ hB hr
    exact abinopE_sound hea heb (iha hσ hB rfl) (ihb hσ hB rfl) hr
  | letin h1 _ ih1 ih2 =>
    intro H σ v hσ hB hr
    obtain ⟨σ', ha, hd, hb⟩ := σ.afterAssert_sound hσ hB h1
    have hv := ih2 (H := H) (hd.cons (ih1 (H := H) hσ hB rfl)) hb.cons hr
    simp only [aeval, aevalM, ha]
    exact hv
  | letrec _ ih2 =>
    intro H σ v hσ hB hr
    exact ih2 (hσ.cons (letrecVal_mem hσ hB)) hB.cons hr
  | ifT hc _ ihc iht =>
    intro H σ v hσ hB hr
    have htt : (aevalM false false H σ _).tt = true := AVal.mem_tt (ihc hσ hB rfl)
    obtain ⟨σt, hst, hdt⟩ := σ.assume_sound hσ hc
    simp only [aeval, aevalM, htt, hst, Option.map_some, ↓reduceIte]
    exact joinOpt_sound_l (iht hdt (AEnv.assume_bound hB hst) hr)
  | ifF hc _ ihc ihe =>
    intro H σ v hσ hB hr
    have hff : (aevalM false false H σ _).ff = true := AVal.mem_ff (ihc hσ hB rfl)
    obtain ⟨σe, hse, hde⟩ := σ.assume_sound hσ hc
    simp only [aeval, aevalM, hff, hse, Option.map_some, ↓reduceIte]
    exact joinOpt_sound_r (ihe hde (AEnv.assume_bound hB hse) hr)
  | assert | ctor => intro H σ v hσ hB hr; cases hr; exact .flat rfl
  | listLen _ _ => intro H σ v hσ hB hr; cases hr; exact .flat (top_sound _)
  -- the rules giving an error: no value
  | varErr | appNotFn | appErrF | appErrA | letinErr | ifNotBool | ifErr
  | binopErrL | binopErrR | consNotList | consErrL | consErrR | matchNotList | matchErr
  | assertF | assertNotBool | assertErr | ctorErr | raise | raiseNotCtor | raiseErr
  | listLenNotList | listLenErr =>
    intro H σ v hσ hB hr
    cases hr
  -- the expressions not analysed yet: `top`
  | @letand f x b rest _ _ _ _ _ ih2 =>
    intro H σ v hσ hB hr
    obtain ⟨hd, hb⟩ := letandEnv_describes (H := H) (f := f) (x := x) (b := b) (r := rest) hσ hB
    rw [aeval, aevalM_letand]
    exact aevalAfter_mem rest (by simpa [ExprOf.group] using ih2 hd hb hr)
  | _ => intro H σ v hσ hB hr; exact AVal.mem_top _

/-- **Soundness**: if `e` evaluates to `v`, `aeval` describes `v`, whatever the
    hints. -/
theorem aeval_sound [NumDomain A] {H : Hints A} {σ : AEnv A} {ρ : Env} {μ μ' : Store}
    {e : Expr} {v : Value} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (h : Eval ρ μ e (.ok v) μ') : (aeval H σ e).mem v :=
  aeval_sound_aux h hσ hB rfl

/-- If the analysis says that `c` is never `true`, then `assert c` always fails: every run
    of `assert c` from an environment that `σ` describes ends in an error. For a later
    "`assert` always fails" message of `check`. -/
theorem assert_always_fails [NumDomain A] {H : Hints A} {σ : AEnv A} {ρ : Env}
    {μ μ' : Store} {c : Expr} {r : Outcome} (hσ : σ.Describes ρ) (hB : σ.Bound ρ)
    (htt : (aeval H σ c).tt = false) (h : Eval ρ μ (.assert c) r μ') : ∃ k, r = .err k := by
  cases h
  case assert hc =>
    have hmem := AVal.mem_tt (aeval_sound (H := H) hσ hB hc)
    rw [htt] at hmem
    contradiction
  case assertF => exact ⟨_, rfl⟩
  case assertNotBool => exact ⟨_, rfl⟩
  case assertErr => exact ⟨_, rfl⟩

/-- A recursive closure of one parameter whose summary was checked against its body
    satisfies it. -/
theorem letrec_sat [NumDomain A] {H : Hints A} {σ : AEnv A} {ρ : Env} {f x : Var}
    {b : Expr} {S : Summary A} (hσ : σ.Describes ρ) (hB : σ.Bound ρ) (hrest : S.rest = [])
    (hchk : Checked H (bodyEnv [(f, x, b)] (fun _ => S) x S.pre σ) b S.rest S.res S.fails) :
    Sat S [(f, x, b)] x b ρ := by
  intro v w μ μ' hv hev
  -- the body is checked in an abstract environment describing the call's
  have hd := AEnv.Describes.body (x := x) (b := b) hσ hB (GroupChecked.single hchk) hv
  have hchk' := hchk
  rw [hrest] at hchk'
  simp only [Checked] at hchk'
  exact hchk'.1 w (AVal.mem_flat (aeval_sound hd (AEnv.Bound.body hB) hev))

end Diva.AbsInt
