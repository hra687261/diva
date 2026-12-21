import Diva.Verify.Simplify
import Diva.Verify.Wp

/-!
# Proof obligations as formulas (trusted)

`vc fs σ n e Q` is a `Formula` that implies `wp S Γ e K` (`vc_sound`), where `fs` are the
names of the functions of `Γ`. It covers integers, booleans, `let`, `if`, `assert`, the
binary operators, `[]`, `::`, `length`, `match` on lists, and the calls of the functions of
`Γ` on integers and lists. On other code it gives `ff`. `vc_body` applies it to the body of a
function on integers and lists, for `diva prove`.

`gen` gives the steps of `e` in the order of the run: a numbered integer with its fact,
or a condition. A `let`, an `if` and a call each name their value with a numbered
integer, so the formula is linear in the size of the program. A call checks the
precondition, and its result gets the postcondition.

Predicates: `0` is the postcondition of the body. `2 * i + 1` and `2 * i + 2` are the
precondition and the postcondition of the function `i` of `Γ`.
-/

namespace Diva.Vc

open Formula

/-- What a call gives: an integer, a boolean, or another value, such as a record or `()`. -/
inductive ResKind where
  | int
  | bool
  | value
  deriving Repr, Inhabited, BEq, DecidableEq

/-- The value `v` has the kind `k`: an integer for `int`, a boolean for `bool`. -/
def ResKind.Fits : ResKind → Value → Prop
  | .int, v => ∃ r, v = .int r
  | .bool, v => ∃ b, v = .bool b
  | .value, _ => True

/-- What a parameter of a function defined by `let rec` holds: an integer, or any value,
    such as a record. -/
inductive ParamKind where
  | int
  | val
  deriving Repr, Inhabited, BEq, DecidableEq

/-- A function with a contract, as `vc` sees it at a call: its number of parameters, and
    its contract number `spec`. `outer` are extra first arguments: the outer integers a loop reads. -/
structure Callable where
  arity : Nat
  spec : Nat
  outer : List Term := []
  /-- The function reads or writes global variables: its contract reads the store. -/
  store : Bool := false
  /-- The kind of the result. -/
  res : ResKind := .int
  deriving Repr, Inhabited

/-- The value of a program expression, as a formula sees it. -/
inductive SVal where
  | int (t : Term)
  | bool (p : Formula)
  | unit
  /-- A value, such as a list. -/
  | val (v : VTerm)
  /-- The function `i` of `Γ`, known as `c`, after the arguments `ts`. It waits for `k`
      more. -/
  | fn (i : Nat) (c : Callable) (ts : List VTerm) (k : Nat)
  /-- No value: the expression raises, which proved code never does. -/
  | never
  deriving Repr, Inhabited
-- TODO: raising can be intended behavior used for control flow, so a raised
-- exception is not necessary an error, and should be supported in the future

/-- `v` is the value that `s` stands for in `ρ`. -/
def SVal.Is (ρ : Formula.Env) : SVal → Value → Prop
  | .int t, v => v = .int (t.denote ρ)
  | .bool p, v => ∃ b, v = .bool b ∧ (b = true ↔ p.denote ρ)
  | .unit, v => v = .unit
  | .val t, v => v = t.denote ρ
  | .fn .., _ => False
  | .never, _ => False

/-- Each numbered integer of `s` is one of the first `k`. -/
def SVal.Below (k : Nat) : SVal → Prop
  | .int t => t.Below k
  | .bool p => p.Below k
  | .unit => True
  | .val t => t.Below k
  | .fn _ _ ts _ => ∀ t ∈ ts, t.Below k
  | .never => True

/-- One layer of the formula of an expression, in the order of the run. `wrap` puts the
    layers around the formula of what comes after the expression. For example, the call
    `f x` gives `[check (pre x), hyp (post x t0)]`, and `wrap` makes
    `pre x ∧ ∀ t0, post x t0 → P`, where `P` is the formula after the call. -/
inductive Step where
  /-- `∀ t, h → ...`: a new numbered integer `t`, with its fact `h`. -/
  | hyp (h : Formula)
  /-- `∀ v, h → ...`: a new numbered value `v`, with its fact `h`. -/
  | hypV (h : Formula)
  /-- `∀ μ, h → ...`: a new numbered store `μ`, with its fact `h`. -/
  | hypS (h : Formula)
  /-- `c ∧ ...`: the condition `c` must hold at this point of the run. -/
  | check (c : Formula)
  deriving Repr, Inhabited

/-- The number of numbered integers, values and stores of the steps `s`. -/
def tmps : List Step → Nat
  | [] => 0
  | .hyp _ :: s => tmps s + 1
  | .hypV _ :: s => tmps s + 1
  | .hypS _ :: s => tmps s + 1
  | .check _ :: s => tmps s

/-- What `gen` gives for an expression: its steps and its value. -/
structure Gen where
  steps : List Step
  val : SVal
  /-- The store after, or `none` if the formula doesn't know it. -/
  store : Option STerm
  deriving Repr, Inhabited

/-- The condition and the value of `op` on `a` and `b`. `none` if the operands have
    sorts that `op` doesn't take. -/
def binVal : BinOp → SVal → SVal → Option (Formula × SVal)
  | .add, .int a, .int b => some (.tt, .int (.add a b))
  | .sub, .int a, .int b => some (.tt, .int (.sub a b))
  | .mul, .int a, .int b => some (.tt, .int (.mul a b))
  | .div, .int a, .int b => some (.not (.eq b (.lit 0)), .int (.div a b))
  | .mod, .int a, .int b => some (.not (.eq b (.lit 0)), .int (.mod a b))
  | .eq, .int a, .int b => some (.tt, .bool (.eq a b))
  | .ne, .int a, .int b => some (.tt, .bool (.not (.eq a b)))
  | .lt, .int a, .int b => some (.tt, .bool (.lt a b))
  | .le, .int a, .int b => some (.tt, .bool (.le a b))
  | .gt, .int a, .int b => some (.tt, .bool (.lt b a))
  | .ge, .int a, .int b => some (.tt, .bool (.le b a))
  | .eq, .bool p, .bool q => some (.tt, .bool (.iff p q))
  | .ne, .bool p, .bool q => some (.tt, .bool (.not (.iff p q)))
  | .eq, .unit, .unit => some (.tt, .bool .tt)
  | .ne, .unit, .unit => some (.tt, .bool .ff)
  | _, _, _ => none

/-- The condition that the value of `v` is a list (`Value.isList`). It is `tt` for `[]`
    and `h :: t`. `none` for an integer. -/
def listCond : VTerm → Option Formula
  | .nil | .cons .. => some .tt
  | .var x => some (.isList (.var x))
  | .tmp i => some (.isList (.tmp i))
  | .int _ | .ref _ | .unit | .bool _ => none

/-- The list of `s`. `none` for another sort. -/
def SVal.asList : SVal → Option VTerm
  | .val v => some v
  | _ => none

/-- The term `t` where `p` is `t ≠ 0`, if `p` is a literal or of this form. -/
def boolArg : Formula → Option Term
  | .tt => some (.lit 1)
  | .ff => some (.lit 0)
  | .not (.eq t (.lit 0)) => some t
  | _ => none

/-- The value term of an argument of a call, or of an element of a list. A boolean is
    `t ≠ 0` (`VTerm.bool`) if it is a literal or of this form. `none` for another boolean
    or a function. -/
def SVal.asArg : SVal → Option VTerm
  | .int t => some (.int t)
  | .val v => some v
  | .unit => some .unit
  | .bool p => (boolArg p).map .bool
  | _ => none

/-- The operation that applies the constructor `c` to `s`. `none` for a boolean or a
    function. -/
def SVal.ctorOp (c : Var) : SVal → Option Formula.VOp
  | .unit => some (.const c)
  | .bool _ => none
  | s => s.asArg.map (.ctor c)

/-- The condition and the value of `a :: b`. `none` if `a` is a boolean, `()` or a
    function, or if `b` isn't a list. -/
def consVal (a b : SVal) : Option (Formula × SVal) := do
  let va ← match a with
    | .int t => some (.int t)
    | .val v => some v
    | _ => none
  let vb ← b.asList
  let c ← listCond vb
  return (c, .val (.cons va vb))

/-- The condition and the value of the length of `a`. `none` if `a` isn't a list. -/
def lenVal (a : SVal) : Option (Formula × SVal) := do
  let va ← a.asList
  let c ← listCond va
  return (c, .int (.len va))

/-- The steps that use the value `v` as an integer: `v` must be one, and the numbered
    integer `m` is that integer. -/
def intSteps (m : Nat) (v : VTerm) : List Step :=
  [.check (.isInt v), .hyp (.veq v (.int (.tmp m)))]

/-- `s` as an operand of `binop`, with its steps. A value named by `.var` or `.tmp`, such
    as the head of a list, gets `intSteps m` and becomes the numbered integer `m`. An integer
    written out as a value is that integer. The other values stay as they are. -/
def intArg (m : Nat) : SVal → List Step × SVal
  | .val (.int t) => ([], .int t)
  | .val (.var x) => (intSteps m (.var x), .int (.tmp m))
  | .val (.tmp i) => (intSteps m (.tmp i), .int (.tmp m))
  | s => ([], s)

/-- One of `a` and `b` is an integer and the other a value, such as a field of a record. -/
def SVal.mixed : SVal → SVal → Bool
  | .int _, .val _ | .val _, .int _ => true
  | _, _ => false

/-- `s` as an integer (`intArg`) if `c`, else `s` as it is. -/
def intArgIf (c : Bool) (m : Nat) (s : SVal) : List Step × SVal :=
  if c then intArg m s else ([], s)

/-- The formula of a boolean value. `none` for another sort. -/
def SVal.asBool : SVal → Option Formula
  | .bool p => some p
  | _ => none

/-- The condition of `assert` on `s`: a boolean, or a value that must be `true`, such as an
    element of an array. -/
def SVal.asCond : SVal → Option Formula
  | .bool p => some p
  | .val v => some (.veq v (.bool (.lit 1)))
  | _ => none

/-- The boolean that the numbered integer `m` stands for: it isn't `0`. -/
def isTrue (m : Nat) : Formula := .not (.eq (.tmp m) (.lit 0))

/-- The step that names the result of a call whose result has the kind `k`: a numbered
    integer for an integer or a boolean, else a numbered value. -/
def ResKind.step : ResKind → Step
  | .value => .hypV .tt
  | _ => .hyp .tt

@[simp] theorem ResKind.tmps_step (k : ResKind) (s : List Step) : tmps (k.step :: s) = tmps s + 1 := by
  cases k <;> rfl

/-- The result of a call, the numbered entry `m`, as an argument. -/
def ResKind.term (m : Nat) : ResKind → VTerm
  | .int => .int (.tmp m)
  | .bool => .bool (.tmp m)
  | .value => .tmp m

/-- The result of a call, the numbered entry `m`, as a value of the program. -/
def ResKind.sval (m : Nat) : ResKind → SVal
  | .int => .int (.tmp m)
  | .bool => .bool (isTrue m)
  | .value => .val (.tmp m)

/-- `s` is a function. -/
def SVal.isFn : SVal → Bool
  | .fn .. => true
  | _ => false

/-- The value `s` of a `let`, as the numbered integer `m`, with its fact. A `unit`
    needs no integer. A list keeps its term. `none` for a function or a `raise`. -/
def nameVal (m : Nat) : SVal → Option (List Formula × SVal)
  | .int t => some ([.eq (.tmp m) t], .int (.tmp m))
  | .bool p => some ([.iff (isTrue m) p], .bool (isTrue m))
  | .unit => some ([], .unit)
  | .val t => some ([], .val t)
  | .fn .. | .never => none

/-- The value of `if p then a else b`. An integer is the numbered integer `m`, with its fact.
    `none` if the branches give values of different sorts. -/
def joinVal (m : Nat) (p : Formula) : SVal → SVal → Option (List Formula × SVal)
  | .int a, .int b =>
    some ([.and (.imp p (.eq (.tmp m) a)) (.imp (.not p) (.eq (.tmp m) b))], .int (.tmp m))
  -- a boolean is a formula: no numbered integer, so no fact with the guard `p`
  | .bool a, .bool b => some ([], .bool (.or (.and p a) (.and (.not p) b)))
  | .unit, .unit => some ([], .unit)
  -- a branch that raises has no value: the value is that of the other branch
  | .never, b => if b.isFn then none else some ([], b)
  | a, .never => if a.isFn then none else some ([], a)
  | _, _ => none

/-- The store after an `if` or a `match` on `p`, and its steps, where the numbered entries go up to `k`:
    the store of the branches if they end with the same one. Else the numbered store `k`,
    which is the store of the branch that runs. -/
def joinSt (k : Nat) (p : Formula) : Option STerm → Option STerm → List Step × Option STerm
  | some a, some b =>
    if a = b then ([], some a)
    else ([.hypS (.and (.imp p (.seq (.tmp k) a)) (.imp (.not p) (.seq (.tmp k) b)))],
      some (.tmp k))
  | _, _ => ([], none)

/-- The value of `if p then a else b`, its facts and its steps: `joinVal`, else for two
    values of different sorts, such as a value and `()`, the numbered value `m`, which is
    the value of the branch that runs. -/
def joinValSt (m : Nat) (p : Formula) (a b : SVal) :
    Option (List Formula × SVal × List Step) :=
  match joinVal m p a b with
  | some (hv, v) => some (hv, v, [])
  | none => do
    let ta ← a.asArg
    let tb ← b.asArg
    some ([], .val (.tmp m),
      [.hypV (.and (.imp p (.veq (.tmp m) ta)) (.imp (.not p) (.veq (.tmp m) tb)))])

/-- The step `s`, only when `q` holds: the steps of a branch of an `if`. -/
def guard (q : Formula) : Step → Step
  | .hyp h => .hyp (.imp q h)
  | .hypV h => .hypV (.imp q h)
  | .hypS h => .hypS (.imp q h)
  | .check c => .check (.imp q c)

/-- A step for each fact of `hs`. -/
def hyps (hs : List Formula) : List Step := hs.map .hyp

/-- The place of `x` in `fs`, with what `fs` gives for it. -/
def findFun : List (Var × Option Callable) → Var → Option (Nat × Option Callable)
  | [], _ => none
  | (y, o) :: fs, x =>
    if y == x then some (0, o) else (findFun fs x).map fun (i, o) => (i + 1, o)

/-- `p` after the steps `s`: a `∀` for each numbered integer, and a `∧` for each
    condition. -/
def wrap : List Step → Formula → Formula
  | [], p => p
  | .hyp h :: s, p => .forallInt h (wrap s p)
  | .hypV h :: s, p => .forallVal h (wrap s p)
  | .hypS h :: s, p => .forallStore h (wrap s p)
  | .check c :: s, p => .and c (wrap s p)

/-- The integers `outer` of a local function: the values in `σ` of the names `ys`. `none`
    if one of them isn't an integer. -/
def outerInts (σ : List (Var × SVal)) : List Var → Option (List Term)
  | [] => some []
  | y :: ys => match σ.lookup y with
    | some (.int t) => (outerInts σ ys).map (t :: ·)
    | _ => none

/-- The parameter of kind `k` that is the numbered entry `i`. -/
def ParamKind.sval : ParamKind → Nat → SVal
  | .int, i => .int (.tmp i)
  | .val, i => .val (.tmp i)

/-- The parameter of kind `k` that is the numbered entry `i`, as an argument. -/
def ParamKind.arg : ParamKind → Nat → VTerm
  | .int, i => .int (.tmp i)
  | .val, i => .tmp i

/-- The parameters of kinds `ks`, the numbered entries from `n` on, as arguments. -/
def paramArgs : Nat → List ParamKind → List VTerm
  | _, [] => []
  | n, k :: ks => k.arg n :: paramArgs (n + 1) ks

/-- `∀` over new parameters of kinds `ks`, around `p`. -/
def forallParams : List ParamKind → Formula → Formula
  | [], p => p
  | .int :: ks, p => .forallInt .tt (forallParams ks p)
  | .val :: ks, p => .forallVal .tt (forallParams ks p)

/-- The postcondition `2 * j + 2` of a local function on the arguments `ts`, then the
    result `v`. -/
def resPost (j : Nat) (ts : List VTerm) : SVal → Formula
  | .int t => .app (2 * j + 2) (ts ++ [.int t])
  | _ => .ff

/-- The postcondition `2 * j + 2` of a local function that reads the store: from the store
    `s` to the store `st` at the end, on the arguments `ts`, then the result `v`. -/
def stResPost (j : Nat) (s : STerm) (ts : List VTerm) : Option STerm → SVal → Formula
  | some s', v => match v.asArg with
    | some t => .appS (2 * j + 2) [s, s'] (ts ++ [t])
    | none => .ff
  | none, _ => .ff

/-- A function defined by `let rec`, such as a loop, as `vc` sees it. -/
structure LocalFn where
  /-- The number of its contract. -/
  spec : Nat
  /-- The names outside the function that its contract reads. They hold integers. -/
  outer : List Var
  /-- What each parameter holds. -/
  kinds : List ParamKind
  /-- The contract reads the store: the function runs where there are global variables. -/
  store : Bool := false
  /-- The kind of the result, if the contract reads the store. -/
  res : ResKind := .value
  deriving Repr, Inhabited

/-- What a call of `l` needs, for `arity` parameters and the outer integers `os`. -/
def LocalFn.callable (l : LocalFn) (arity : Nat) (os : List Term) : Callable :=
  ⟨arity, l.spec, os, l.store, if l.store then l.res else .int⟩

/-- The number of the first parameter of `l`, defined where the numbered entries go up to
    `n`: `n`, or `n + 1` after the store if `l` reads the store. -/
def LocalFn.firstParam (l : LocalFn) (n : Nat) : Nat := if l.store then n + 1 else n

/-- The store where the body of `l` starts: the numbered store `n` if `l` reads the store,
    else unknown. -/
def LocalFn.bodyStore (l : LocalFn) (n : Nat) : Option STerm :=
  if l.store then some (.tmp n) else none

/-- The check of the body of `l`, whose steps and value are `gb`, on the arguments `args`:
    for all arguments, the precondition gives the postcondition. If `l` reads the store,
    for all stores too, the numbered store `n`. -/
def LocalFn.bodyCheck (l : LocalFn) (n : Nat) (args : List VTerm) (gb : Gen) : Formula :=
  if l.store then
    .forallStore .tt (forallParams l.kinds (.imp (.appS (2 * l.spec + 1) [.tmp n] args)
      (wrap gb.steps (stResPost l.spec (.tmp n) args gb.store gb.val))))
  else
    forallParams l.kinds (.imp (.app (2 * l.spec + 1) args)
      (wrap gb.steps (resPost l.spec args gb.val)))

/-- The steps of the operation `o` on the store `s` that gives a value: `o` doesn't fail,
    and its value is the numbered value `m`. -/
def opSteps (s : STerm) (o : Formula.Op) (m : Nat) : List Step :=
  [.check (.ok s o), .hypV (.gives s o (.tmp m))]

/-- The steps of the operation `o` on values: `o` doesn't fail, and its value is the numbered
    value `m`. -/
def vopSteps (o : Formula.VOp) (m : Nat) : List Step :=
  [.check (.vok o), .hypV (.vgives o (.tmp m))]

/-- `some ()` if `b` holds, else `none`: a condition in the middle of a `do` block. -/
def need (b : Bool) : Option Unit := if b then some () else none

@[simp] theorem need_eq_some {b : Bool} {u : Unit} : need b = some u ↔ b = true := by
  cases b <;> simp [need]

mutual

/-- The steps and the value of `e`. `fs` has the name of each function of `Γ`, in order,
    with what a call needs if `e` can call it. `σ` gives the value of each name in scope.
    The numbered integers of `e` start at `n`. `locals` gives the contract of each function
    defined by `let rec`: its place in the contracts, and the names that it reads. `st` is
    the store before `e`, or `none` if the formula doesn't know it, as after a call. -/
def gen (locals : List (Var × LocalFn)) (fs : List (Var × Option Callable))
    (σ : List (Var × SVal)) (n : Nat) (st : Option STerm) : Expr → Option Gen
  | .int k => some ⟨[], .int (.lit k), st⟩
  | .bool b => some ⟨[], .bool (if b then .tt else .ff), st⟩
  | .unit => some ⟨[], .unit, st⟩
  | .var x =>
    match findFun fs x with
    | some (i, some c) => some ⟨[], .fn i c [] c.arity, st⟩
    | some (_, none) => none
    | none => (σ.lookup x).map fun s => ⟨[], s, st⟩
  | .binop op a b => do
    let ga ← gen locals fs σ n st a
    let gb ← gen locals fs σ (n + tmps ga.steps) ga.store b
    -- an operand that is a value, such as the head of a list, must be an integer
    let m := n + tmps ga.steps + tmps gb.steps
    let (sa, ia) := intArg m ga.val
    let (sb, ib) := intArg (m + tmps sa) gb.val
    let (c, v) ← binVal op ia ib
    return ⟨ga.steps ++ (gb.steps ++ (sa ++ (sb ++ [.check c]))), v, gb.store⟩
  | .nil => some ⟨[], .val .nil, st⟩
  | .cons a b => do
    let ga ← gen locals fs σ n st a
    let gb ← gen locals fs σ (n + tmps ga.steps) ga.store b
    let (c, v) ← consVal ga.val gb.val
    return ⟨ga.steps ++ (gb.steps ++ [.check c]), v, gb.store⟩
  | .listLen a => do
    let ga ← gen locals fs σ n st a
    let (c, v) ← lenVal ga.val
    return ⟨ga.steps ++ [.check c], v, ga.store⟩
  -- `match s with [] -> a | x :: xs -> b`: as `if s = [] then a else b`, where `b` first
  -- names the head and the tail of `s` with two numbered values
  | .matchList s a x xs b => do
    need ((findFun fs x).isNone && (findFun fs xs).isNone)
    let gs ← gen locals fs σ n st s
    let v ← gs.val.asList
    let cl ← listCond v
    let p := .veq v .nil
    let m := n + tmps gs.steps
    let ga ← gen locals fs σ m gs.store a
    let k := m + tmps ga.steps
    let gb ← gen locals fs ((xs, .val (.tmp (k + 1))) :: (x, .val (.tmp k)) :: σ) (k + 2)
      gs.store b
    let (hv, w) ← joinVal (k + 2 + tmps gb.steps) p ga.val gb.val
    let split := [.hypV .tt, .hypV (.veq v (.cons (.tmp k) (.tmp (k + 1))))]
    let js := joinSt (k + 2 + tmps gb.steps + hv.length) p ga.store gb.store
    return ⟨gs.steps ++ (.check cl :: (ga.steps.map (guard p) ++
      ((split ++ gb.steps).map (guard (.not p)) ++ (hyps hv ++ js.1)))), w, js.2⟩
  | .letin x a b =>
    -- the name of a function of `Γ` stays the name of that function
    if (findFun fs x).isSome then none else do
    let ga ← gen locals fs σ n st a
    let m := n + tmps ga.steps
    let (hx, sx) ← nameVal m ga.val
    let gb ← gen locals fs ((x, sx) :: σ) (m + hx.length) ga.store b
    return ⟨ga.steps ++ (hyps hx ++ gb.steps), gb.val, gb.store⟩
  | .ite c t e => do
    let gc ← gen locals fs σ n st c
    let p ← gc.val.asBool
    let gt ← gen locals fs σ (n + tmps gc.steps) gc.store t
    let ge ← gen locals fs σ (n + tmps gc.steps + tmps gt.steps) gc.store e
    -- a branch that gives an integer and one that gives a value: the value is an integer
    let k := n + tmps gc.steps + tmps gt.steps + tmps ge.steps
    let it := intArgIf (gt.val.mixed ge.val) k gt.val
    let ie := intArgIf (gt.val.mixed ge.val) (k + tmps it.1) ge.val
    let (hv, v, jv) ← joinValSt (k + tmps it.1 + tmps ie.1) p it.2 ie.2
    let js := joinSt (k + tmps it.1 + tmps ie.1 + hv.length + tmps jv) p gt.store ge.store
    return ⟨gc.steps ++ (gt.steps.map (guard p) ++ (ge.steps.map (guard (.not p)) ++
      (it.1.map (guard p) ++ (ie.1.map (guard (.not p)) ++ (hyps hv ++ (jv ++ js.1)))))),
      v, js.2⟩
  -- `raise e`: proved code never raises, so the run must not get here
  | .raise _ => some ⟨[.check .ff], .never, st⟩
  -- `try e with x -> h`: `e` must not raise, so `h` never runs
  | .tryw e _ _ => gen locals fs σ n st e
  | .assert c => do
    let gc ← gen locals fs σ n st c
    let p ← gc.val.asCond
    return ⟨gc.steps ++ [.check p], .unit, gc.store⟩
  -- `ref e`: the new reference is a numbered value
  | .ref _ e => do
    let ge ← gen locals fs σ n st e
    let s ← ge.store
    let o := .ref (← ge.val.asArg)
    let m := n + tmps ge.steps
    return ⟨ge.steps ++ opSteps s o m, .val (.tmp m), some (.after s o)⟩
  -- `!r`: the value in the cell is a numbered value
  | .deref r => do
    let gr ← gen locals fs σ n st r
    let s ← gr.store
    let o := .deref (← gr.val.asList)
    let m := n + tmps gr.steps
    return ⟨gr.steps ++ opSteps s o m, .val (.tmp m), some s⟩
  -- `r := e`: the cell of `r` holds the value of `e` in the store after
  | .assign r e => do
    let gr ← gen locals fs σ n st r
    let ge ← gen locals fs σ (n + tmps gr.steps) gr.store e
    let s ← ge.store
    let o := .assign (← gr.val.asList) (← ge.val.asArg)
    return ⟨gr.steps ++ (ge.steps ++ [.check (.ok s o)]), .unit, some (.after s o)⟩
  -- `Array.make k e`: the new array is a numbered value
  | .alloc _ k e => do
    let gk ← gen locals fs σ n st k
    let ge ← gen locals fs σ (n + tmps gk.steps) gk.store e
    let s ← ge.store
    let o := .alloc (← gk.val.asArg) (← ge.val.asArg)
    let m := n + tmps gk.steps + tmps ge.steps
    return ⟨gk.steps ++ (ge.steps ++ opSteps s o m), .val (.tmp m), some (.after s o)⟩
  -- `a.(i)`: the element is a numbered value
  | .get a i => do
    let ga ← gen locals fs σ n st a
    let gi ← gen locals fs σ (n + tmps ga.steps) ga.store i
    let s ← gi.store
    let o := .get (← ga.val.asList) (← gi.val.asArg)
    let m := n + tmps ga.steps + tmps gi.steps
    return ⟨ga.steps ++ (gi.steps ++ opSteps s o m), .val (.tmp m), some s⟩
  -- `a.(i) <- e`: the element `i` of `a` holds the value of `e` in the store after
  | .set a i e => do
    let ga ← gen locals fs σ n st a
    let gi ← gen locals fs σ (n + tmps ga.steps) ga.store i
    let ge ← gen locals fs σ (n + tmps ga.steps + tmps gi.steps) gi.store e
    let s ← ge.store
    let o := .set (← ga.val.asList) (← gi.val.asArg) (← ge.val.asArg)
    return ⟨ga.steps ++ (gi.steps ++ (ge.steps ++ [.check (.ok s o)])), .unit,
      some (.after s o)⟩
  -- `Array.length a`: the length is a numbered value
  | .len a => do
    let ga ← gen locals fs σ n st a
    let s ← ga.store
    let o := .len (← ga.val.asList)
    let m := n + tmps ga.steps
    return ⟨ga.steps ++ opSteps s o m, .val (.tmp m), some s⟩
  -- `C e`: the value is a numbered value
  | .ctor c e => do
    let ge ← gen locals fs σ n st e
    let o ← ge.val.ctorOp c
    let m := n + tmps ge.steps
    return ⟨ge.steps ++ [.hypV (.vgives o (.tmp m))], .val (.tmp m), ge.store⟩
  -- `match s with C x -> hit | _ -> miss`: as `if` on "`s` is `C` applied to a value",
  -- where `hit` first names that value with a numbered value
  | .ctorCase s c x hit miss => do
    need (findFun fs x).isNone
    let gs ← gen locals fs σ n st s
    let v ← gs.val.asList
    let p := .vok (.payload c v)
    let k := n + tmps gs.steps
    let gh ← gen locals fs ((x, .val (.tmp k)) :: σ) (k + 1) gs.store hit
    let gm ← gen locals fs σ (k + 1 + tmps gh.steps) gs.store miss
    let (hv, w) ← joinVal (k + 1 + tmps gh.steps + tmps gm.steps) p gh.val gm.val
    let split := [.hypV (.vgives (.payload c v) (.tmp k))]
    let js := joinSt (k + 1 + tmps gh.steps + tmps gm.steps + hv.length) p gh.store gm.store
    return ⟨gs.steps ++ (.check (.isCtor v) :: ((split ++ gh.steps).map (guard p) ++
      (gm.steps.map (guard (.not p)) ++ (hyps hv ++ js.1)))), w, js.2⟩
  -- `{e₀; ...; eₙ}`: the record of the elements of the list `Expr.ofList [e₀, ..., eₙ]`
  | .record es => do
    let gl ← genList locals fs σ n st es
    let m := n + tmps gl.steps
    return ⟨gl.steps ++ [.hypV (.vgives (.record (← gl.val.asList)) (.tmp m))], .val (.tmp m),
      gl.store⟩
  -- `e.i`: the field is a numbered value
  | .field e i => do
    let ge ← gen locals fs σ n st e
    let m := n + tmps ge.steps
    return ⟨ge.steps ++ vopSteps (.field i (← ge.val.asList)) m, .val (.tmp m), ge.store⟩
  -- `{e with i = w}`: the new record is a numbered value
  | .setField e i w => do
    let ge ← gen locals fs σ n st e
    let gw ← gen locals fs σ (n + tmps ge.steps) ge.store w
    let o := .setField i (← ge.val.asList) (← gw.val.asArg)
    let m := n + tmps ge.steps + tmps gw.steps
    return ⟨ge.steps ++ (gw.steps ++ vopSteps o m), .val (.tmp m), gw.store⟩
  -- the call of a function of `Γ`, one argument at a time. The formula doesn't know the
  -- store after a call, but for a function with global variables: the store after is the
  -- numbered store `m + 1`, and the result the numbered entry `m` (`ResKind.step`).
  -- A boolean result is the numbered integer `m`, true if it isn't `0`. Another value is
  -- the numbered value `m`.
  | .app f a => do
    let gf ← gen locals fs σ n st f
    let ga ← gen locals fs σ (n + tmps gf.steps) gf.store a
    let m := n + tmps gf.steps + tmps ga.steps
    match gf.val, ga.val.asArg with
    | .fn _ c ts 1, some t =>
      if c.store then
        ga.store.map fun s =>
          ⟨gf.steps ++ (ga.steps ++ [.check (.appS (2 * c.spec + 1) [s] (c.outer.map .int ++ ts ++ [t])),
            c.res.step, .hypS (.appS (2 * c.spec + 2) [s, .tmp (m + 1)]
              (c.outer.map .int ++ ts ++ [t, c.res.term m]))]),
            c.res.sval m, some (.tmp (m + 1))⟩
      else
      let args := c.outer.map .int ++ ts ++ [t]
      match c.res with
      | .int =>
        some ⟨gf.steps ++ (ga.steps ++ [.check (.app (2 * c.spec + 1) args),
          .hyp (.app (2 * c.spec + 2) (args ++ [.int (.tmp m)]))]), .int (.tmp m), none⟩
      | .bool =>
        some ⟨gf.steps ++ (ga.steps ++ [.check (.app (2 * c.spec + 1) args),
          .hyp (.app (2 * c.spec + 2) (args ++ [.bool (.tmp m)]))]),
          .bool (.not (.eq (.tmp m) (.lit 0))), none⟩
      | .value =>
        some ⟨gf.steps ++ (ga.steps ++ [.check (.app (2 * c.spec + 1) args),
          .hypV (.app (2 * c.spec + 2) (args ++ [.tmp m]))]), .val (.tmp m), none⟩
    | .fn i c ts (k + 2), some t =>
      some ⟨gf.steps ++ ga.steps, .fn i c (ts ++ [t]) (k + 1), ga.store⟩
    | _, _ => none
  -- a function defined by `let rec`, with its contract: the check of its body, then `e₂`,
  -- where calls of the function use the contract. The body starts from any store: the
  -- formula doesn't know it, or it is a new numbered store if the contract reads it.
  | .letrec f x b e₂ => do
    let l ← locals.lookup f
    let os ← outerInts σ l.outer
    let xs := x :: (splitLams b).1
    -- `f` and its parameters are new names
    need ((findFun fs f).isNone && (σ.lookup f).isNone &&
      xs.all fun z => z != f && (findFun fs z).isNone)
    -- one kind for each parameter
    need (l.kinds.length == xs.length)
    let fs' := (f, some (l.callable xs.length os)) :: fs
    let p := l.firstParam n
    let σx := (x, (l.kinds.headD .int).sval p) :: σ
    let gb ← (match b with
      | .lam .. => genFun locals fs' σx (p + 1) l.kinds.tail (l.bodyStore n) b
      | _ => gen locals fs' σx (p + 1) (l.bodyStore n) b)
    let ge ← gen locals fs' σ n st e₂
    need !ge.val.isFn
    return ⟨.check (l.bodyCheck n (os.map .int ++ paramArgs p l.kinds) gb) :: ge.steps, ge.val,
      ge.store⟩
  | _ => none

/-- The steps and the value of the body of `fun y -> e`, where `y` and the parameters of
    `e` are the numbered entries from `n` on, of the kinds `ks`. The body starts from the
    store `st`. -/
def genFun (locals : List (Var × LocalFn)) (fs : List (Var × Option Callable))
    (σ : List (Var × SVal)) (n : Nat) (ks : List ParamKind) (st : Option STerm) :
    Expr → Option Gen
  | .lam y e =>
    match e with
    | .lam .. => genFun locals fs ((y, (ks.headD .int).sval n) :: σ) (n + 1) ks.tail st e
    | _ => gen locals fs ((y, (ks.headD .int).sval n) :: σ) (n + 1) st e
  | _ => none

/-- The steps and the value of the list `Expr.ofList es`, as `gen` of `::` gives them
    (`genList_eq`). -/
def genList (locals : List (Var × LocalFn)) (fs : List (Var × Option Callable))
    (σ : List (Var × SVal)) (n : Nat) (st : Option STerm) : List Expr → Option Gen
  | [] => some ⟨[], .val .nil, st⟩
  | a :: as => do
    let ga ← gen locals fs σ n st a
    let gb ← genList locals fs σ (n + tmps ga.steps) ga.store as
    let (c, v) ← consVal ga.val gb.val
    return ⟨ga.steps ++ (gb.steps ++ [.check c]), v, gb.store⟩

end

/-- `genList` gives `gen` of the list `Expr.ofList es`. -/
theorem genList_eq {locals : List (Var × LocalFn)} {fs : List (Var × Option Callable)}
    {σ : List (Var × SVal)} : ∀ {n : Nat} {st : Option STerm} {es : List Expr},
      genList locals fs σ n st es = gen locals fs σ n st (Expr.ofList es)
  | _, _, [] => by simp [genList, gen]
  | _, _, a :: as => by simp only [genList, gen, Expr.ofList, genList_eq]

/-- The proof obligation of `e` for the postcondition `Q`: `e` runs without failure, and
    `Q` holds for its value. `ff` if `gen` doesn't cover `e`. `e` starts in the store
    `STerm.init`. -/
def vc (locals : List (Var × LocalFn)) (fs : List (Var × Option Callable))
    (σ : List (Var × SVal)) (n : Nat) (e : Expr) (Q : SVal → Formula) : Formula :=
  match gen locals fs σ n (some .init) e with
  | some g => wrap g.steps (Q g.val)
  | none => .ff

/-- The postcondition on an integer result: the predicate `0` holds on it. -/
def intPost : SVal → Formula
  | .int t => .app 0 [.int t]
  | _ => .ff

/-- `vc` for an integer result, where `post` holds on the store at the end and the result.
    A result that is a value, such as `!r`, is checked to be an integer and named as one. -/
def vcInt (locals : List (Var × LocalFn)) (fs : List (Var × Option Callable))
    (σ : List (Var × SVal)) (n : Nat) (e : Expr)
    (post : Option STerm → Term → Formula := fun _ t => .app 0 [.int t]) : Formula :=
  match gen locals fs σ n (some .init) e with
  | some g =>
    wrap (g.steps ++ (intArg (n + tmps g.steps) g.val).1)
      (match (intArg (n + tmps g.steps) g.val).2 with
       | .int t => post g.store t
       | _ => .ff)
  | none => .ff

/-- `vc` where `Q` also gets the store at the end, or `none` if it is unknown. If `int`, a
    result that is a value, such as `!r`, is checked to be an integer and named as one. -/
def vcSt (locals : List (Var × LocalFn)) (fs : List (Var × Option Callable))
    (σ : List (Var × SVal)) (n : Nat) (e : Expr) (Q : Option STerm → SVal → Formula)
    (int : Bool := false) : Formula :=
  match gen locals fs σ n (some .init) e with
  | some g =>
    wrap (g.steps ++ (intArgIf int (n + tmps g.steps) g.val).1)
      (Q g.store (intArgIf int (n + tmps g.steps) g.val).2)
  | none => .ff

/-- The postcondition, the predicate `0` of `spreds`, on the store `st` and the values `ts`.
    `ff` if `st` is unknown. -/
def stPost (ts : List VTerm) : Option STerm → Formula
  | some s => .appS 0 [s] ts
  | none => .ff

/-! ## Soundness -/

/-- The function that `c` calls. -/
def calleeFn : Callee → Option RecFun
  | .start g => some g
  | .after g .. => some g
  | .val _ => none

/-- The arguments that `c` got so far. -/
def calleeArgs : Callee → List Value
  | .after _ vs .. => vs
  | _ => []

/-- The number of arguments that `c` waits for. -/
def calleeLeft : Callee → Nat
  | .start g => g.rest.length + 1
  | .after _ _ _ _ ps => ps.length + 1
  | .val _ => 0

/-- The names of `σ` have the values that `σ` gives them, in `ρ` and `ρF`. -/
def Agree (σ : List (Var × SVal)) (ρ : Diva.Env) (ρF : Formula.Env) : Prop :=
  ∀ x s, σ.lookup x = some s → ∃ v, ρ.lookup x = some v ∧ s.Is ρF v

/-- Each value of `σ` only reads the first `k` numbered integers. -/
def SBelow (k : Nat) (σ : List (Var × SVal)) : Prop := ∀ p ∈ σ, p.2.Below k

/-- The predicates `P` and `Q` say what the contract `sp` says. A call can use them: `P`
    implies the precondition, and the postcondition gives an integer result where `Q`
    holds, on the arguments then the result. -/
def CallLink (P Q : List Value → Prop) (sp : FunSpec) : Prop :=
  (∀ vs μ, P vs → sp.pre vs μ) ∧
  (∀ vs μ v μ', P vs → sp.post vs μ v μ' → ∃ r, v = .int r ∧ Q (vs ++ [.int r]))

/-- `CallLink` for a function whose result is a value: `Q` holds on the arguments then the
    result. -/
def ValLink (P Q : List Value → Prop) (sp : FunSpec) : Prop :=
  (∀ vs μ, P vs → sp.pre vs μ) ∧ (∀ vs μ v μ', P vs → sp.post vs μ v μ' → Q (vs ++ [v]))

/-- `CallLink` for a function whose result is a boolean. -/
def BoolLink (P Q : List Value → Prop) (sp : FunSpec) : Prop :=
  (∀ vs μ, P vs → sp.pre vs μ) ∧
  (∀ vs μ v μ', P vs → sp.post vs μ v μ' → ∃ b, v = .bool b ∧ Q (vs ++ [.bool b]))

/-- The link of a contract whose result is of the kind `k`. -/
def ResKind.Link (k : ResKind) (P Q : List Value → Prop) (sp : FunSpec) : Prop :=
  match k with
  | .int => CallLink P Q sp
  | .bool => BoolLink P Q sp
  | .value => ValLink P Q sp

/-- The value `v` fits the kind `k`: an integer if `k` is `int`. -/
def ParamKind.Holds : ParamKind → Value → Prop
  | .int, v => ∃ n, v = .int n
  | .val, _ => True

/-- The values `vs` fit the kinds `ks`, one kind for each value. -/
def KindsHold : List ParamKind → List Value → Prop
  | [], [] => True
  | k :: ks, v :: vs => k.Holds v ∧ KindsHold ks vs
  | _, _ => False

/-- `CallLink`, and the body of the function can be checked against `P` and `Q`: the
    precondition gives arguments of the kinds `ks` where `P` holds, and `Q` gives the
    postcondition. -/
def BodyLink (ks : List ParamKind) (P Q : List Value → Prop) (sp : FunSpec) : Prop :=
  CallLink P Q sp ∧
  (∀ vs μ, sp.pre vs μ → KindsHold ks vs ∧ P vs) ∧
  (∀ vs μ r μ', P vs → Q (vs ++ [.int r]) → sp.post vs μ (.int r) μ')

/-- The precondition of `c` in `ρ`: the predicate `2 * c.spec + 1`, after `c.outer`. -/
def Callable.pre (c : Callable) (ρ : Formula.Env) (vs : List Value) : Prop :=
  ρ.preds (2 * c.spec + 1) ((c.outer.map (·.denote ρ)).map .int ++ vs)

/-- The postcondition of `c` in `ρ`: the predicate `2 * c.spec + 2`, after `c.outer`. -/
def Callable.post (c : Callable) (ρ : Formula.Env) (vs : List Value) : Prop :=
  ρ.preds (2 * c.spec + 2) ((c.outer.map (·.denote ρ)).map .int ++ vs)

/-- The precondition of `c` on a store: the predicate `2 * c.spec + 1` of `spreds`, after
    `c.outer`. -/
def Callable.spre (c : Callable) (ρ : Formula.Env) (μ : Store) (vs : List Value) : Prop :=
  ρ.spreds (2 * c.spec + 1) [μ] ((c.outer.map (·.denote ρ)).map .int ++ vs)

/-- The postcondition of `c` on two stores: the predicate `2 * c.spec + 2` of `spreds`, after
    `c.outer`. -/
def Callable.spost (c : Callable) (ρ : Formula.Env) (μ μ' : Store) (vs : List Value) : Prop :=
  ρ.spreds (2 * c.spec + 2) [μ, μ'] ((c.outer.map (·.denote ρ)).map .int ++ vs)

/-- `CallLink` for a contract that reads the store. -/
def StLink (P : Store → List Value → Prop) (Q : Store → Store → List Value → Prop)
    (sp : FunSpec) : Prop :=
  (∀ vs μ, P μ vs → sp.pre vs μ) ∧
  (∀ vs μ v μ', P μ vs → sp.post vs μ v μ' → Q μ μ' (vs ++ [v]))

/-- `StLink`, and the body of the function can be checked against `P` and `Q`: the
    precondition gives arguments of the kinds `ks` where `P` holds, and `Q` gives the
    postcondition. -/
def StBodyLink (ks : List ParamKind) (P : Store → List Value → Prop)
    (Q : Store → Store → List Value → Prop) (sp : FunSpec) : Prop :=
  StLink P Q sp ∧
  (∀ vs μ, sp.pre vs μ → KindsHold ks vs ∧ P μ vs) ∧
  (∀ vs μ v μ', P μ vs → Q μ μ' (vs ++ [v]) → sp.post vs μ v μ')

/-- The postcondition of `sp` holds only on results of the kind `k`. -/
def _root_.Diva.FunSpec.Gives (sp : FunSpec) : ResKind → Prop
  | .value => True
  | k => ∀ vs μ v μ', sp.post vs μ v μ' → k.Fits v

theorem _root_.Diva.FunSpec.Gives.fits {sp : FunSpec} {vs : List Value} {μ μ' : Store} {v : Value} :
    ∀ {k : ResKind}, sp.Gives k → sp.post vs μ v μ' → k.Fits v
  | .int, h, hp | .bool, h, hp => h _ _ _ _ hp
  | .value, _, _ => trivial

/-- The predicates of `c` in `ρ` say what the contract `sp` says. -/
def Callable.Link (c : Callable) (ρ : Formula.Env) (sp : FunSpec) : Prop :=
  if c.store then StLink (c.spre ρ) (c.spost ρ) sp ∧ sp.Gives c.res
  else c.res.Link (c.pre ρ) (c.post ρ) sp

/-- The names of `fs` are those of `Γ`. Each function that `fs` says can be called has
    its number of parameters and its closure in `ρ`, and its contract is the predicates
    of `c` in `ρF`. -/
def FunsOk (ρ : Diva.Env) (ρF : Formula.Env) : List RecFun → List (Var × Option Callable) → Prop
  | [], [] => True
  | g :: Γ, (x, o) :: fs => x = g.name ∧
      (match o with
       | some c => c.arity = g.rest.length + 1 ∧ ρ.lookup x = some g.clos ∧
           (∀ t ∈ c.outer, t.Below ρF.tmps.length) ∧ c.Link ρF g.spec
       | none => True) ∧
      FunsOk ρ ρF Γ fs
  | _, _ => False

/-- `c` is the value or the function that `s` stands for in `ρ`. A function comes with the
    link of its contract to its predicates. -/
def SVal.Of (Γ : List RecFun) (ρ : Formula.Env) (s : SVal) (c : Callee) : Prop :=
  match s with
  | .fn i f ts k => ∃ g, Γ[i]? = some g ∧ calleeFn c = some g ∧ calleeLeft c = k ∧
      calleeArgs c = ts.map (·.denote ρ) ∧
      (∀ t ∈ f.outer, t.Below ρ.tmps.length) ∧ f.Link ρ g.spec
  | _ => ∃ v, c = .val v ∧ s.Is ρ v

/-- The names `ys` hold the integers `os` in `ρ`. -/
def Lookups (ρ : Diva.Env) : List Var → List Int → Prop
  | [], [] => True
  | y :: ys, o :: os => ρ.lookup y = some (.int o) ∧ Lookups ρ ys os
  | _, _ => False

/-- `Lookups` gives one integer for each name. -/
theorem Lookups.length {ρ : Diva.Env} : ∀ {ys : List Var} {os : List Int}, Lookups ρ ys os →
    os.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [Lookups.length h]

/-- Each function `f` of `locals`, `l`, has a contract in `S`. Where the names `l.outer` hold
    the integers `os`, its contract is the predicates `2 * l.spec + 1` and `2 * l.spec + 2` of
    `ρF`, after `os`: those of `spreds` if `l` reads the store, else those of `preds`. -/
def LocalsOk (S : Contracts) (locals : List (Var × LocalFn)) (ρF : Formula.Env) :
    Prop :=
  ∀ f l, locals.lookup f = some l → ∃ c, S f = some c ∧
    ∀ E os, Lookups E l.outer os →
      if l.store then
        StBodyLink l.kinds (fun μ vs => ρF.spreds (2 * l.spec + 1) [μ] (os.map .int ++ vs))
          (fun μ μ' vs => ρF.spreds (2 * l.spec + 2) [μ, μ'] (os.map .int ++ vs)) (c E) ∧
        (c E).Gives l.res
      else
        BodyLink l.kinds (fun vs => ρF.preds (2 * l.spec + 1) (os.map .int ++ vs))
          (fun vs => ρF.preds (2 * l.spec + 2) (os.map .int ++ vs)) (c E)
/-- `ns` are integers for the facts `hs`, from `ρ`, and each fact holds. -/
def HypsHold : List Formula → Formula.Env → List Int → Prop
  | [], _, [] => True
  | h :: hs, ρ, n :: ns => h.denote (ρ.push n) ∧ HypsHold hs (ρ.push n) ns
  | _, _, _ => False

/-- The facts `hs`, from the numbered integer `k` on: each one reads the integers before
    it and its own, and some integer makes it true. -/
def HypsOk : Nat → List Formula → Prop
  | _, [] => True
  | k, h :: hs => h.Below (k + 1) ∧
      (∀ ρ : Formula.Env, ρ.tmps.length = k → ∃ n, h.denote (ρ.push n)) ∧ HypsOk (k + 1) hs

/-! ### Numbered integers added at the end -/

theorem pushAll_nil (ρ : Formula.Env) : ρ.pushAll [] = ρ := by
  simp [Formula.Env.pushAll]

theorem pushAll_append (ρ : Formula.Env) (a b : List Slot) :
    (ρ.pushAll a).pushAll b = ρ.pushAll (a ++ b) := by
  simp [Formula.Env.pushAll, List.append_assoc]

theorem push_pushAll (ρ : Formula.Env) (n : Int) (ns : List Slot) :
    (ρ.push n).pushAll ns = ρ.pushAll (.int n :: ns) := by
  simp [Formula.Env.push, pushAll_append]

theorem pushV_pushAll (ρ : Formula.Env) (v : Value) (ns : List Slot) :
    (ρ.pushV v).pushAll ns = ρ.pushAll (v :: ns) := by
  simp [Formula.Env.pushV, pushAll_append]

theorem pushS_pushAll (ρ : Formula.Env) (μ : Store) (ns : List Slot) :
    (ρ.pushS μ).pushAll ns = ρ.pushAll (.store μ :: ns) := by
  simp [Formula.Env.pushS, pushAll_append]

theorem length_pushV (ρ : Formula.Env) (v : Value) :
    (ρ.pushV v).tmps.length = ρ.tmps.length + 1 := by
  simp [Formula.Env.pushV, Formula.Env.pushAll]

theorem length_pushS (ρ : Formula.Env) (μ : Store) :
    (ρ.pushS μ).tmps.length = ρ.tmps.length + 1 := by
  simp [Formula.Env.pushS, Formula.Env.pushAll]

theorem length_pushAll (ρ : Formula.Env) (ns : List Slot) :
    (ρ.pushAll ns).tmps.length = ρ.tmps.length + ns.length := by
  simp [Formula.Env.pushAll]

theorem length_push (ρ : Formula.Env) (n : Int) :
    (ρ.push n).tmps.length = ρ.tmps.length + 1 := by
  simp [Formula.Env.push, length_pushAll]

theorem SVal.Below.mono {k l : Nat} (hkl : k ≤ l) : ∀ {s : SVal}, s.Below k → s.Below l
  | .int _, h => Term.Below.mono hkl h
  | .bool _, h => Formula.Below.mono hkl h
  | .unit, _ => trivial
  | .val _, h => VTerm.Below.mono hkl h
  | .fn .., h => fun t ht => (h t ht).mono hkl
  | .never, _ => trivial

/-- The terms `ts` keep their values when numbered integers come after. -/
theorem map_denote_pushAll {ρ : Formula.Env} (ns : List Slot) {ts : List Term}
    (h : ∀ t ∈ ts, t.Below ρ.tmps.length) :
    ts.map (·.denote (ρ.pushAll ns)) = ts.map (·.denote ρ) :=
  List.map_congr_left fun t ht => Term.denote_pushAll ρ ns (h t ht)

/-- Integer terms, as value terms, denote their integers. -/
theorem map_int_denote (ρ : Formula.Env) (ts : List Term) :
    (ts.map VTerm.int).map (·.denote ρ) = (ts.map (·.denote ρ)).map Value.int := by
  simp [List.map_map, Function.comp_def, VTerm.denote]

/-- The value terms `ts` keep their values when numbered values come after. -/
theorem map_vdenote_pushAll {ρ : Formula.Env} (ns : List Slot) {ts : List VTerm}
    (h : ∀ t ∈ ts, t.Below ρ.tmps.length) :
    ts.map (·.denote (ρ.pushAll ns)) = ts.map (·.denote ρ) :=
  List.map_congr_left fun t ht => VTerm.denote_pushAll ρ ns (h t ht)

theorem SVal.is_pushAll {ρ : Formula.Env} (ns : List Slot) {v : Value} :
    ∀ {s : SVal}, s.Below ρ.tmps.length → (s.Is (ρ.pushAll ns) v ↔ s.Is ρ v)
  | .int _, h => by simp only [SVal.Is, Term.denote_pushAll ρ ns h]
  | .bool _, h => by simp only [SVal.Is, Formula.denote_pushAll ns ρ h]
  | .unit, _ => Iff.rfl
  | .val _, h => by simp only [SVal.Is, VTerm.denote_pushAll ρ ns h]
  | .fn .., _ => Iff.rfl
  | .never, _ => Iff.rfl

/-- A value that `lookup` finds is in the list. -/
theorem lookup_mem : ∀ {σ : List (Var × SVal)} {x : Var} {s : SVal},
    σ.lookup x = some s → ∃ y, (y, s) ∈ σ
  | [], _, _, h => by simp at h
  | (y, t) :: σ, x, s, h => by
    simp only [List.lookup] at h
    split at h
    · cases h
      exact ⟨y, List.mem_cons_self ..⟩
    · obtain ⟨z, hz⟩ := lookup_mem h
      exact ⟨z, List.mem_cons_of_mem _ hz⟩

theorem Agree.pushAll {σ : List (Var × SVal)} {ρ : Diva.Env} {ρF : Formula.Env}
    (h : Agree σ ρ ρF) (hσ : SBelow ρF.tmps.length σ) (ns : List Slot) :
    Agree σ ρ (ρF.pushAll ns) := by
  intro x s hs
  obtain ⟨v, hv, his⟩ := h x s hs
  obtain ⟨y, hy⟩ := lookup_mem hs
  exact ⟨v, hv, (SVal.is_pushAll ns (hσ _ hy)).mpr his⟩

/-- The predicates of `c` keep their meaning when numbered integers come after. -/
theorem Callable.pre_pushAll {c : Callable} {ρ : Formula.Env} (ns : List Slot)
    (h : ∀ t ∈ c.outer, t.Below ρ.tmps.length) : c.pre (ρ.pushAll ns) = c.pre ρ := by
  funext ms
  simp only [Callable.pre, map_denote_pushAll ns h]
  rfl

theorem Callable.post_pushAll {c : Callable} {ρ : Formula.Env} (ns : List Slot)
    (h : ∀ t ∈ c.outer, t.Below ρ.tmps.length) : c.post (ρ.pushAll ns) = c.post ρ := by
  funext ms
  simp only [Callable.post, map_denote_pushAll ns h]
  rfl

theorem Callable.spre_pushAll {c : Callable} {ρ : Formula.Env} (ns : List Slot)
    (h : ∀ t ∈ c.outer, t.Below ρ.tmps.length) : c.spre (ρ.pushAll ns) = c.spre ρ := by
  funext μ ms
  simp only [Callable.spre, map_denote_pushAll ns h]
  rfl

theorem Callable.spost_pushAll {c : Callable} {ρ : Formula.Env} (ns : List Slot)
    (h : ∀ t ∈ c.outer, t.Below ρ.tmps.length) : c.spost (ρ.pushAll ns) = c.spost ρ := by
  funext μ μ' ms
  simp only [Callable.spost, map_denote_pushAll ns h]
  rfl

theorem Callable.link_pushAll {c : Callable} {ρ : Formula.Env} (ns : List Slot) {sp : FunSpec}
    (h : ∀ t ∈ c.outer, t.Below ρ.tmps.length) : c.Link (ρ.pushAll ns) sp = c.Link ρ sp := by
  simp only [Callable.Link, Callable.pre_pushAll ns h, Callable.post_pushAll ns h,
    Callable.spre_pushAll ns h, Callable.spost_pushAll ns h]

/-- `LocalsOk` reads only the predicates, which `pushAll` keeps. -/
theorem LocalsOk.pushAll {S : Contracts} {locals : List (Var × LocalFn)}
    {ρ : Formula.Env} (h : LocalsOk S locals ρ) (ns : List Slot) :
    LocalsOk S locals (ρ.pushAll ns) := h

/-- `FunsOk` stays true when numbered integers come after. -/
theorem FunsOk.pushAll {ρ : Diva.Env} {ρF : Formula.Env} (ns : List Slot) :
    ∀ {Γ : List RecFun} {fs : List (Var × Option Callable)}, FunsOk ρ ρF Γ fs →
      FunsOk ρ (ρF.pushAll ns) Γ fs
  | [], [], _ => trivial
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | _ :: _, (_, none) :: _, ⟨hx, _, hfs⟩ => ⟨hx, trivial, FunsOk.pushAll ns hfs⟩
  | _ :: _, (_, some c) :: _, ⟨hx, ⟨hk, hl, hb, hc⟩, hfs⟩ => by
    refine ⟨hx, ⟨hk, hl, ?_, ?_⟩, FunsOk.pushAll ns hfs⟩
    · intro t ht
      rw [length_pushAll]
      exact (hb t ht).mono (Nat.le_add_right _ _)
    · rw [Callable.link_pushAll ns hb]
      exact hc

theorem SBelow.mono {k l : Nat} (hkl : k ≤ l) {σ : List (Var × SVal)} (h : SBelow k σ) :
    SBelow l σ :=
  fun p hp => (h p hp).mono hkl

/-- A name and its value, in front of `σ`, `ρ`. -/
theorem Agree.cons {σ : List (Var × SVal)} {ρ : Diva.Env} {ρF : Formula.Env} {x : Var}
    {s : SVal} {v : Value} (h : Agree σ ρ ρF) (hx : s.Is ρF v) :
    Agree ((x, s) :: σ) ((x, v) :: ρ) ρF := by
  intro y t ht
  by_cases hyx : (y == x) = true
  · simp only [List.lookup, hyx, Option.some.injEq] at ht ⊢
    subst ht
    exact ⟨v, rfl, hx⟩
  · simp only [List.lookup, hyx] at ht ⊢
    exact h y t ht

theorem SBelow.cons {k : Nat} {σ : List (Var × SVal)} {x : Var} {s : SVal}
    (hs : s.Below k) (h : SBelow k σ) : SBelow k ((x, s) :: σ) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hs
  · exact h p hp

/-! ### Values and functions -/

/-- A value that isn't a function stands for `.val v`. -/
theorem SVal.of_val {Γ : List RecFun} {ρ : Formula.Env} {v : Value} :
    ∀ {s : SVal}, s.Is ρ v → s.Of Γ ρ (.val v)
  | .int _, h | .bool _, h | .unit, h | .val _, h => ⟨v, rfl, h⟩
  | .fn .., h => h.elim
  | .never, h => h.elim

/-- What a value that isn't a function stands for. -/
theorem SVal.of_not_fn {Γ : List RecFun} {ρ : Formula.Env} {c : Callee} {s : SVal}
    (h : s.Of Γ ρ c) (hs : ∀ i c ts k, s ≠ .fn i c ts k) : ∃ v, c = .val v ∧ s.Is ρ v := by
  cases s with
  | fn i c ts k => exact (hs i c ts k rfl).elim
  | int _ | bool _ | unit | val _ | never => exact h

theorem binVal_not_fn {op : BinOp} {a b : SVal} {x : Formula × SVal}
    (h : binVal op a b = some x) : (∀ i c ts k, a ≠ .fn i c ts k) ∧ ∀ i c ts k, b ≠ .fn i c ts k := by
  constructor
  · rintro i c ts k rfl
    cases op <;> cases b <;> simp [binVal] at h
  · rintro i c ts k rfl
    cases op <;> cases a <;> simp [binVal] at h

theorem joinVal_not_fn {m : Nat} {p : Formula} {a b : SVal} {x : List Formula × SVal}
    (h : joinVal m p a b = some x) : (∀ i c ts k, a ≠ .fn i c ts k) ∧ ∀ i c ts k, b ≠ .fn i c ts k := by
  constructor
  · rintro i c ts k rfl
    cases b <;> simp [joinVal, SVal.isFn] at h
  · rintro i c ts k rfl
    cases a <;> simp [joinVal, SVal.isFn] at h

theorem nameVal_not_fn {m : Nat} {s : SVal} {x : List Formula × SVal}
    (h : nameVal m s = some x) : ∀ i c ts k, s ≠ .fn i c ts k := by
  rintro i c ts k rfl
  simp [nameVal] at h

/-! ### The functions of `Γ` -/

/-- A function of `fs` that can be called is the first function of `Γ` with its name. -/
theorem findFun_some {ρ : Diva.Env} {ρF : Formula.Env} {x : Var} :
    ∀ {Γ : List RecFun} {fs : List (Var × Option Callable)} {i : Nat} {c : Callable},
      FunsOk ρ ρF Γ fs → findFun fs x = some (i, some c) →
      ∃ g, Γ[i]? = some g ∧ Γ.find? (·.name == x) = some g ∧ c.arity = g.rest.length + 1 ∧
        ρ.lookup x = some g.clos ∧ (∀ t ∈ c.outer, t.Below ρF.tmps.length) ∧
        c.Link ρF g.spec
  | [], [], _, _, _, h => by simp [findFun] at h
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim
  | g :: Γ, (y, o) :: fs, i, c, ⟨hy, ho, hfs⟩, h => by
    subst hy
    simp only [findFun] at h
    split at h
    case isTrue hx =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hk, hl, hb, hc⟩ := ho
      exact ⟨g, rfl, by simp [hx], hk, by rw [← beq_iff_eq.mp hx]; exact hl, hb, hc⟩
    case isFalse hx =>
      simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨j, o', hj, rfl, rfl⟩ := h
      obtain ⟨g', hg', hf, hk, hl, hb, hc⟩ := findFun_some hfs hj
      exact ⟨g', hg', by simp [hx, hf], hk, hl, hb, hc⟩

/-- A name that isn't in `fs` isn't the name of a function of `Γ`. -/
theorem findFun_none {ρ : Diva.Env} {ρF : Formula.Env} {x : Var} :
    ∀ {Γ : List RecFun} {fs : List (Var × Option Callable)}, FunsOk ρ ρF Γ fs →
      findFun fs x = none → Γ.find? (·.name == x) = none
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim
  | g :: Γ, (y, o) :: fs, ⟨hy, _, hfs⟩, h => by
    subst hy
    simp only [findFun] at h
    split at h
    case isTrue => cases h
    case isFalse hx =>
      simp only [Option.map_eq_none_iff] at h
      simp [hx, findFun_none hfs h]

/-- A name that isn't in `fs`, in front of `ρ`, leaves the functions of `Γ` as they are. -/
theorem FunsOk.cons {ρ : Diva.Env} {ρF : Formula.Env} {x : Var} {v : Value} :
    ∀ {Γ : List RecFun} {fs : List (Var × Option Callable)}, FunsOk ρ ρF Γ fs →
      findFun fs x = none → FunsOk ((x, v) :: ρ) ρF Γ fs
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim
  | g :: Γ, (y, o) :: fs, ⟨hy, ho, hfs⟩, h => by
    simp only [findFun] at h
    split at h
    case isTrue => cases h
    case isFalse hx =>
      simp only [Option.map_eq_none_iff] at h
      refine ⟨hy, ?_, FunsOk.cons hfs h⟩
      cases o with
      | none => trivial
      | some c =>
        have hxy : (y == x) = false := by simpa using hx
        obtain ⟨hk, hl, hb, hc⟩ := ho
        exact ⟨hk, by simp only [List.lookup, hxy]; exact hl, hb, hc⟩

/-! ### Calls -/

/-- A call on `va` that leaves more parameters: `K` holds for the function after `va`. -/
theorem step_next {g : RecFun} {c : Callee} {k : Nat} {va : Value} {K : CPost} {μ : Store}
    (hf : calleeFn c = some g) (hl : calleeLeft c = k + 2)
    (h : ∀ c', calleeFn c' = some g → calleeLeft c' = k + 1 →
      calleeArgs c' = calleeArgs c ++ [va] → K c' μ) : c.step va K μ := by
  cases c with
  | start g' =>
    simp only [calleeFn, Option.some.injEq] at hf
    subst hf
    simp only [calleeLeft] at hl
    obtain ⟨p, ps, hps⟩ : ∃ p ps, g'.rest = p :: ps := by
      cases hr : g'.rest with
      | nil => simp [hr] at hl
      | cons p ps => exact ⟨p, ps, rfl⟩
    simp only [Callee.step, hps, RecFun.stepResult]
    exact h _ rfl (by simp [calleeLeft, hps] at hl ⊢; omega) rfl
  | after g' vs E p ps =>
    simp only [calleeFn, Option.some.injEq] at hf
    subst hf
    simp only [calleeLeft] at hl
    cases ps with
    | nil => simp at hl
    | cons p' ps' =>
      simp only [Callee.step, RecFun.stepResult]
      exact h _ rfl (by simp [calleeLeft] at hl ⊢; omega) rfl
  | val _ => simp [calleeFn] at hf

/-- A call on `va`, the last argument: the precondition holds, and the postcondition
    gives `K`. -/
theorem step_last {g : RecFun} {c : Callee} {va : Value} {K : CPost} {μ : Store}
    (hf : calleeFn c = some g) (hl : calleeLeft c = 1)
    (hpre : g.spec.pre (calleeArgs c ++ [va]) μ)
    (hpost : ∀ v μ', g.spec.post (calleeArgs c ++ [va]) μ v μ' → K (.val v) μ') :
    c.step va K μ := by
  cases c with
  | start g' =>
    simp only [calleeFn, Option.some.injEq] at hf
    subst hf
    simp only [calleeLeft, Nat.add_eq_right, List.length_eq_zero_iff] at hl
    simp only [Callee.step, hl, RecFun.stepResult]
    exact ⟨hpre, hpost⟩
  | after g' vs E p ps =>
    simp only [calleeFn, Option.some.injEq] at hf
    subst hf
    simp only [calleeLeft, Nat.add_eq_right, List.length_eq_zero_iff] at hl
    subst hl
    simp only [Callee.step, RecFun.stepResult]
    exact ⟨hpre, hpost⟩
  | val _ => simp [calleeFn] at hf

/-! ### Steps -/

theorem wrap_append (a b : List Step) (p : Formula) : wrap (a ++ b) p = wrap a (wrap b p) := by
  induction a with
  | nil => rfl
  | cons s a ih => cases s <;> simp [wrap, ih]

theorem tmps_append (a b : List Step) : tmps (a ++ b) = tmps a + tmps b := by
  induction a with
  | nil => simp [tmps]
  | cons s a ih => cases s <;> simp [tmps, ih] <;> omega

theorem tmps_guard (q : Formula) (s : List Step) : tmps (s.map (guard q)) = tmps s := by
  induction s with
  | nil => rfl
  | cons s ss ih => cases s <;> simp [tmps, guard, ih]

theorem tmps_hyps (hs : List Formula) : tmps (hyps hs) = hs.length := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [hyps, List.map_cons, tmps, List.length_cons] at *
    rw [ih]

/-- The steps of the branch taken: `q` holds, so each guarded step is the step. -/
theorem wrap_guard_true {q p : Formula} :
    ∀ {s : List Step} {ρ : Formula.Env}, q.Below ρ.tmps.length → q.denote ρ →
      (wrap (s.map (guard q)) p).denote ρ → (wrap s p).denote ρ
  | [], _, _, _, h => h
  | .hyp _ :: s, ρ, hb, hq, h => fun n hn => by
    have hq' : q.denote (ρ.push n) := (Formula.denote_pushAll [.int n] ρ hb).mpr hq
    exact wrap_guard_true (by rw [length_push]; exact hb.mono (Nat.le_succ _)) hq'
      (h n fun _ => hn)
  | .hypV _ :: s, ρ, hb, hq, h => fun v hv => by
    have hq' : q.denote (ρ.pushV v) := (Formula.denote_pushAll [v] ρ hb).mpr hq
    exact wrap_guard_true (by rw [length_pushV]; exact hb.mono (Nat.le_succ _)) hq'
      (h v fun _ => hv)
  | .hypS _ :: s, ρ, hb, hq, h => fun μ hμ => by
    have hq' : q.denote (ρ.pushS μ) := (Formula.denote_pushAll [.store μ] ρ hb).mpr hq
    exact wrap_guard_true (by rw [length_pushS]; exact hb.mono (Nat.le_succ _)) hq'
      (h μ fun _ => hμ)
  | .check _ :: s, ρ, hb, hq, ⟨hc, h⟩ => ⟨hc hq, wrap_guard_true hb hq h⟩

/-- The steps of the branch not taken: `q` doesn't hold, so each guarded step holds. -/
theorem wrap_guard_false {q p : Formula} :
    ∀ {s : List Step} {ρ : Formula.Env}, q.Below ρ.tmps.length → ¬ q.denote ρ →
      (wrap (s.map (guard q)) p).denote ρ →
      ∃ ns, ns.length = tmps s ∧ p.denote (ρ.pushAll ns)
  | [], ρ, _, _, h => ⟨[], rfl, by rw [pushAll_nil]; exact h⟩
  | .hyp _ :: s, ρ, hb, hq, h => by
    have hq' : ¬ q.denote (ρ.push 0) := fun h' => hq ((Formula.denote_pushAll [.int 0] ρ hb).mp h')
    obtain ⟨ns, hns, hp⟩ := wrap_guard_false (by rw [length_push]; exact hb.mono (Nat.le_succ _))
      hq' (h 0 fun h' => (hq' h').elim)
    exact ⟨.int 0 :: ns, by simp [tmps, hns], by rw [← push_pushAll]; exact hp⟩
  | .hypV _ :: s, ρ, hb, hq, h => by
    have hq' : ¬ q.denote (ρ.pushV .unit) := fun h' =>
      hq ((Formula.denote_pushAll [.val .unit] ρ hb).mp h')
    obtain ⟨ns, hns, hp⟩ := wrap_guard_false (by rw [length_pushV]; exact hb.mono (Nat.le_succ _))
      hq' (h .unit fun h' => (hq' h').elim)
    exact ⟨.val .unit :: ns, by simp [tmps, hns], by rw [← pushV_pushAll]; exact hp⟩
  | .hypS _ :: s, ρ, hb, hq, h => by
    have hq' : ¬ q.denote (ρ.pushS []) := fun h' =>
      hq ((Formula.denote_pushAll [.store []] ρ hb).mp h')
    obtain ⟨ns, hns, hp⟩ := wrap_guard_false (by rw [length_pushS]; exact hb.mono (Nat.le_succ _))
      hq' (h [] fun h' => (hq' h').elim)
    exact ⟨.store [] :: ns, by simp [tmps, hns], by rw [← pushS_pushAll]; exact hp⟩
  | .check _ :: s, ρ, hb, hq, ⟨_, h⟩ => by
    obtain ⟨ns, hns, hp⟩ := wrap_guard_false (s := s) hb hq h
    exact ⟨ns, by simp [tmps, hns], hp⟩

/-- Integers for the facts `hs` give `p` after them. -/
theorem wrap_hyps {p : Formula} :
    ∀ {hs : List Formula} {ρ : Formula.Env} {ns : List Int},
      (wrap (hyps hs) p).denote ρ → HypsHold hs ρ ns → p.denote (ρ.pushAll (ns.map .int))
  | [], ρ, [], h, _ => by rw [List.map_nil, pushAll_nil]; exact h
  | _ :: _, ρ, n :: ns, h, ⟨hn, hns⟩ => by
    rw [List.map_cons, ← push_pushAll]
    exact wrap_hyps (h n hn) hns
  | [], _, _ :: _, _, hh | _ :: _, _, [], _, hh => hh.elim

theorem HypsHold.length : ∀ {hs : List Formula} {ρ : Formula.Env} {ns : List Int},
    HypsHold hs ρ ns → ns.length = hs.length
  | [], _, [], _ => rfl
  | _ :: _, _, _ :: _, ⟨_, h⟩ => by simp [HypsHold.length h]

/-- Facts that some integers make true have integers. -/
theorem HypsOk.hold : ∀ {hs : List Formula} {k : Nat} {ρ : Formula.Env},
    HypsOk k hs → ρ.tmps.length = k → ∃ ns, HypsHold hs ρ ns
  | [], _, _, _, _ => ⟨[], trivial⟩
  | _ :: _, k, ρ, ⟨_, hsat, hok⟩, hk => by
    obtain ⟨n, hn⟩ := hsat ρ hk
    obtain ⟨ns, hns⟩ := HypsOk.hold (k := k + 1) (ρ := ρ.push n) hok (by rw [length_push, hk])
    exact ⟨n :: ns, hn, hns⟩

/-! ### The facts of `nameVal`, `joinVal` and `binVal` -/

theorem tmp_push (ρ : Formula.Env) (n : Int) :
    (Term.tmp ρ.tmps.length).denote (ρ.push n) = n := by
  simp [Term.denote, Formula.Env.push, Formula.Env.pushAll, toInt]

/-- `tmp_push`, with `push` unfolded. -/
theorem tmp_pushAll (ρ : Formula.Env) (n : Int) :
    (Term.tmp ρ.tmps.length).denote (ρ.pushAll [.int n]) = n :=
  tmp_push ρ n

theorem isTrue_push (ρ : Formula.Env) (n : Int) :
    (isTrue ρ.tmps.length).denote (ρ.push n) ↔ n ≠ 0 := by
  show ¬ (Term.tmp _).denote (ρ.push n) = (Term.lit 0).denote (ρ.push n) ↔ _
  rw [tmp_push]
  rfl

/-- `true` stands for `1`, `false` for `0`. -/
def ofBool (b : Prop) [Decidable b] : Int := if b then 1 else 0

theorem nameVal_ok {m : Nat} {s : SVal} {hx : List Formula} {sx : SVal}
    (h : nameVal m s = some (hx, sx)) (hs : s.Below m) :
    HypsOk m hx ∧ sx.Below (m + hx.length) := by
  cases s with
  | int t =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨⟨Nat.lt_succ_self m, hs.mono (Nat.le_succ m)⟩, ?_, trivial⟩, Nat.lt_succ_self m⟩
    intro ρ hρ
    refine ⟨t.denote ρ, ?_⟩
    subst hρ
    simp only [Formula.denote, tmp_push]
    exact (Term.denote_pushAll ρ _ hs).symm
  | bool p =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨⟨⟨Nat.lt_succ_self m, trivial⟩, hs.mono (Nat.le_succ m)⟩, ?_, trivial⟩,
      ⟨Nat.lt_succ_self m, trivial⟩⟩
    intro ρ hρ
    subst hρ
    classical
    refine ⟨ofBool (p.denote ρ), ?_⟩
    simp only [Formula.denote, Formula.denote_pushAll _ ρ hs, Formula.Env.push] at *
    rw [show (isTrue ρ.tmps.length).denote (ρ.pushAll [.int (ofBool (p.denote ρ))]) ↔ _ from
      isTrue_push ρ _]
    by_cases hp : p.denote ρ <;> simp [ofBool, hp]
  | unit =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨trivial, trivial⟩
  | val _ =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨trivial, hs⟩
  | fn | never => simp [nameVal] at h

theorem nameVal_sound {ρ : Formula.Env} {s : SVal} {v : Value} {hx : List Formula}
    {sx : SVal} {ns : List Int} (h : nameVal ρ.tmps.length s = some (hx, sx))
    (hs : s.Below ρ.tmps.length) (hh : HypsHold hx ρ ns)
    (hv : s.Is ρ v) : sx.Is (ρ.pushAll (ns.map .int)) v := by
  cases s with
  | int t =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨n, rfl⟩ : ∃ n, ns = [n] := by
      cases ns with
      | nil => exact hh.elim
      | cons n ns => cases ns with
        | nil => exact ⟨n, rfl⟩
        | cons _ _ => exact hh.2.elim
    have hn : n = t.denote ρ := by
      have h1 := hh.1
      simp only [Formula.denote, tmp_push] at h1
      rw [h1]
      exact Term.denote_pushAll ρ _ hs
    show v = .int ((Term.tmp ρ.tmps.length).denote (ρ.pushAll [.int n]))
    rw [show (Term.tmp ρ.tmps.length).denote (ρ.pushAll [.int n]) = n from tmp_push ρ n, hn]
    exact hv
  | bool p =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨n, rfl⟩ : ∃ n, ns = [n] := by
      cases ns with
      | nil => exact hh.elim
      | cons n ns => cases ns with
        | nil => exact ⟨n, rfl⟩
        | cons _ _ => exact hh.2.elim
    have hn := hh.1
    simp only [Formula.denote, Formula.Env.push] at hn
    rw [Formula.denote_pushAll _ ρ hs] at hn
    obtain ⟨b, rfl, hb⟩ := hv
    exact ⟨b, rfl, hb.trans hn.symm⟩
  | unit =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases ns with
    | nil => rw [List.map_nil, pushAll_nil]; exact hv
    | cons _ _ => exact hh.elim
  | val _ =>
    simp only [nameVal, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases ns with
    | nil => rw [List.map_nil, pushAll_nil]; exact hv
    | cons _ _ => exact hh.elim
  | fn | never => exact hv.elim

/-- The integer of one fact. -/
theorem HypsHold.single {f : Formula} {ρ : Formula.Env} {ns : List Int}
    (h : HypsHold [f] ρ ns) : ∃ n, ns = [n] ∧ f.denote (ρ.push n) := by
  match ns, h with
  | [n], ⟨hf, _⟩ => exact ⟨n, rfl, hf⟩

/-- `joinVal` when the first branch raises: the value of the second branch. -/
theorem joinVal_never_left {m : Nat} {p : Formula} {b : SVal} {hv : List Formula} {v : SVal}
    (h : joinVal m p .never b = some (hv, v)) : hv = [] ∧ v = b := by
  cases b <;> simp [joinVal, SVal.isFn] at h <;> exact ⟨h.1, h.2.symm⟩

/-- `joinVal` when the second branch raises: the value of the first branch. -/
theorem joinVal_never_right {m : Nat} {p : Formula} {a : SVal} {hv : List Formula} {v : SVal}
    (h : joinVal m p a .never = some (hv, v)) : hv = [] ∧ v = a := by
  cases a <;> simp [joinVal, SVal.isFn] at h <;> exact ⟨h.1, h.2.symm⟩

theorem joinVal_ok {m : Nat} {p : Formula} {a b : SVal} {hv : List Formula} {v : SVal}
    (h : joinVal m p a b = some (hv, v)) (hp : p.Below m) (ha : a.Below m) (hb : b.Below m) :
    HypsOk m hv ∧ v.Below (m + hv.length) := by
  -- a branch that raises: the value of the other branch
  by_cases hna : a = .never
  · subst hna
    obtain ⟨rfl, rfl⟩ := joinVal_never_left h
    exact ⟨trivial, hb⟩
  by_cases hnb : b = .never
  · subst hnb
    obtain ⟨rfl, rfl⟩ := joinVal_never_right h
    exact ⟨trivial, ha⟩
  have hm : m < m + 1 := Nat.lt_succ_self m
  have hp' := hp.mono (Nat.le_succ m)
  cases a with
  | int a =>
    cases b with
    | int b =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨⟨⟨hp', hm, ha.mono (Nat.le_succ m)⟩, ⟨hp', hm, hb.mono (Nat.le_succ m)⟩⟩,
        ?_, trivial⟩, hm⟩
      intro ρ hρ
      subst hρ
      classical
      refine ⟨if p.denote ρ then a.denote ρ else b.denote ρ, ?_⟩
      simp only [Formula.denote, Formula.Env.push,
        Formula.denote_pushAll _ ρ hp, Term.denote_pushAll ρ _ ha, Term.denote_pushAll ρ _ hb]
      by_cases hpd : p.denote ρ <;> simp [hpd, tmp_pushAll]
    | bool _ | unit | val _ | fn => simp [joinVal] at h
    | never => exact absurd rfl hnb
  | bool a =>
    cases b with
    | bool b =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨trivial, ⟨⟨hp, ha⟩, ⟨hp, hb⟩⟩⟩
    | int _ | unit | val _ | fn => simp [joinVal] at h
    | never => exact absurd rfl hnb
  | unit =>
    cases b with
    | unit =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨trivial, trivial⟩
    | int _ | bool _ | val _ | fn => simp [joinVal] at h
    | never => exact absurd rfl hnb
  | val _ | fn => cases b <;> simp [joinVal, SVal.isFn] at h <;> exact absurd rfl hnb
  | never => exact absurd rfl hna

theorem joinVal_sound {ρ : Formula.Env} {p : Formula} {a b : SVal} {hv : List Formula}
    {s : SVal} {ns : List Int}
    (h : joinVal ρ.tmps.length p a b = some (hv, s)) (hp : p.Below ρ.tmps.length)
    (ha : a.Below ρ.tmps.length) (hb : b.Below ρ.tmps.length) (hh : HypsHold hv ρ ns) :
    ∀ v, (p.denote ρ → a.Is ρ v → s.Is (ρ.pushAll (ns.map .int)) v) ∧
      (¬ p.denote ρ → b.Is ρ v → s.Is (ρ.pushAll (ns.map .int)) v) := by
  intro v
  -- a branch that raises: the value of the other branch, and no integer is named
  by_cases hna : a = .never
  · subst hna
    obtain ⟨rfl, rfl⟩ := joinVal_never_left h
    cases ns with
    | nil =>
      rw [List.map_nil, pushAll_nil]
      exact ⟨fun _ hva => (hva : False).elim, fun _ hvb => hvb⟩
    | cons _ _ => exact hh.elim
  by_cases hnb : b = .never
  · subst hnb
    obtain ⟨rfl, rfl⟩ := joinVal_never_right h
    cases ns with
    | nil =>
      rw [List.map_nil, pushAll_nil]
      exact ⟨fun _ hva => hva, fun _ hvb => (hvb : False).elim⟩
    | cons _ _ => exact hh.elim
  cases a with
  | int a =>
    cases b with
    | int b =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n, rfl, hf⟩ := hh.single
      simp only [Formula.denote, Formula.Env.push, Formula.denote_pushAll _ ρ hp] at hf
      have ht : (Term.tmp ρ.tmps.length).denote (ρ.pushAll [.int n]) = n := tmp_push ρ n
      rw [ht, Term.denote_pushAll ρ _ ha, Term.denote_pushAll ρ _ hb] at hf
      simp only [SVal.Is, List.map_cons, List.map_nil, ht]
      exact ⟨fun hpd hva => hva.trans (by rw [hf.1 hpd]),
        fun hpd hvb => hvb.trans (by rw [hf.2 hpd])⟩
    | bool _ | unit | val _ | fn => simp [joinVal] at h
    | never => exact absurd rfl hnb
  | bool a =>
    cases b with
    | bool b =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases ns with
      | nil =>
        rw [List.map_nil, pushAll_nil]
        refine ⟨fun hpd ⟨x, hx, hxa⟩ => ⟨x, hx, ?_⟩, fun hpd ⟨x, hx, hxb⟩ => ⟨x, hx, ?_⟩⟩
        · simp only [Formula.denote, hpd, true_and, not_true_eq_false, false_and, or_false]
          exact hxa
        · simp only [Formula.denote, hpd, false_and, not_false_eq_true, true_and, false_or]
          exact hxb
      | cons _ _ => exact hh.elim
    | int _ | unit | val _ | fn => simp [joinVal] at h
    | never => exact absurd rfl hnb
  | unit =>
    cases b with
    | unit =>
      simp only [joinVal, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases ns with
      | nil => rw [List.map_nil, pushAll_nil]; exact ⟨fun _ hv => hv, fun _ hv => hv⟩
      | cons _ _ => exact hh.elim
    | int _ | bool _ | val _ | fn => simp [joinVal] at h
    | never => exact absurd rfl hnb
  | val _ | fn => cases b <;> simp [joinVal, SVal.isFn] at h <;> exact absurd rfl hnb
  | never => exact absurd rfl hna

theorem binVal_ok {k : Nat} {op : BinOp} {a b : SVal} {c : Formula} {v : SVal}
    (h : binVal op a b = some (c, v)) (ha : a.Below k) (hb : b.Below k) :
    c.Below k ∧ v.Below k := by
  cases a <;> cases b <;> cases op <;>
    simp only [binVal, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp_all [SVal.Below, Formula.Below, Term.Below]

theorem binVal_sound {ρ : Formula.Env} {op : BinOp} {a b : SVal} {c : Formula} {s : SVal}
    {va vb : Value} (h : binVal op a b = some (c, s)) (ha : a.Is ρ va) (hb : b.Is ρ vb)
    (hc : c.denote ρ) : ∃ v, op.denote va vb = .ok v ∧ s.Is ρ v := by
  cases a with
  | int a =>
    cases b with
    | int b =>
      simp only [SVal.Is] at ha hb
      subst ha hb
      cases op <;> simp only [binVal, Option.some.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h <;> simp_all [SVal.Is, Formula.denote, Term.denote, BinOp.denote]
      all_goals omega
    | bool _ | unit | val _ | fn | never => cases op <;> simp [binVal] at h
  | bool a =>
    cases b with
    | bool b =>
      obtain ⟨x, rfl, hx⟩ := ha
      obtain ⟨y, rfl, hy⟩ := hb
      cases op <;> simp only [binVal, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
      case eq =>
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, rfl, x == y, rfl, ?_⟩
        simp only [Formula.denote, ← hx, ← hy]
        cases x <;> cases y <;> decide
      case ne =>
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, rfl, x != y, rfl, ?_⟩
        simp only [Formula.denote, ← hx, ← hy]
        cases x <;> cases y <;> decide
    | int _ | unit | val _ | fn | never => cases op <;> simp [binVal] at h
  | unit =>
    cases b with
    | unit =>
      simp only [SVal.Is] at ha hb
      subst ha hb
      cases op <;> simp only [binVal, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h <;> simp_all [SVal.Is, Formula.denote, BinOp.denote]
    | int _ | bool _ | val _ | fn | never => cases op <;> simp [binVal] at h
  | val _ => cases op <;> cases b <;> simp [binVal] at h
  | fn | never => exact ha.elim

/-! ### Lists -/

theorem listCond_ok {k : Nat} {v : VTerm} {c : Formula} (h : listCond v = some c)
    (hv : v.Below k) : c.Below k := by
  cases v <;> simp only [listCond, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals first | trivial | exact hv

theorem listCond_sound {ρ : Formula.Env} {v : VTerm} {c : Formula} (h : listCond v = some c)
    (hc : c.denote ρ) : (v.denote ρ).isList = true := by
  have proper : ∀ w : Value, w.isProperList = true → w.isList = true := by
    intro w hw
    cases w <;> simp_all [Value.isProperList, Value.isList]
  cases v <;> simp only [listCond, reduceCtorEq, Option.some.injEq] at h <;> subst h
  case var x => exact proper _ hc
  case tmp i => exact proper _ hc
  case nil => rfl
  case cons a b => rfl

theorem boolArg_below {p : Formula} {t : Term} {k : Nat} (h : boolArg p = some t)
    (hp : p.Below k) : t.Below k := by
  unfold boolArg at h
  split at h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;> subst h
  · trivial
  · trivial
  · simp only [Formula.Below] at hp
    exact hp.1

theorem boolArg_is {p : Formula} {t : Term} {ρ : Formula.Env} {b : Bool} (h : boolArg p = some t)
    (hb : b = true ↔ p.denote ρ) : b = decide (t.denote ρ ≠ 0) := by
  unfold boolArg at h
  split at h
  all_goals simp only [reduceCtorEq, Option.some.injEq] at h
  all_goals subst h
  all_goals cases b <;> simp_all [Formula.denote, Term.denote]

theorem asArg_below {s : SVal} {t : VTerm} {k : Nat} (h : s.asArg = some t) (hs : s.Below k) :
    t.Below k := by
  cases s with
  | bool p =>
    simp only [SVal.asArg, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact boolArg_below hu hs
  | int _ | val _ | unit =>
    simp only [SVal.asArg, Option.some.injEq] at h
    subst h
    exact hs
  | fn _ _ _ _ | never => simp [SVal.asArg] at h

theorem asArg_is {s : SVal} {t : VTerm} {ρ : Formula.Env} {v : Value} (h : s.asArg = some t)
    (hs : s.Is ρ v) : v = t.denote ρ := by
  cases s with
  | bool p =>
    simp only [SVal.asArg, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    obtain ⟨b, rfl, hb⟩ := hs
    simp only [VTerm.denote, Value.bool.injEq]
    exact boolArg_is hu hb
  | int _ | val _ | unit =>
    simp only [SVal.asArg, Option.some.injEq] at h
    subst h
    exact hs
  | fn _ _ _ _ | never => simp [SVal.asArg] at h

theorem asArg_not_fn {s : SVal} {t : VTerm} (h : s.asArg = some t) :
    ∀ i c ts k, s ≠ .fn i c ts k := by
  rintro i c ts k rfl
  simp [SVal.asArg] at h

/-- The two values after `ρ` are the head and the tail of `v`. -/
theorem cons_fact {ρ : Formula.Env} {v : VTerm} {vh vt : Value} (hb : v.Below ρ.tmps.length)
    (hv : v.denote ρ = .cons vh vt) :
    (Formula.veq v (.cons (.tmp ρ.tmps.length) (.tmp (ρ.tmps.length + 1)))).denote
      ((ρ.pushV vh).pushV vt) := by
  have hp : (ρ.pushV vh).pushV vt = ρ.pushAll [vh, vt] := by
    simp [Formula.Env.pushV, pushAll_append]
  rw [hp]
  simp only [Formula.denote, VTerm.denote]
  rw [VTerm.denote_pushAll ρ _ hb, hv]
  simp [Formula.Env.pushAll]

/-- The value of `.tmp i` is the value of `σ`'s `i`-th numbered value. -/
theorem vtmp_push2 (ρ : Formula.Env) (vh vt : Value) :
    (VTerm.tmp ρ.tmps.length).denote ((ρ.pushV vh).pushV vt) = vh ∧
      (VTerm.tmp (ρ.tmps.length + 1)).denote ((ρ.pushV vh).pushV vt) = vt := by
  simp [VTerm.denote, Formula.Env.pushV, Formula.Env.pushAll]

theorem vtmp_pushV (ρ : Formula.Env) (v : Value) :
    (VTerm.tmp ρ.tmps.length).denote (ρ.pushV v) = v := by
  simp [VTerm.denote, Formula.Env.pushV, Formula.Env.pushAll]

/-- The slot of the result `v` of a call whose result has the kind `k`: the integer `1` or
    `0` for a boolean, else `v`. -/
def ResKind.slot : ResKind → Value → Slot
  | .bool, .bool b => .int (if b then 1 else 0)
  | _, v => .val v

/-- The formula after the step that names the result `v` of a call holds where `v` is the
    new numbered entry. -/
theorem ResKind.step_sound {ρ : Formula.Env} {s : List Step} {P : Formula} {v : Value} :
    ∀ {k : ResKind}, k.Fits v → (wrap (k.step :: s) P).denote ρ →
      (wrap s P).denote (ρ.pushAll [k.slot v])
  | .int, ⟨r, hv⟩, h => by
    subst hv
    exact h r trivial
  | .bool, ⟨b, hv⟩, h => by
    subst hv
    exact h _ trivial
  | .value, _, h => h v trivial

/-- The numbered entry after `ρ`, as the argument `k.term`, is the result `v`. -/
theorem ResKind.term_denote {ρ : Formula.Env} {v : Value} (ns : List Slot) :
    ∀ {k : ResKind}, k.Fits v → (k.term ρ.tmps.length).denote (ρ.pushAll (k.slot v :: ns)) = v
  | .int, ⟨r, hv⟩ => by
    subst hv
    simp [ResKind.term, ResKind.slot, VTerm.denote, Term.denote, Formula.Env.pushAll, toInt]
  | .bool, ⟨b, hv⟩ => by
    subst hv
    cases b <;> simp [ResKind.term, ResKind.slot, VTerm.denote, Term.denote,
      Formula.Env.pushAll, toInt]
  | .value, _ => by simp [ResKind.term, ResKind.slot, VTerm.denote, Formula.Env.pushAll]

/-- The numbered entry after `ρ`, as the value `k.sval`, is the result `v`. -/
theorem ResKind.sval_is {ρ : Formula.Env} {v : Value} (ns : List Slot) :
    ∀ {k : ResKind}, k.Fits v → (k.sval ρ.tmps.length).Is (ρ.pushAll (k.slot v :: ns)) v
  | .int, hk => by
    have h := ResKind.term_denote (ρ := ρ) ns hk
    simp only [ResKind.term, VTerm.denote] at h
    simp only [ResKind.sval, SVal.Is, h]
  | .bool, ⟨b, hv⟩ => by
    subst hv
    refine ⟨b, rfl, ?_⟩
    cases b <;> simp [ResKind.slot, isTrue, Formula.denote, Term.denote, Formula.Env.pushAll,
      toInt]
  | .value, hk => (ResKind.term_denote (ρ := ρ) ns hk).symm

theorem ResKind.sval_below (m : Nat) : ∀ k : ResKind, (k.sval m).Below (m + 1)
  | .int | .value => by simp [ResKind.sval, SVal.Below, Term.Below, VTerm.Below]
  | .bool => by simp [ResKind.sval, SVal.Below, isTrue, Formula.Below, Term.Below]

theorem stmp_pushS (ρ : Formula.Env) (μ : Store) :
    (STerm.tmp ρ.tmps.length).denote (ρ.pushS μ) = μ := by
  simp [STerm.denote, Formula.Env.pushS, Formula.Env.pushAll]

theorem isOk_ok {o : Outcome} (h : o.isOk = true) : ∃ w, o = .ok w := by
  cases o with
  | ok w => exact ⟨w, rfl⟩
  | err _ => cases h

/-- `r := v` gives `()` when it doesn't fail. -/
theorem assignV_unit {μ : Store} {r v w : Value} (h : (assignV μ r v).1 = .ok w) :
    w = .unit := by
  unfold assignV at h
  split at h
  next =>
    split at h
    next => simpa using h.symm
    next => simp at h
  next => simp at h

/-- `a.(i) <- v` gives `()` when it doesn't fail. -/
theorem setV_unit {μ : Store} {a i v w : Value} (h : (setV μ a i v).1 = .ok w) :
    w = .unit := by
  unfold setV at h
  split at h
  next =>
    split at h
    next =>
      split at h
      next => simpa using h.symm
      next => simp at h
    next => simp at h
  next => simp at h

theorem ctorOp_below {c : Var} {s : SVal} {o : Formula.VOp} {k : Nat} (h : s.ctorOp c = some o)
    (hs : s.Below k) : o.Below k := by
  cases s with
  | unit =>
    simp only [SVal.ctorOp, Option.some.injEq] at h
    subst h
    trivial
  | int t | val t =>
    simp only [SVal.ctorOp, SVal.asArg, Option.map_some, Option.some.injEq] at h
    subst h
    exact hs
  | bool _ | fn _ _ _ _ | never => simp [SVal.ctorOp, SVal.asArg] at h

/-- The operation `s.ctorOp c` gives `c` applied to the value of `s`. -/
theorem ctorOp_denote {c : Var} {s : SVal} {o : Formula.VOp} {ρ : Formula.Env} {v : Value}
    (h : s.ctorOp c = some o) (hv : s.Is ρ v) : o.denote ρ = .ok (.ctor c v) := by
  cases s with
  | unit =>
    simp only [SVal.ctorOp, Option.some.injEq] at h
    subst h
    simp only [SVal.Is] at hv
    subst hv
    rfl
  | int t | val t =>
    simp only [SVal.ctorOp, SVal.asArg, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [SVal.Is] at hv
    subst hv
    rfl
  | bool _ | fn _ _ _ _ | never => simp [SVal.ctorOp, SVal.asArg] at h

theorem ctorOp_not_fn {c : Var} {s : SVal} {o : Formula.VOp} (h : s.ctorOp c = some o) :
    ∀ i c' ts k, s ≠ .fn i c' ts k := by
  rintro i c' ts k rfl
  simp [SVal.ctorOp, SVal.asArg] at h

theorem asList_some {s : SVal} {v : VTerm} (h : s.asList = some v) : s = .val v := by
  cases s with
  | val w =>
    simp only [SVal.asList, Option.some.injEq] at h
    rw [h]
  | int _ | bool _ | unit | fn | never => simp [SVal.asList] at h

/-- The value term of the element `a` of a list. -/
theorem consVal_head {a b : SVal} {x : Formula × SVal} (h : consVal a b = some x) :
    ∃ va vb c, b = .val vb ∧ listCond vb = some c ∧ x = (c, .val (.cons va vb)) ∧
      ((∃ t, a = .int t ∧ va = .int t) ∨ a = .val va) := by
  cases b with
  | val vb =>
    cases hc : listCond vb with
    | none => cases a <;> simp [consVal, SVal.asList, hc] at h
    | some c =>
      cases a with
      | int t =>
        simp only [consVal, SVal.asList, hc, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        exact ⟨_, vb, c, rfl, hc, h.symm, .inl ⟨t, rfl, rfl⟩⟩
      | val va =>
        simp only [consVal, SVal.asList, hc, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        exact ⟨va, vb, c, rfl, hc, h.symm, .inr rfl⟩
      | bool _ | unit | fn | never => simp [consVal] at h
  | int _ | bool _ | unit | fn | never => cases a <;> simp [consVal, SVal.asList] at h

theorem consVal_not_fn {a b : SVal} {x : Formula × SVal} (h : consVal a b = some x) :
    (∀ i c ts k, a ≠ .fn i c ts k) ∧ ∀ i c ts k, b ≠ .fn i c ts k := by
  obtain ⟨va, vb, c, rfl, _, _, ha⟩ := consVal_head h
  refine ⟨?_, fun _ _ _ _ => by simp⟩
  rcases ha with ⟨t, rfl, _⟩ | rfl <;> simp

theorem consVal_ok {k : Nat} {a b : SVal} {c : Formula} {v : SVal}
    (h : consVal a b = some (c, v)) (ha : a.Below k) (hb : b.Below k) :
    c.Below k ∧ v.Below k := by
  obtain ⟨va, vb, c', rfl, hc, hx, hva⟩ := consVal_head h
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  have hvb : vb.Below k := hb
  refine ⟨listCond_ok hc hvb, ?_, hvb⟩
  rcases hva with ⟨t, rfl, rfl⟩ | rfl
  · exact ha
  · exact ha

theorem consVal_sound {ρ : Formula.Env} {a b : SVal} {c : Formula} {s : SVal} {va vb : Value}
    (h : consVal a b = some (c, s)) (ha : a.Is ρ va) (hb : b.Is ρ vb) (hc : c.denote ρ) :
    vb.isList = true ∧ s.Is ρ (.cons va vb) := by
  obtain ⟨ta, tb, c', rfl, hl, hx, hta⟩ := consVal_head h
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  simp only [SVal.Is] at hb
  subst hb
  refine ⟨listCond_sound hl hc, ?_⟩
  simp only [SVal.Is, VTerm.denote]
  rcases hta with ⟨t, rfl, rfl⟩ | rfl
  · simp only [SVal.Is] at ha
    rw [ha, VTerm.denote]
  · simp only [SVal.Is] at ha
    rw [ha]

theorem lenVal_some {a : SVal} {x : Formula × SVal} (h : lenVal a = some x) :
    ∃ va c, a = .val va ∧ listCond va = some c ∧ x = (c, .int (.len va)) := by
  cases a with
  | val va =>
    cases hc : listCond va with
    | none => simp [lenVal, SVal.asList, hc] at h
    | some c =>
      simp only [lenVal, SVal.asList, hc, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.some.injEq] at h
      exact ⟨va, c, rfl, hc, h.symm⟩
  | int _ | bool _ | unit | fn | never => simp [lenVal, SVal.asList] at h

theorem lenVal_ok {k : Nat} {a : SVal} {c : Formula} {v : SVal}
    (h : lenVal a = some (c, v)) (ha : a.Below k) : c.Below k ∧ v.Below k := by
  obtain ⟨va, c', rfl, hc, hx⟩ := lenVal_some h
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  exact ⟨listCond_ok hc ha, ha⟩

theorem lenVal_sound {ρ : Formula.Env} {a : SVal} {c : Formula} {s : SVal} {va : Value}
    (h : lenVal a = some (c, s)) (ha : a.Is ρ va) (hc : c.denote ρ) :
    va.isList = true ∧ s.Is ρ (.int va.lengthNat) := by
  obtain ⟨ta, c', rfl, hl, hx⟩ := lenVal_some h
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  simp only [SVal.Is] at ha
  subst ha
  exact ⟨listCond_sound hl hc, by simp [SVal.Is, Term.denote, Value.length]⟩

/-! ### Values used as integers (`intArg`) -/

/-- If the operand that `intArg` gives isn't a function, the value before isn't one. -/
theorem intArg_not_fn {m : Nat} {s : SVal} (h : ∀ i c ts k, (intArg m s).2 ≠ .fn i c ts k) :
    ∀ i c ts k, s ≠ .fn i c ts k := by
  rintro i c ts k rfl
  exact h i c ts k (by simp [intArg])

theorem intArg_ok {m : Nat} {s : SVal} (hs : s.Below m) :
    (intArg m s).2.Below (m + tmps (intArg m s).1) := by
  cases s with
  | val v =>
    cases v with
    | var x | tmp i =>
      simp only [intArg, intSteps, tmps, SVal.Below, Term.Below]
      omega
    | int t => simpa [intArg, tmps, SVal.Below, VTerm.Below] using hs
    | nil | cons a b | ref _ | unit | bool _ => simpa [intArg, tmps] using hs
  | int _ | bool _ | unit | fn _ _ _ _ | never => simpa [intArg, tmps] using hs

/-- The steps `intSteps m u`, where `u` stands for `v`: `v` is an integer `k`, and the
    numbered integer `m` is `k`. -/
theorem intSteps_sound {m : Nat} {u : VTerm} {ρ : Formula.Env} {v : Value} {P : Formula}
    (hm : ρ.tmps.length = m) (hu : u.Below m) (hv : v = u.denote ρ)
    (hw : (wrap (intSteps m u) P).denote ρ) :
    ∃ ns : List Slot, ns.length = 1 ∧ P.denote (ρ.pushAll ns) ∧
      SVal.Is (ρ.pushAll ns) (.int (.tmp m)) v := by
  simp only [intSteps, wrap, Formula.denote] at hw
  obtain ⟨hi, hP⟩ := hw
  rw [← hv] at hi
  cases v with
  | int k =>
    have htmp := tmp_push ρ k
    rw [hm] at htmp
    have hu' : u.denote (ρ.push k) = u.denote ρ :=
      VTerm.denote_pushAll ρ [.int k] (by rw [hm]; exact hu)
    refine ⟨[.int k], rfl, hP k ?_, ?_⟩
    · show u.denote (ρ.push k) = .int ((Term.tmp m).denote (ρ.push k))
      rw [hu', ← hv, htmp]
    · show Value.int k = .int ((Term.tmp m).denote (ρ.push k))
      rw [htmp]
  | _ => simp [Value.isInt] at hi

/-- The steps of `intArg m s` hold, where `s` stands for `v`: after them, the operand that
    `intArg` gives stands for `v`. -/
theorem intArg_sound {m : Nat} {s : SVal} {ρ : Formula.Env} {v : Value} {P : Formula}
    (hm : ρ.tmps.length = m) (hs : s.Below m) (hv : s.Is ρ v)
    (hw : (wrap (intArg m s).1 P).denote ρ) :
    ∃ ns : List Slot, ns.length = tmps (intArg m s).1 ∧ P.denote (ρ.pushAll ns) ∧
      (intArg m s).2.Is (ρ.pushAll ns) v := by
  cases s with
  | val u =>
    cases u with
    | var x => exact intSteps_sound hm hs hv hw
    | tmp i => exact intSteps_sound hm hs hv hw
    | int t =>
      refine ⟨[], rfl, by simpa [intArg, wrap, pushAll_nil] using hw, ?_⟩
      simpa [intArg, pushAll_nil, SVal.Is, VTerm.denote] using hv
    | nil | cons a b | ref _ | unit | bool _ =>
      exact ⟨[], rfl, by simpa [intArg, wrap, pushAll_nil] using hw,
        by simpa [intArg, pushAll_nil] using hv⟩
  | int _ | bool _ | unit | fn _ _ _ _ | never =>
    exact ⟨[], rfl, by simpa [intArg, wrap, pushAll_nil] using hw,
      by simpa [intArg, pushAll_nil] using hv⟩

theorem intArgIf_not_fn {c : Bool} {m : Nat} {s : SVal}
    (h : ∀ i d ts k, (intArgIf c m s).2 ≠ .fn i d ts k) : ∀ i d ts k, s ≠ .fn i d ts k := by
  cases c
  · simpa [intArgIf] using h
  · exact intArg_not_fn (by simpa [intArgIf] using h)

theorem intArgIf_ok {c : Bool} {m : Nat} {s : SVal} (hs : s.Below m) :
    (intArgIf c m s).2.Below (m + tmps (intArgIf c m s).1) := by
  cases c
  · simpa [intArgIf, tmps] using hs
  · simpa [intArgIf] using intArg_ok hs

/-- `intArg_sound` for `intArgIf`. -/
theorem intArgIf_sound {c : Bool} {m : Nat} {s : SVal} {ρ : Formula.Env} {v : Value}
    {P : Formula} (hm : ρ.tmps.length = m) (hs : s.Below m) (hv : s.Is ρ v)
    (hw : (wrap (intArgIf c m s).1 P).denote ρ) :
    ∃ ns : List Slot, ns.length = tmps (intArgIf c m s).1 ∧ P.denote (ρ.pushAll ns) ∧
      (intArgIf c m s).2.Is (ρ.pushAll ns) v := by
  cases c
  · simp only [intArgIf, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    exact ⟨[], rfl, by simpa [wrap, pushAll_nil] using hw, by simpa [pushAll_nil] using hv⟩
  · simp only [intArgIf, ↓reduceIte] at hw ⊢
    exact intArg_sound hm hs hv hw

/-! ### Functions defined by `let rec` -/

/-- `σ` with the names `ys`, the numbered entries from `n` on, of the kinds `ks`. -/
def bindParams : List Var → List ParamKind → List (Var × SVal) → Nat → List (Var × SVal)
  | [], _, σ, _ => σ
  | y :: ys, ks, σ, n => bindParams ys ks.tail ((y, (ks.headD .int).sval n) :: σ) (n + 1)

/-- `E` with the names `ys`, the values `ws`, as the calls of a function bind its
    parameters. -/
def bindVals : List Var → List Value → Diva.Env → Diva.Env
  | y :: ys, w :: ws, E => bindVals ys ws ((y, w) :: E)
  | _, _, E => E

/-- `genFun` gives the steps of the body after the parameters. -/
theorem genFun_lam {locals : List (Var × LocalFn)} {fs : List (Var × Option Callable)} :
    ∀ (e : Expr) (y : Var) (σ : List (Var × SVal)) (n : Nat) (ks : List ParamKind)
      (st : Option STerm),
      genFun locals fs σ n ks st (.lam y e) =
        gen locals fs (bindParams (y :: (splitLams e).1) ks σ n)
          (n + (y :: (splitLams e).1).length) st (splitLams e).2
  | .lam y' e', y, σ, n, ks, st => by
    rw [genFun, genFun_lam e' y' _ (n + 1)]
    simp only [splitLams, bindParams, List.length_cons]
    congr 1
    omega
  | .int _, _, _, _, _, _ | .bool _, _, _, _, _, _ | .unit, _, _, _, _, _ | .var _, _, _, _, _, _
  | .app .., _, _, _, _, _ | .letin .., _, _, _, _, _ | .letrec .., _, _, _, _, _
  | .letand .., _, _, _, _, _ | .binop .., _, _, _, _, _ | .ite .., _, _, _, _, _
  | .assert .., _, _, _, _, _ | .nil, _, _, _, _, _ | .cons .., _, _, _, _, _
  | .matchList .., _, _, _, _, _ | .alloc .., _, _, _, _, _ | .get .., _, _, _, _, _
  | .set .., _, _, _, _, _ | .len .., _, _, _, _, _ | .listLen .., _, _, _, _, _ | .ref .., _, _, _, _, _
  | .deref .., _, _, _, _, _ | .assign .., _, _, _, _, _ | .ctor .., _, _, _, _, _
  | .raise .., _, _, _, _, _ | .tryw .., _, _, _, _, _ | .ctorCase .., _, _, _, _, _
  | .record .., _, _, _, _, _ | .field .., _, _, _, _, _
  | .setField .., _, _, _, _, _ => by simp [genFun, splitLams, bindParams]

/-- What `gen` gives for the body `b` of a function defined by `let rec` with the first
    parameter `x`: the steps of the body after all the parameters. -/
theorem genBody_eq {locals : List (Var × LocalFn)} {fs : List (Var × Option Callable)}
    (σ : List (Var × SVal)) (n : Nat) (ks : List ParamKind) (st : Option STerm) (x : Var)
    (b : Expr) :
    (match b with
      | .lam .. => genFun locals fs ((x, (ks.headD .int).sval n) :: σ) (n + 1) ks.tail st b
      | _ => gen locals fs ((x, (ks.headD .int).sval n) :: σ) (n + 1) st b) =
      gen locals fs (bindParams (x :: (splitLams b).1) ks σ n) (n + (x :: (splitLams b).1).length)
        st (splitLams b).2 := by
  cases b
  case lam y e =>
    simp only [genFun_lam, splitLams, bindParams, List.length_cons]
    congr 1
    omega
  all_goals rfl

/-- What `gen` gives for `let rec f x = b in e₂`: the check of the body after all the
    parameters, then the steps of `e₂`. -/
theorem gen_letrec {locals : List (Var × LocalFn)} {fs : List (Var × Option Callable)}
    {σ : List (Var × SVal)} {n : Nat} {st : Option STerm} {f x : Var} {b e₂ : Expr} {g : Gen}
    (h : gen locals fs σ n st (.letrec f x b e₂) = some g) :
    ∃ l os gb ge, locals.lookup f = some l ∧ outerInts σ l.outer = some os ∧
      findFun fs f = none ∧ σ.lookup f = none ∧
      (∀ z ∈ x :: (splitLams b).1, z ≠ f ∧ findFun fs z = none) ∧
      l.kinds.length = (x :: (splitLams b).1).length ∧
      gen locals ((f, some (l.callable (x :: (splitLams b).1).length os)) :: fs)
        (bindParams (x :: (splitLams b).1) l.kinds σ (l.firstParam n))
        (l.firstParam n + (x :: (splitLams b).1).length) (l.bodyStore n) (splitLams b).2 =
        some gb ∧
      gen locals ((f, some (l.callable (x :: (splitLams b).1).length os)) :: fs)
        σ n st e₂ = some ge ∧
      ge.val.isFn = false ∧
      g = ⟨.check (l.bodyCheck n (os.map .int ++ paramArgs (l.firstParam n) l.kinds) gb) ::
        ge.steps, ge.val, ge.store⟩ := by
  simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, need_eq_some, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨l, hj, os, hos, _, hc, _, hks, gb, hgb, ge, hge, _, hfn, rfl⟩ := h
  rw [genBody_eq σ (l.firstParam n) l.kinds (l.bodyStore n) x b] at hgb
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, bne_iff_ne,
    ne_eq] at hc
  obtain ⟨⟨hf, hσf⟩, hxs⟩ := hc
  refine ⟨l, os, gb, ge, hj, hos, hf, hσf, ?_, by simpa using hks, hgb, hge,
    by simpa using hfn, rfl⟩
  intro z hz
  exact hxs z hz

/-! ### `gen` -/

theorem asBool_some {s : SVal} {p : Formula} (h : s.asBool = some p) : s = .bool p := by
  cases s with
  | bool q =>
    simp only [SVal.asBool, Option.some.injEq] at h
    rw [h]
  | int _ | unit | val _ | fn | never => simp [SVal.asBool] at h

/-- `asCond` gives `none` for a function. -/
theorem asCond_not_fn {s : SVal} {p : Formula} (h : s.asCond = some p) :
    ∀ i c ts k, s ≠ .fn i c ts k := by
  intro i c ts k hs
  subst hs
  simp [SVal.asCond] at h

/-- The condition that `asCond` gives holds if and only if the value is `true`. -/
theorem asCond_is {s : SVal} {p : Formula} {ρ : Formula.Env} {v : Value}
    (h : s.asCond = some p) (hs : s.Is ρ v) : p.denote ρ ↔ v = .bool true := by
  cases s with
  | bool q =>
    simp only [SVal.asCond, Option.some.injEq] at h
    subst h
    obtain ⟨b, rfl, hb⟩ := hs
    simp only [Value.bool.injEq]
    exact hb.symm
  | val t =>
    simp only [SVal.asCond, Option.some.injEq] at h
    subst h
    subst hs
    simp [Formula.denote, VTerm.denote, Term.denote]
  | int _ | unit | fn | never => simp [SVal.asCond] at h

/-! ### Stores -/

/-- Each numbered value of the store `st`, if the formula knows it, is one of the first
    `k`. -/
def StoreBelow (k : Nat) : Option STerm → Prop
  | some s => s.Below k
  | none => True

theorem StoreBelow.mono {k l : Nat} (hkl : k ≤ l) : ∀ {st : Option STerm},
    StoreBelow k st → StoreBelow l st
  | some _, h => STerm.Below.mono hkl h
  | none, _ => trivial

/-- `μ` is the store `st` in `ρ`, if the formula knows `st`. -/
def StoreIs (ρ : Formula.Env) : Option STerm → Store → Prop
  | some s, μ => s.denote ρ = μ
  | none, _ => True

/-- `StoreIs` stays true when numbered values come after. -/
theorem StoreIs.pushAll {ρ : Formula.Env} (ns : List Slot) {μ : Store} :
    ∀ {st : Option STerm}, StoreBelow ρ.tmps.length st → StoreIs ρ st μ →
      StoreIs (ρ.pushAll ns) st μ
  | some s, hb, h => by
    show s.denote (ρ.pushAll ns) = μ
    rw [STerm.denote_pushAll ρ ns hb]
    exact h
  | none, _, _ => trivial

/-- `StoreIs` after the numbered values `ns`, then after `ns ++ ms`. -/
theorem StoreIs.more {ρ : Formula.Env} {ns ms : List Slot} {μ : Store}
    {st : Option STerm} (hb : StoreBelow (ρ.pushAll ns).tmps.length st)
    (h : StoreIs (ρ.pushAll ns) st μ) : StoreIs (ρ.pushAll (ns ++ ms)) st μ := by
  rw [← pushAll_append]
  exact StoreIs.pushAll ms hb h

/-- The steps `opSteps s o m`, where `s` is the store `μ` and `m` is the next numbered value:
    `o` gives a value `w` in `μ`, and `P` holds with `w` as the numbered value `m`. -/
theorem opSteps_val {ρ : Formula.Env} {s : STerm} {o : Formula.Op} {m : Nat} {μ : Store}
    {P : Formula} (hm : ρ.tmps.length = m) (hs : s.Below m) (ho : o.Below m)
    (hμ : StoreIs ρ (some s) μ) (h : (wrap (opSteps s o m) P).denote ρ) :
    ∃ w, (o.denote ρ μ).1 = .ok w ∧ P.denote (ρ.pushAll [w]) ∧
      (SVal.val (.tmp m)).Is (ρ.pushAll [w]) w ∧ StoreIs (ρ.pushAll [w]) (some s) μ ∧
      StoreIs (ρ.pushAll [w]) (some (.after s o)) (o.denote ρ μ).2 := by
  subst hm
  have hμ' : s.denote ρ = μ := hμ
  simp only [opSteps, wrap] at h
  obtain ⟨hok, h⟩ := h
  change (o.denote ρ (s.denote ρ)).1.isOk = true at hok
  rw [hμ'] at hok
  obtain ⟨w, hw⟩ := isOk_ok hok
  have ht := vtmp_pushV ρ w
  have es : s.denote (ρ.pushAll [w]) = μ := by
    rw [STerm.denote_pushAll _ _ hs, hμ']
  have eo : o.denote (ρ.pushAll [w]) μ = o.denote ρ μ := Op.denote_pushAll _ _ _ ho
  refine ⟨w, hw, h w ?_, ht.symm, es, ?_⟩
  · show (o.denote (ρ.pushAll [w]) (s.denote (ρ.pushAll [w]))).1 =
      .ok ((VTerm.tmp ρ.tmps.length).denote (ρ.pushAll [w]))
    rw [es, eo, hw]
    exact congrArg Outcome.ok ht.symm
  · show (o.denote (ρ.pushAll [w]) (s.denote (ρ.pushAll [w]))).2 = _
    rw [es, eo]

/-- The check `ok s o`, where `s` is the store `μ`: `o` gives a value in `μ`, and `P` holds. -/
theorem check_ok {ρ : Formula.Env} {s : STerm} {o : Formula.Op} {μ : Store} {P : Formula}
    (hμ : StoreIs ρ (some s) μ)
    (h : (wrap [.check (.ok s o)] P).denote ρ) :
    ∃ w, (o.denote ρ μ).1 = .ok w ∧ P.denote ρ ∧
      StoreIs ρ (some (.after s o)) (o.denote ρ μ).2 := by
  have hμ' : s.denote ρ = μ := hμ
  simp only [wrap] at h
  obtain ⟨hok, hP⟩ := h
  change (o.denote ρ (s.denote ρ)).1.isOk = true at hok
  rw [hμ'] at hok
  obtain ⟨w, hw⟩ := isOk_ok hok
  refine ⟨w, hw, hP, ?_⟩
  show (o.denote ρ (s.denote ρ)).2 = _
  rw [hμ']

/-- The steps of the operation `o` on values: `o` gives a value `w`, `P` holds, and `w` is
    the numbered value `m`. -/
theorem vopSteps_val {ρ : Formula.Env} {o : Formula.VOp} {m : Nat} {P : Formula}
    (hm : ρ.tmps.length = m) (ho : o.Below m) (h : (wrap (vopSteps o m) P).denote ρ) :
    ∃ w, o.denote ρ = .ok w ∧ P.denote (ρ.pushAll [w]) ∧
      (SVal.val (.tmp m)).Is (ρ.pushAll [w]) w := by
  subst hm
  simp only [vopSteps, wrap] at h
  obtain ⟨hok, h⟩ := h
  change (o.denote ρ).isOk = true at hok
  obtain ⟨w, hw⟩ := isOk_ok hok
  have ht := vtmp_pushV ρ w
  refine ⟨w, hw, h w ?_, ht.symm⟩
  show o.denote (ρ.pushAll [w]) = .ok ((VTerm.tmp ρ.tmps.length).denote (ρ.pushAll [w]))
  rw [VOp.denote_pushAll _ _ ho, hw]
  exact congrArg Outcome.ok ht.symm

/-- The list `Expr.ofList es` has the size of `es`, so it is smaller than `record es`. -/
theorem sizeOf_ofList (es : List Expr) : sizeOf (Expr.ofList es) = sizeOf es := by
  induction es with
  | nil => rfl
  | cons a as ih => simp only [Expr.ofList, Expr.cons.sizeOf_spec, List.cons.sizeOf_spec, ih]

theorem joinSt_below {k : Nat} {p : Formula} {a b : Option STerm} (ha : StoreBelow k a) :
    StoreBelow (k + tmps (joinSt k p a b).1) (joinSt k p a b).2 := by
  match a, b with
  | some a, some b =>
    by_cases hab : a = b
    · simp only [joinSt, hab, ↓reduceIte]
      exact hab ▸ ha
    · simp only [joinSt, hab, ↓reduceIte]
      show k < k + (0 + 1)
      omega
  | some _, none | none, _ => trivial

/-- After the steps of `joinSt`, its store is the store of the branch that runs. -/
theorem joinSt_sound {ρ : Formula.Env} {k : Nat} {p P : Formula} {a b : Option STerm}
    {μ : Store} (hl : ρ.tmps.length = k) (hp : p.Below k) (ha : StoreBelow k a)
    (hb : StoreBelow k b) (hs : p.denote ρ ∧ StoreIs ρ a μ ∨ ¬ p.denote ρ ∧ StoreIs ρ b μ)
    (h : (wrap (joinSt k p a b).1 P).denote ρ) :
    ∃ ns, ns.length = tmps (joinSt k p a b).1 ∧ P.denote (ρ.pushAll ns) ∧
      StoreIs (ρ.pushAll ns) (joinSt k p a b).2 μ := by
  match a, b with
  | some a, some b =>
    by_cases hab : a = b
    · subst hab
      simp only [joinSt, ↓reduceIte] at h ⊢
      refine ⟨[], rfl, by rw [pushAll_nil]; exact h, ?_⟩
      rw [pushAll_nil]
      cases hs with
      | inl hs => exact hs.2
      | inr hs => exact hs.2
    · subst hl
      simp only [joinSt, hab, ↓reduceIte, wrap, Formula.denote, Formula.Env.pushS] at h ⊢
      -- the new store is `μ`
      have hμ : (STerm.tmp ρ.tmps.length).denote (ρ.pushAll [.store μ]) = μ := by
        simp [STerm.denote, Formula.Env.pushAll]
      refine ⟨[.store μ], rfl, h μ ?_, hμ⟩
      rw [hμ, Formula.denote_pushAll [.store μ] ρ hp, STerm.denote_pushAll ρ [.store μ] ha,
        STerm.denote_pushAll ρ [.store μ] hb]
      cases hs with
      | inl hs => exact ⟨fun _ => hs.2.symm, fun hn => absurd hs.1 hn⟩
      | inr hs => exact ⟨fun hy => absurd hy hs.1, fun _ => hs.2.symm⟩
  | some _, none | none, _ => exact ⟨[], rfl, by rw [pushAll_nil]; exact h, trivial⟩

/-- The end of a `match` on `p`: the facts `hv` of its value `w`, then the store of `joinSt`.
    `w` is `r` and the store is that of the branch that runs. -/
theorem hypsJoin_sound {ρ : Formula.Env} {k : Nat} {hv : List Formula} {p P : Formula}
    {a b : Option STerm} {μ' : Store} {w : SVal} {r : Value} (hl : ρ.tmps.length = k)
    (hok : HypsOk k hv) (hp : p.Below k) (ha : StoreBelow k a) (hb : StoreBelow k b)
    (hwb : w.Below (k + hv.length))
    (h : (wrap (hyps hv) (wrap (joinSt (k + hv.length) p a b).1 P)).denote ρ)
    (hs : p.denote ρ ∧ StoreIs ρ a μ' ∨ ¬ p.denote ρ ∧ StoreIs ρ b μ')
    (hr : ∀ nv, HypsHold hv ρ nv → w.Is (ρ.pushAll (nv.map .int)) r) :
    ∃ ns, ns.length = hv.length + tmps (joinSt (k + hv.length) p a b).1 ∧
      P.denote (ρ.pushAll ns) ∧ w.Is (ρ.pushAll ns) r ∧
      StoreIs (ρ.pushAll ns) (joinSt (k + hv.length) p a b).2 μ' := by
  obtain ⟨nv, hnv⟩ := hok.hold hl
  have hP := wrap_hyps h hnv
  have hl2 : (ρ.pushAll (nv.map .int)).tmps.length = k + hv.length := by
    rw [length_pushAll, hl, List.length_map, hnv.length]
  have hp2 : p.denote (ρ.pushAll (nv.map .int)) ↔ p.denote ρ :=
    Formula.denote_pushAll _ _ (by rw [hl]; exact hp)
  -- the store of the branch that runs, after the integers `nv`
  have hs2 : p.denote (ρ.pushAll (nv.map .int)) ∧ StoreIs (ρ.pushAll (nv.map .int)) a μ' ∨
      ¬ p.denote (ρ.pushAll (nv.map .int)) ∧ StoreIs (ρ.pushAll (nv.map .int)) b μ' := by
    cases hs with
    | inl hs => exact .inl ⟨hp2.mpr hs.1, StoreIs.pushAll _ (by rw [hl]; exact ha) hs.2⟩
    | inr hs => exact .inr ⟨fun h' => hs.1 (hp2.mp h'), StoreIs.pushAll _ (by rw [hl]; exact hb) hs.2⟩
  obtain ⟨nj, hlj, hPj, hsj⟩ := joinSt_sound hl2 (hp.mono (by omega)) (ha.mono (by omega))
    (hb.mono (by omega)) hs2 hP
  have hrj := (SVal.is_pushAll nj (by rw [hl2]; exact hwb)).mpr (hr nv hnv)
  rw [pushAll_append] at hPj hrj hsj
  exact ⟨nv.map .int ++ nj, by simp [hnv.length, hlj], hPj, hrj, hsj⟩

theorem joinValSt_not_fn {m : Nat} {p : Formula} {a b : SVal}
    {x : List Formula × SVal × List Step} (h : joinValSt m p a b = some x) :
    (∀ i c ts k, a ≠ .fn i c ts k) ∧ ∀ i c ts k, b ≠ .fn i c ts k := by
  unfold joinValSt at h
  split at h
  case h_1 hj => exact joinVal_not_fn hj
  case h_2 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ta, hta, tb, htb, _⟩ := h
    exact ⟨asArg_not_fn hta, asArg_not_fn htb⟩

theorem joinValSt_ok {m : Nat} {p : Formula} {a b s : SVal} {hv : List Formula}
    {jv : List Step} (h : joinValSt m p a b = some (hv, s, jv)) (hp : p.Below m)
    (ha : a.Below m) (hb : b.Below m) :
    HypsOk m hv ∧ s.Below (m + hv.length + tmps jv) := by
  unfold joinValSt at h
  split at h
  case h_1 hj =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact joinVal_ok hj hp ha hb
  case h_2 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨ta, _, tb, _, rfl, rfl, rfl⟩ := h
    refine ⟨trivial, ?_⟩
    show m < m + 0 + (0 + 1)
    omega

/-- After the facts and the steps of `joinValSt`, its value is the value of the branch that
    runs. -/
theorem joinValSt_sound {ρ : Formula.Env} {p P : Formula} {a b s : SVal} {hv : List Formula}
    {jv : List Step} {v : Value}
    (h : joinValSt ρ.tmps.length p a b = some (hv, s, jv)) (hp : p.Below ρ.tmps.length)
    (ha : a.Below ρ.tmps.length) (hb : b.Below ρ.tmps.length)
    (hab : p.denote ρ ∧ a.Is ρ v ∨ ¬ p.denote ρ ∧ b.Is ρ v)
    (hw : (wrap (hyps hv) (wrap jv P)).denote ρ) :
    ∃ ns, ns.length = hv.length + tmps jv ∧ P.denote (ρ.pushAll ns) ∧
      s.Is (ρ.pushAll ns) v := by
  unfold joinValSt at h
  split at h
  case h_1 hj =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨nv, hnv⟩ := (joinVal_ok hj hp ha hb).1.hold rfl
    refine ⟨nv.map .int, by simp [hnv.length, tmps], wrap_hyps hw hnv, ?_⟩
    have hs := joinVal_sound hj hp ha hb hnv v
    cases hab with
    | inl h => exact hs.1 h.1 h.2
    | inr h => exact hs.2 h.1 h.2
  case h_2 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨ta, hta, tb, htb, rfl, rfl, rfl⟩ := h
    simp only [hyps, List.map_nil, wrap, Formula.denote, Formula.Env.pushV] at hw
    -- the new value is `v`
    have hvt : (VTerm.tmp ρ.tmps.length).denote (ρ.pushAll [.val v]) = v := by
      simp [VTerm.denote, Formula.Env.pushAll]
    refine ⟨[.val v], rfl, hw v ?_, hvt.symm⟩
    rw [hvt, Formula.denote_pushAll [.val v] ρ hp, VTerm.denote_pushAll ρ [.val v] (asArg_below hta ha),
      VTerm.denote_pushAll ρ [.val v] (asArg_below htb hb)]
    cases hab with
    | inl h => exact ⟨fun _ => asArg_is hta h.2, fun hn => absurd h.1 hn⟩
    | inr h => exact ⟨fun hy => absurd hy h.1, fun _ => asArg_is htb h.2⟩

theorem asList_below {s : SVal} {v : VTerm} {k : Nat} (h : s.asList = some v) (hs : s.Below k) :
    v.Below k := by
  rw [asList_some h] at hs
  exact hs

/-- The value that `gen` gives reads only the numbered integers before it. -/
theorem gen_ok {locals : List (Var × LocalFn)} :
    ∀ {e : Expr} {fs : List (Var × Option Callable)} {σ : List (Var × SVal)} {n : Nat} {st : Option STerm}
      {g : Gen}, gen locals fs σ n st e = some g → SBelow n σ → g.val.Below (n + tmps g.steps)
  | .int _, _, _, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    trivial
  | .bool b, _, _, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    cases b <;> trivial
  | .unit, _, _, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    trivial
  | .var x, fs, σ, n, _, g, hg, hσ => by
    simp only [gen] at hg
    split at hg
    case h_1 =>
      simp only [Option.some.injEq] at hg
      subst hg
      intro t ht
      simp at ht
    case h_2 => cases hg
    case h_3 =>
      simp only [Option.map_eq_some_iff] at hg
      obtain ⟨s, hs, rfl⟩ := hg
      obtain ⟨y, hy⟩ := lookup_mem hs
      simpa [tmps] using hσ _ hy
  | .binop op a b, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, v⟩, hbv, rfl⟩ := hg
    have oka := gen_ok hga hσ
    have okb := gen_ok hgb (hσ.mono (Nat.le_add_right _ _))
    -- the operands after `intArg`
    have oia := intArg_ok (m := n + tmps ga.steps + tmps gb.steps) (oka.mono (by omega))
    have oib := intArg_ok
      (m := n + tmps ga.steps + tmps gb.steps + tmps (intArg (n + tmps ga.steps + tmps gb.steps) ga.val).1)
      (okb.mono (by omega))
    have hv := (binVal_ok hbv (oia.mono (by omega)) oib).2
    simp only [tmps_append, tmps]
    exact hv.mono (by omega)
  | .nil, _, _, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    trivial
  | .cons a b, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, v⟩, hcv, rfl⟩ := hg
    have oka := gen_ok hga hσ
    have okb := gen_ok hgb (hσ.mono (Nat.le_add_right _ _))
    have hv := (consVal_ok hcv (oka.mono (by omega)) okb).2
    simp only [tmps_append, tmps]
    exact hv.mono (by omega)
  | .listLen a, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, ⟨c, v⟩, hlv, rfl⟩ := hg
    have hv := (lenVal_ok hlv (gen_ok hga hσ)).2
    simp only [tmps_append, tmps]
    exact hv
  | .matchList s a x xs b, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨_, _, gs, hgs, v, hv, cl, _, ga, hga, gb, hgb, ⟨hw, w⟩, hj, rfl⟩ := hg
    have oks := gen_ok hgs hσ
    rw [asList_some hv] at oks
    have oka := gen_ok hga (hσ.mono (Nat.le_add_right _ _))
    have hσb : SBelow (n + tmps gs.steps + tmps ga.steps + 2)
        ((xs, .val (.tmp (n + tmps gs.steps + tmps ga.steps + 1))) ::
          (x, .val (.tmp (n + tmps gs.steps + tmps ga.steps))) :: σ) :=
      SBelow.cons (show _ < _ by omega) (SBelow.cons (show _ < _ by omega) (hσ.mono (by omega)))
    have okb := gen_ok hgb hσb
    have hpb : (Formula.veq v .nil).Below (n + tmps gs.steps + tmps ga.steps + 2 + tmps gb.steps) :=
      ⟨oks.mono (by omega), trivial⟩
    have hv' := (joinVal_ok hj hpb (oka.mono (by omega)) okb).2
    simp only [tmps_append, tmps, tmps_guard, tmps_hyps]
    exact hv'.mono (by omega)
  | .letin x a b, fs, σ, n, _, g, hg, hσ => by
    simp only [gen] at hg
    split at hg
    case isTrue => cases hg
    case isFalse =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hg
      obtain ⟨ga, hga, ⟨hx, sx⟩, hnv, gb, hgb, rfl⟩ := hg
      have oka := gen_ok hga hσ
      obtain ⟨_, hxb⟩ := nameVal_ok hnv oka
      have okb := gen_ok hgb (SBelow.cons hxb (hσ.mono (by omega)))
      simp only [tmps_append, tmps_hyps]
      exact okb.mono (by have : (hx, sx).1.length = hx.length := rfl; omega)
  | .ite c t e, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, gt, hgt, ge, hge, ⟨hv, v, jv⟩, hj, rfl⟩ := hg
    have okc := gen_ok hgc hσ
    have okt := gen_ok hgt (hσ.mono (by omega))
    have oke := gen_ok hge (hσ.mono (by omega))
    have hpb : p.Below (n + tmps gc.steps) := by
      rw [asBool_some hp] at okc
      exact okc
    simp only [tmps_append, tmps_guard, tmps_hyps]
    generalize hk : n + tmps gc.steps + tmps gt.steps + tmps ge.steps = k at hj ⊢
    generalize gt.val.mixed ge.val = c at hj ⊢
    have okt' := intArgIf_ok (c := c) (show gt.val.Below k by rw [← hk]; exact okt.mono (by omega))
    have oke' := intArgIf_ok (c := c) (m := k + tmps (intArgIf c k gt.val).1)
      (show ge.val.Below _ by rw [← hk]; exact oke.mono (by omega))
    obtain ⟨_, hvb⟩ := joinValSt_ok hj (hpb.mono (by omega)) (okt'.mono (by omega)) oke'
    exact hvb.mono (by omega)
  | .assert c, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, rfl⟩ := hg
    trivial
  | .app f a, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨gf, hgf, ga, hga, hg⟩ := hg
    have okf := gen_ok hgf hσ
    have oka := gen_ok hga (hσ.mono (Nat.le_add_right _ _))
    split at hg
    case h_1 c ts t hf ha =>
      by_cases hstore : c.store
      · simp only [hstore, ↓reduceIte, Option.map_eq_some_iff] at hg
        obtain ⟨s, _, rfl⟩ := hg
        simp only [tmps_append, tmps]
        cases hk : c.res <;> simp only [ResKind.step, tmps]
        all_goals exact (ResKind.sval_below _ _).mono (by omega)
      · simp only [hstore, Bool.false_eq_true, ↓reduceIte] at hg
        cases hres : c.res <;> simp only [hres, Option.some.injEq] at hg <;> subst hg
        · show Term.Below _ (.tmp _)
          simp only [tmps_append, tmps, Term.Below]
          omega
        · show Formula.Below _ (.not (.eq (.tmp _) (.lit 0)))
          simp only [tmps_append, tmps, Formula.Below, Term.Below, and_true]
          omega
        · show VTerm.Below _ (.tmp _)
          simp only [tmps_append, tmps, VTerm.Below]
          omega
    case h_2 i c ts k t hf ha =>
      simp only [Option.some.injEq] at hg
      subst hg
      rw [hf] at okf
      have oka' := asArg_below ha oka
      simp only [tmps_append]
      intro u hu
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact (okf u hu).mono (by omega)
      · exact oka'.mono (by omega)
    case h_3 => cases hg
  | .letrec f x b e₂, fs, σ, n, _, g, hg, hσ => by
    obtain ⟨l, os, gb, ge, -, -, -, -, -, -, -, hge, -, rfl⟩ := gen_letrec hg
    simpa [tmps] using gen_ok hge hσ
  | .ref _ e, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, -, s, -, v, -, rfl⟩ := hg
    simp only [tmps_append, tmps, opSteps, SVal.Below, VTerm.Below]
    omega
  | .deref r, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gr, -, s, -, v, -, rfl⟩ := hg
    simp only [tmps_append, tmps, opSteps, SVal.Below, VTerm.Below]
    omega
  | .assign r e, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gr, -, ge, -, s, -, vr, -, v, -, rfl⟩ := hg
    trivial
  | .alloc _ k e, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gk, -, ge, -, s, -, vk, -, v, -, rfl⟩ := hg
    simp only [tmps_append, tmps, opSteps, SVal.Below, VTerm.Below]
    omega
  | .get a i, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, -, gi, -, s, -, va, -, vi, -, rfl⟩ := hg
    simp only [tmps_append, tmps, opSteps, SVal.Below, VTerm.Below]
    omega
  | .set a i e, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, -, gi, -, ge, -, s, -, va, -, vi, -, v, -, rfl⟩ := hg
    trivial
  | .len a, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, -, s, -, v, -, rfl⟩ := hg
    simp only [tmps_append, tmps, opSteps, SVal.Below, VTerm.Below]
    omega
  | .ctor c e, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, -, o, -, rfl⟩ := hg
    simp only [tmps_append, tmps, SVal.Below, VTerm.Below]
    omega
  | .ctorCase s c x hit miss, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨_, _, gs, hgs, v, hv, gh, hgh, gm, hgm, ⟨hw, w⟩, hj, rfl⟩ := hg
    have oks := gen_ok hgs hσ
    rw [asList_some hv] at oks
    have hσh : SBelow (n + tmps gs.steps + 1) ((x, .val (.tmp (n + tmps gs.steps))) :: σ) :=
      SBelow.cons (show _ < _ by omega) (hσ.mono (by omega))
    have okh := gen_ok hgh hσh
    have okm := gen_ok hgm (hσ.mono (by omega))
    have hpb : (Formula.vok (.payload c v)).Below
        (n + tmps gs.steps + 1 + tmps gh.steps + tmps gm.steps) := oks.mono (by omega)
    have hv' := (joinVal_ok hj hpb (okh.mono (by omega)) okm).2
    simp only [tmps_append, tmps, tmps_guard, tmps_hyps]
    exact hv'.mono (by omega)
  | .record es, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gl, -, l, -, rfl⟩ := hg
    simp only [tmps_append, tmps, SVal.Below, VTerm.Below]
    omega
  | .field e i, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, -, v, -, rfl⟩ := hg
    simp only [tmps_append, tmps, vopSteps, SVal.Below, VTerm.Below]
    omega
  | .setField e i w, fs, σ, n, _, g, hg, hσ => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, -, gw, -, v, -, u, -, rfl⟩ := hg
    simp only [tmps_append, tmps, vopSteps, SVal.Below, VTerm.Below]
    omega
  | .lam .., _, _, _, _, _, hg, _
  | .letand .., _, _, _, _, _, hg, _ => by simp [gen] at hg
  | .raise _, _, _, _, _, _, hg, _ => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    trivial
  | .tryw e _ _, _, _, _, _, _, hg, hσ => by
    simp only [gen] at hg
    exact gen_ok hg hσ

/-- The store that `gen` gives reads only the numbered values before it. -/
theorem gen_store_ok {locals : List (Var × LocalFn)} :
    ∀ {e : Expr} {fs : List (Var × Option Callable)} {σ : List (Var × SVal)} {n : Nat}
      {st : Option STerm} {g : Gen}, gen locals fs σ n st e = some g → SBelow n σ →
      StoreBelow n st → StoreBelow (n + tmps g.steps) g.store
  | .int _, _, _, _, _, _, hg, _, hst | .unit, _, _, _, _, _, hg, _, hst
  | .nil, _, _, _, _, _, hg, _, hst => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    exact hst
  | .bool _, _, _, _, _, _, hg, _, hst => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    exact hst
  | .var x, fs, σ, n, _, g, hg, _, hst => by
    simp only [gen] at hg
    split at hg
    case h_1 =>
      simp only [Option.some.injEq] at hg
      subst hg
      exact hst
    case h_2 => cases hg
    case h_3 =>
      simp only [Option.map_eq_some_iff] at hg
      obtain ⟨s, _, rfl⟩ := hg
      exact hst
  | .binop op a b, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, v⟩, _, rfl⟩ := hg
    have sa := gen_store_ok hga hσ hst
    have sb := gen_store_ok hgb (hσ.mono (Nat.le_add_right _ _)) sa
    simp only [tmps_append, tmps]
    exact sb.mono (by omega)
  | .cons a b, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, v⟩, _, rfl⟩ := hg
    have sa := gen_store_ok hga hσ hst
    have sb := gen_store_ok hgb (hσ.mono (Nat.le_add_right _ _)) sa
    simp only [tmps_append, tmps]
    exact sb.mono (by omega)
  | .listLen a, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, ⟨c, v⟩, _, rfl⟩ := hg
    have sa := gen_store_ok hga hσ hst
    simp only [tmps_append, tmps]
    exact sa
  | .matchList s a x xs b, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨_, _, gs, hgs, v, hv, cl, _, ga, hga, gb, hgb, ⟨hw, w⟩, hj, rfl⟩ := hg
    have ss := gen_store_ok hgs hσ hst
    have sa := gen_store_ok hga (hσ.mono (Nat.le_add_right _ _)) ss
    simp only [tmps_append, tmps, tmps_guard, tmps_hyps]
    refine StoreBelow.mono ?_ (joinSt_below (sa.mono ?_))
    · omega
    · omega
  | .letin x a b, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen] at hg
    split at hg
    case isTrue => cases hg
    case isFalse =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hg
      obtain ⟨ga, hga, ⟨hx, sx⟩, hnv, gb, hgb, rfl⟩ := hg
      have oka := gen_ok hga hσ
      obtain ⟨_, hxb⟩ := nameVal_ok hnv oka
      have sa := gen_store_ok hga hσ hst
      have sb := gen_store_ok hgb (SBelow.cons hxb (hσ.mono (by omega))) (sa.mono (by omega))
      simp only [tmps_append, tmps_hyps]
      exact sb.mono (by have : (hx, sx).1.length = hx.length := rfl; omega)
  | .ite c t e, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, gt, hgt, ge, hge, ⟨hv, v, jv⟩, hj, rfl⟩ := hg
    have sc := gen_store_ok hgc hσ hst
    have st := gen_store_ok hgt (hσ.mono (by omega)) sc
    simp only [tmps_append, tmps_guard, tmps_hyps]
    refine StoreBelow.mono ?_ (joinSt_below (st.mono ?_))
    · omega
    · omega
  | .assert c, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, rfl⟩ := hg
    have sc := gen_store_ok hgc hσ hst
    simp only [tmps_append, tmps]
    exact sc
  | .ref _ e, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, s, hs, v, hv, rfl⟩ := hg
    have se := gen_store_ok hge hσ hst
    rw [hs] at se
    have oke := asArg_below hv (gen_ok hge hσ)
    simp only [tmps_append, tmps, opSteps]
    exact ⟨STerm.Below.mono (by omega) se, VTerm.Below.mono (by omega) oke⟩
  | .deref r, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gr, hgr, s, hs, vr, _, rfl⟩ := hg
    have sr := gen_store_ok hgr hσ hst
    rw [hs] at sr
    simp only [tmps_append, tmps, opSteps]
    exact STerm.Below.mono (by omega) sr
  | .assign r e, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gr, hgr, ge, hge, s, hs, vr, hvr, v, hv, rfl⟩ := hg
    have sr := gen_store_ok hgr hσ hst
    have se := gen_store_ok hge (hσ.mono (Nat.le_add_right _ _)) sr
    rw [hs] at se
    have okr := asList_below hvr (gen_ok hgr hσ)
    have oke := asArg_below hv (gen_ok hge (hσ.mono (Nat.le_add_right _ _)))
    simp only [tmps_append, tmps]
    exact ⟨STerm.Below.mono (by omega) se, VTerm.Below.mono (by omega) okr,
      VTerm.Below.mono (by omega) oke⟩
  | .alloc _ k e, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gk, hgk, ge, hge, s, hs, vk, hvk, v, hv, rfl⟩ := hg
    have sk := gen_store_ok hgk hσ hst
    have se := gen_store_ok hge (hσ.mono (Nat.le_add_right _ _)) sk
    rw [hs] at se
    have okk := asArg_below hvk (gen_ok hgk hσ)
    have oke := asArg_below hv (gen_ok hge (hσ.mono (Nat.le_add_right _ _)))
    simp only [tmps_append, tmps, opSteps]
    exact ⟨STerm.Below.mono (by omega) se, VTerm.Below.mono (by omega) okk,
      VTerm.Below.mono (by omega) oke⟩
  | .get a i, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gi, hgi, s, hs, va, _, vi, _, rfl⟩ := hg
    have sa := gen_store_ok hga hσ hst
    have si := gen_store_ok hgi (hσ.mono (Nat.le_add_right _ _)) sa
    rw [hs] at si
    simp only [tmps_append, tmps, opSteps]
    exact STerm.Below.mono (by omega) si
  | .set a i e, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gi, hgi, ge, hge, s, hs, va, hva, vi, hvi, v, hv, rfl⟩ := hg
    have sa := gen_store_ok hga hσ hst
    have si := gen_store_ok hgi (hσ.mono (Nat.le_add_right _ _)) sa
    have se := gen_store_ok hge (hσ.mono (by omega)) si
    rw [hs] at se
    have oka := asList_below hva (gen_ok hga hσ)
    have oki := asArg_below hvi (gen_ok hgi (hσ.mono (Nat.le_add_right _ _)))
    have oke := asArg_below hv (gen_ok hge (hσ.mono (by omega)))
    simp only [tmps_append, tmps]
    exact ⟨STerm.Below.mono (by omega) se, VTerm.Below.mono (by omega) oka,
      VTerm.Below.mono (by omega) oki, VTerm.Below.mono (by omega) oke⟩
  | .len a, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, s, hs, va, _, rfl⟩ := hg
    have sa := gen_store_ok hga hσ hst
    rw [hs] at sa
    simp only [tmps_append, tmps, opSteps]
    exact STerm.Below.mono (by omega) sa
  | .app f a, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨gf, hgf, ga, hga, hg⟩ := hg
    have sf := gen_store_ok hgf hσ hst
    have sa := gen_store_ok hga (hσ.mono (Nat.le_add_right _ _)) sf
    split at hg
    case h_1 c ts t hf ha =>
      by_cases hstore : c.store
      · simp only [hstore, ↓reduceIte, Option.map_eq_some_iff] at hg
        obtain ⟨s, _, rfl⟩ := hg
        simp only [tmps_append, tmps]
        show STerm.Below _ (.tmp _)
        cases hk : c.res <;> simp only [ResKind.step, tmps, STerm.Below]
        all_goals omega
      · simp only [hstore, Bool.false_eq_true, ↓reduceIte] at hg
        cases hres : c.res <;> simp only [hres, Option.some.injEq] at hg <;> subst hg <;> trivial
    case h_2 =>
      simp only [Option.some.injEq] at hg
      subst hg
      simp only [tmps_append]
      exact sa.mono (by omega)
    case h_3 => cases hg
  | .letrec f x b e₂, fs, σ, n, _, g, hg, hσ, hst => by
    obtain ⟨l, os, gb, ge, -, -, -, -, -, -, -, hge, -, rfl⟩ := gen_letrec hg
    simpa [tmps] using gen_store_ok hge hσ hst
  | .ctor c e, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, o, -, rfl⟩ := hg
    have se := gen_store_ok hge hσ hst
    simp only [tmps_append, tmps]
    exact se.mono (by omega)
  | .ctorCase s c x hit miss, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨_, _, gs, hgs, v, hv, gh, hgh, gm, hgm, ⟨hw, w⟩, hj, rfl⟩ := hg
    have hσh : SBelow (n + tmps gs.steps + 1) ((x, .val (.tmp (n + tmps gs.steps))) :: σ) :=
      SBelow.cons (show _ < _ by omega) (hσ.mono (by omega))
    have ss := gen_store_ok hgs hσ hst
    have sh := gen_store_ok hgh hσh (ss.mono (by omega))
    simp only [tmps_append, tmps, tmps_guard, tmps_hyps]
    refine StoreBelow.mono ?_ (joinSt_below (sh.mono ?_))
    · omega
    · omega
  | .record es, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gl, hgl, l, -, rfl⟩ := hg
    rw [genList_eq] at hgl
    have := sizeOf_ofList es
    have sl := gen_store_ok hgl hσ hst
    simp only [tmps_append, tmps]
    exact sl.mono (by omega)
  | .field e i, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, v, -, rfl⟩ := hg
    have se := gen_store_ok hge hσ hst
    simp only [tmps_append, tmps, vopSteps]
    exact se.mono (by omega)
  | .setField e i w, fs, σ, n, _, g, hg, hσ, hst => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, gw, hgw, v, -, u, -, rfl⟩ := hg
    have se := gen_store_ok hge hσ hst
    have sw := gen_store_ok hgw (hσ.mono (Nat.le_add_right _ _)) se
    simp only [tmps_append, tmps, vopSteps]
    exact sw.mono (by omega)
  | .lam .., _, _, _, _, _, hg, _, _
  | .letand .., _, _, _, _, _, hg, _, _ => by simp [gen] at hg
  | .raise _, _, _, n, _, _, hg, _, hst => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simpa [tmps] using hst
  | .tryw e _ _, _, _, _, _, _, hg, hσ, hst => by
    simp only [gen] at hg
    exact gen_store_ok hg hσ hst
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- What `assert c` needs, when `c` isn't the literal `false`. -/
theorem wp_assert {S : Contracts} {Γ : List RecFun} {c : Expr} {K : CPost} {ρ : Diva.Env}
    {μ : Store} (hc : c ≠ .bool false) :
    wp S Γ (.assert c) K ρ μ =
      wp S Γ c (fun cc μ₁ => cc.value = .bool true ∧ K (.val .unit) μ₁) ρ μ := by
  rw [wp.eq_def]
  split <;> simp_all

/-! ### The soundness of `let rec` -/

/-- The integers `outer` of a local function are the values of its names `ys`. -/
theorem outerInts_ok {σ : List (Var × SVal)} {ρ : Diva.Env} {ρF : Formula.Env}
    (hag : Agree σ ρ ρF) (hσ : SBelow ρF.tmps.length σ) :
    ∀ {ys : List Var} {os : List Term}, outerInts σ ys = some os →
      Lookups ρ ys (os.map (·.denote ρF)) ∧ ∀ t ∈ os, t.Below ρF.tmps.length
  | [], os, h => by
    simp only [outerInts, Option.some.injEq] at h
    subst h
    exact ⟨trivial, fun t ht => by simp at ht⟩
  | y :: ys, os, h => by
    simp only [outerInts] at h
    split at h
    case h_1 t ht =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ts, hts, rfl⟩ := h
      obtain ⟨hl, hb⟩ := outerInts_ok hag hσ hts
      obtain ⟨v, hv, hvt⟩ := hag y _ ht
      obtain ⟨z, hz⟩ := lookup_mem ht
      refine ⟨⟨by rw [hv, hvt], hl⟩, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hσ _ hz
      · exact hb u hu
    case h_2 => cases h

/-- A name that `σ` doesn't have, in front of `ρ`. -/
theorem Agree.cons_none {σ : List (Var × SVal)} {ρ : Diva.Env} {ρF : Formula.Env} {f : Var}
    {v : Value} (h : Agree σ ρ ρF) (hf : σ.lookup f = none) : Agree σ ((f, v) :: ρ) ρF := by
  intro y s hs
  have hyf : (y == f) = false := by
    cases hyf : (y == f)
    · rfl
    · rw [beq_iff_eq.mp hyf, hf] at hs
      cases hs
  simp only [List.lookup, hyf]
  exact h y s hs

/-- What a value that isn't a function stands for doesn't depend on `Γ`. -/
theorem SVal.Of.of_not_isFn {Γ Γ' : List RecFun} {ρ : Formula.Env} {c : Callee} :
    ∀ {s : SVal}, s.isFn = false → s.Of Γ' ρ c → s.Of Γ ρ c
  | .int _, _, h | .bool _, _, h | .unit, _, h | .val _, _, h => h
  | .fn .., hs, _ => by simp [SVal.isFn] at hs

/-- The parameters `zs` hold the values `vs`, the arguments `paramArgs m ks`. -/
theorem agree_bind {R : Formula.Env} :
    ∀ (zs : List Var) (ks : List ParamKind) (vs : List Value) (σ : List (Var × SVal))
      (E : Diva.Env) (m : Nat), zs.length = vs.length →
      (paramArgs m ks).map (·.denote R) = vs →
      Agree σ E R → Agree (bindParams zs ks σ m) (bindVals zs vs E) R
  | [], _, _, _, _, _, _, _, h => h
  | z :: zs, k :: ks, v :: vs, σ, E, m, hl, ht, h => by
    simp only [paramArgs, List.map_cons, List.cons.injEq] at ht
    simp only [bindParams, bindVals, List.headD_cons, List.tail_cons]
    refine agree_bind zs ks vs _ _ (m + 1) (by simpa using hl) ht.2 (h.cons ?_)
    rw [← ht.1]
    cases k
    · rfl
    · rfl
  | _ :: _, [], _ :: _, _, _, _, _, ht, _ => by simp [paramArgs] at ht
  | _ :: _, _, [], _, _, _, hl, _, _ => by simp at hl

theorem sbelow_bind {k : Nat} :
    ∀ (zs : List Var) (ks : List ParamKind) (σ : List (Var × SVal)) (m : Nat), SBelow k σ →
      m + zs.length ≤ k → SBelow k (bindParams zs ks σ m)
  | [], _, _, _, h, _ => h
  | z :: zs, ks, σ, m, h, hk => by
    simp only [bindParams]
    refine sbelow_bind zs ks.tail _ (m + 1) (SBelow.cons ?_ h) (by simp at hk; omega)
    have hm : m < k := by
      simp at hk
      omega
    cases ks.headD .int
    · exact hm
    · exact hm

/-- Parameters that aren't names of functions of `fs` leave the functions as they are. -/
theorem funsOk_bind {ρF : Formula.Env} {Γ : List RecFun} {fs : List (Var × Option Callable)} :
    ∀ (zs : List Var) (ws : List Value) (E : Diva.Env), (∀ z ∈ zs, findFun fs z = none) →
      FunsOk E ρF Γ fs → FunsOk (bindVals zs ws E) ρF Γ fs
  | z :: zs, w :: ws, E, hz, h => by
    simp only [bindVals]
    exact funsOk_bind zs ws _ (fun z' hz' => hz z' (List.mem_cons_of_mem _ hz'))
      (h.cons (hz z (List.mem_cons_self ..)))
  | [], _, _, _, h | _ :: _, [], _, _, h => h

/-- `∀` over parameters of the kinds `ks`: `p` holds for any values of these kinds. -/
theorem forallParams_denote {p : Formula} :
    ∀ {ks : List ParamKind} {ρ : Formula.Env}, (forallParams ks p).denote ρ →
      ∀ vs : List Value, KindsHold ks vs → p.denote (ρ.pushAll (vs.map .val))
  | [], ρ, h, [], _ => by rw [List.map_nil, pushAll_nil]; exact h
  | .int :: _, ρ, h, _ :: vs, ⟨⟨n, rfl⟩, hk⟩ => by
    rw [List.map_cons, ← push_pushAll]
    exact forallParams_denote (h n trivial) vs hk
  | .val :: _, ρ, h, v :: vs, ⟨_, hk⟩ => by
    rw [List.map_cons, ← pushV_pushAll]
    exact forallParams_denote (h v trivial) vs hk
  | [], _, _, _ :: _, hk | _ :: _, _, _, [], hk => hk.elim

/-- The values `vs` of the kinds `ks`, from the numbered entry `n` on, are the arguments
    `paramArgs n ks`. -/
theorem paramArgs_denote : ∀ {ks : List ParamKind} {vs : List Value} {ρ : Formula.Env} {n : Nat},
    ρ.tmps.length = n → KindsHold ks vs →
      (paramArgs n ks).map (·.denote (ρ.pushAll (vs.map .val))) = vs
  | [], [], _, _, _, _ => rfl
  | k :: ks, v :: vs, ρ, n, hn, ⟨hk, hks⟩ => by
    rw [paramArgs, List.map_cons, List.map_cons]
    have hv : (ρ.pushAll (.val v :: vs.map .val)).tmps.getD n (.val .unit) = .val v := by
      simp [Formula.Env.pushAll, List.getD_eq_getElem?_getD, List.getElem?_append_right, hn]
    have htl := paramArgs_denote (ks := ks) (vs := vs) (ρ := ρ.pushV v) (n := n + 1)
      (by rw [length_pushV, hn]) hks
    rw [pushV_pushAll] at htl
    rw [htl]
    congr 1
    cases k
    · obtain ⟨m, rfl⟩ := hk
      simp only [ParamKind.arg, VTerm.denote, Term.denote, hv, Slot.value, toInt]
    · simp only [ParamKind.arg, VTerm.denote, hv, Slot.value]
  | [], _ :: _, _, _, _, hk | _ :: _, [], _, _, _, hk => hk.elim

/-- `KindsHold` gives one value for each kind. -/
theorem KindsHold.length : ∀ {ks : List ParamKind} {vs : List Value}, KindsHold ks vs →
    vs.length = ks.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [KindsHold.length h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem paramArgs_below : ∀ {n : Nat} {ks : List ParamKind},
    ∀ t ∈ paramArgs n ks, t.Below (n + ks.length)
  | _, [], t, ht => by simp [paramArgs] at ht
  | n, k :: ks, t, ht => by
    simp only [paramArgs, List.mem_cons] at ht
    rcases ht with rfl | ht
    · have hn : n < n + (k :: ks).length := by simp
      cases k
      · exact hn
      · exact hn
    · have h := paramArgs_below t ht
      simp only [List.length_cons]
      rw [show n + (ks.length + 1) = n + 1 + ks.length by omega]
      exact h

/-- `wpBody` of `b`, from `wp` of its body after all its parameters, for all their
    arguments `ws`. -/
theorem wpBody_of_all {S : Contracts} {Γ : List RecFun} {sp : FunSpec} :
    ∀ (b : Expr) (vs : List Value) (E : Diva.Env),
      (∀ ws : List Value, ws.length = (splitLams b).1.length → ∀ μ, sp.pre (vs ++ ws) μ →
        wp S Γ (splitLams b).2 (fun c μ' => sp.post (vs ++ ws) μ c.value μ')
          (bindVals (splitLams b).1 ws E) μ) →
      wpBody S Γ sp vs E b
  | .lam y e, vs, E, h => by
    show ∀ v, wpBody S Γ sp (vs ++ [v]) ((y, v) :: E) e
    intro v
    refine wpBody_of_all e (vs ++ [v]) ((y, v) :: E) fun ws hws μ hpre => ?_
    have := h (v :: ws) (by simp [splitLams, hws]) μ (by simpa using hpre)
    simpa [splitLams, bindVals] using this
  | .int _, vs, E, h | .bool _, vs, E, h | .unit, vs, E, h | .var _, vs, E, h
  | .app .., vs, E, h | .letin .., vs, E, h | .letrec .., vs, E, h | .letand .., vs, E, h
  | .binop .., vs, E, h | .ite .., vs, E, h | .assert .., vs, E, h | .nil, vs, E, h
  | .cons .., vs, E, h | .matchList .., vs, E, h | .alloc .., vs, E, h | .get .., vs, E, h
  | .set .., vs, E, h | .len .., vs, E, h | .listLen .., vs, E, h | .ref .., vs, E, h
  | .deref .., vs, E, h | .assign .., vs, E, h | .ctor .., vs, E, h | .raise .., vs, E, h
  | .tryw .., vs, E, h | .ctorCase .., vs, E, h | .record .., vs, E, h | .field .., vs, E, h
  | .setField .., vs, E, h => by
    intro μ hpre
    simpa [splitLams, bindVals] using h [] rfl μ (by simpa using hpre)

/-- The body of a function is smaller than the function. -/
theorem sizeOf_splitLams (e : Expr) : sizeOf (splitLams e).2 ≤ sizeOf e := by
  induction e with
  | lam y b ih =>
    simp only [splitLams]
    simp
    omega
  | _ => simp [splitLams]

/-- `gen` is sound: if `P` holds after the steps of `e` in `ρF`, and `P` with the value of
    `e` gives `K`, then `wp` of `e` holds for `K`. -/
theorem gen_sound {S : Contracts} {locals : List (Var × LocalFn)} :
    ∀ {e : Expr} {Γ : List RecFun} {fs : List (Var × Option Callable)} {σ : List (Var × SVal)}
      {n : Nat} {st : Option STerm} {g : Gen}, gen locals fs σ n st e = some g →
    ∀ {ρF : Formula.Env} {ρ : Diva.Env} {μ : Store} {K : CPost} {P : Formula},
      FunsOk ρ ρF Γ fs → LocalsOk S locals ρF → ρF.tmps.length = n → Agree σ ρ ρF → SBelow n σ →
      StoreBelow n st → StoreIs ρF st μ →
      (wrap g.steps P).denote ρF →
      (∀ ns c μ', ns.length = tmps g.steps → P.denote (ρF.pushAll ns) →
        g.val.Of Γ (ρF.pushAll ns) c → StoreIs (ρF.pushAll ns) g.store μ' → K c μ') →
      wp S Γ e K ρ μ
  | .int k, Γ, fs, _, _, _, _, hg, ρF, _, μ, _, _, _, _, _, _, _, _, hst, hw, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp only [wp]
    exact hK [] _ μ rfl (by rw [pushAll_nil]; exact hw) (SVal.of_val rfl) (by rw [pushAll_nil]; exact hst)
  | .bool b, Γ, fs, _, _, _, _, hg, ρF, _, μ, _, _, _, _, _, _, _, _, hst, hw, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp only [wp]
    exact hK [] _ μ rfl (by rw [pushAll_nil]; exact hw)
      (SVal.of_val ⟨b, rfl, by cases b <;> simp [Formula.denote]⟩) (by rw [pushAll_nil]; exact hst)
  | .unit, Γ, fs, _, _, _, _, hg, ρF, _, μ, _, _, _, _, _, _, _, _, hst, hw, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp only [wp]
    exact hK [] _ μ rfl (by rw [pushAll_nil]; exact hw) (SVal.of_val rfl) (by rw [pushAll_nil]; exact hst)
  | .var x, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, _, _, hag, _, _, hst, hw, hK => by
    simp only [gen] at hg
    split at hg
    case h_1 i c hx =>
      simp only [Option.some.injEq] at hg
      subst hg
      obtain ⟨g', hi, hfind, hk, hl, hb, hc⟩ := findFun_some hfs hx
      simp only [wp, hfind]
      refine ⟨hl, hK [] (.start g') μ rfl (by rw [pushAll_nil]; exact hw) ?_
        (by rw [pushAll_nil]; exact hst)⟩
      rw [pushAll_nil]
      exact ⟨g', hi, rfl, hk.symm, rfl, hb, hc⟩
    case h_2 => cases hg
    case h_3 hx =>
      simp only [Option.map_eq_some_iff] at hg
      obtain ⟨s, hs, rfl⟩ := hg
      obtain ⟨v, hv, his⟩ := hag x s hs
      simp only [wp, findFun_none hfs hx]
      exact ⟨v, hv, hK [] (.val v) μ rfl (by rw [pushAll_nil]; exact hw)
        (SVal.of_val (by rw [pushAll_nil]; exact his)) (by rw [pushAll_nil]; exact hst)⟩
  | .binop op a b, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, sv⟩, hbv, rfl⟩ := hg
    have oka := gen_ok hga hσ
    have okb := gen_ok hgb (hσ.mono (Nat.le_add_right _ _))
    obtain ⟨hna, hnb⟩ := binVal_not_fn hbv
    simp only [wrap_append] at hw
    simp only [wp]
    have sa := gen_store_ok hga hσ hsb
    have sb := gen_store_ok hgb (hσ.mono (Nat.le_add_right _ _)) sa
    refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun na ca μ₁ hla hwa hca hsa => ?_
    obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca (intArg_not_fn hna)
    have hl1 : (ρF.pushAll na).tmps.length = n + tmps ga.steps := by
      rw [length_pushAll, hn, hla]
    refine gen_sound hgb (hfs.pushAll na) (hL.pushAll na) hl1 (hag.pushAll (by rw [hn]; exact hσ) na)
      (hσ.mono (Nat.le_add_right _ _)) sa hsa hwa
      fun nb cb μ₂ hlb hwb hcb hsb2 => ?_
    obtain ⟨vb, rfl, hvb⟩ := SVal.of_not_fn hcb (intArg_not_fn hnb)
    have hl2 : ((ρF.pushAll na).pushAll nb).tmps.length = n + tmps ga.steps + tmps gb.steps := by
      rw [length_pushAll, hl1, hlb]
    have hva' := (SVal.is_pushAll nb (by rw [hl1]; exact oka)).mpr hva
    -- the first operand as an integer
    obtain ⟨ns1, hl1', hw1, hia⟩ := intArg_sound hl2 (oka.mono (by omega)) hva' hwb
    have hl3 : (((ρF.pushAll na).pushAll nb).pushAll ns1).tmps.length =
        n + tmps ga.steps + tmps gb.steps +
          tmps (intArg (n + tmps ga.steps + tmps gb.steps) ga.val).1 := by
      rw [length_pushAll, hl2, hl1']
    have hvb' := (SVal.is_pushAll ns1 (by rw [hl2]; exact okb)).mpr hvb
    -- the second operand as an integer
    obtain ⟨ns2, hl2', hw2, hib⟩ := intArg_sound hl3 (okb.mono (by omega)) hvb' hw1
    have hia' := (SVal.is_pushAll ns2 (by rw [hl3]; exact (intArg_ok (oka.mono (by omega))))).mpr hia
    obtain ⟨hc, hP⟩ := hw2
    obtain ⟨v, hv, hsv⟩ := binVal_sound hbv hia' hib hc
    simp only [wrap] at hP
    rw [pushAll_append, pushAll_append, pushAll_append] at hP hsv
    have hs3 := StoreIs.more (ms := ns1 ++ ns2) (by rw [hl2]; exact sb) hsb2
    rw [pushAll_append] at hs3
    exact ⟨v, hv, hK (na ++ (nb ++ (ns1 ++ ns2))) (.val v) μ₂
      (by simp [tmps_append, tmps, hla, hlb, hl1', hl2']) hP (SVal.of_val hsv) hs3⟩
  | .nil, Γ, fs, _, _, _, _, hg, ρF, _, μ, _, _, _, _, _, _, _, _, hst, hw, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp only [wp]
    exact hK [] _ μ rfl (by rw [pushAll_nil]; exact hw) (SVal.of_val rfl) (by rw [pushAll_nil]; exact hst)
  | .cons a b, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gb, hgb, ⟨c, sv⟩, hcv, rfl⟩ := hg
    have oka := gen_ok hga hσ
    obtain ⟨hna, hnb⟩ := consVal_not_fn hcv
    simp only [wrap_append] at hw
    simp only [wp]
    have sa := gen_store_ok hga hσ hsb
    refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun na ca μ₁ hla hwa hca hsa => ?_
    obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca hna
    have hl1 : (ρF.pushAll na).tmps.length = n + tmps ga.steps := by
      rw [length_pushAll, hn, hla]
    refine gen_sound hgb (hfs.pushAll na) (hL.pushAll na) hl1 (hag.pushAll (by rw [hn]; exact hσ) na)
      (hσ.mono (Nat.le_add_right _ _)) sa hsa hwa
      fun nb cb μ₂ hlb hwb hcb hsb2 => ?_
    obtain ⟨vb, rfl, hvb⟩ := SVal.of_not_fn hcb hnb
    obtain ⟨hc, hP⟩ := hwb
    have hva' := (SVal.is_pushAll nb (by rw [hl1]; exact oka)).mpr hva
    obtain ⟨hl, hsv⟩ := consVal_sound hcv hva' hvb hc
    simp only [wrap] at hP
    rw [pushAll_append] at hP hsv hsb2
    exact ⟨hl, hK (na ++ nb) (.val (.cons va vb)) μ₂ (by simp [tmps_append, tmps, hla, hlb]) hP
      (SVal.of_val hsv) hsb2⟩
  | .listLen a, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, ⟨c, sv⟩, hlv, rfl⟩ := hg
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun na ca μ₁ hla hwa hca hsa => ?_
    obtain ⟨ta, _, hta, _, _⟩ := lenVal_some hlv
    obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca (by simp [hta])
    obtain ⟨hc, hP⟩ := hwa
    obtain ⟨hl, hsv⟩ := lenVal_sound hlv hva hc
    simp only [wrap] at hP
    exact ⟨hl, hK na (.val (.int va.lengthNat)) μ₁ (by simp [tmps_append, tmps, hla]) hP
      (SVal.of_val hsv) hsa⟩
  | .matchList s a x xs b, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨_, hnd, gs, hgs, v, hv, cl, hcl, ga, hga, gb, hgb, ⟨hj1, w⟩, hj, rfl⟩ := hg
    simp only [need_eq_some, Bool.and_eq_true, Option.isNone_iff_eq_none] at hnd
    obtain ⟨hfx, hfxs⟩ := hnd
    have oks : v.Below (n + tmps gs.steps) := by
      have h := gen_ok hgs hσ
      rw [asList_some hv] at h
      exact h
    have oka := gen_ok hga (hσ.mono (Nat.le_add_right _ _))
    have hσb : SBelow (n + tmps gs.steps + tmps ga.steps + 2)
        ((xs, .val (.tmp (n + tmps gs.steps + tmps ga.steps + 1))) ::
          (x, .val (.tmp (n + tmps gs.steps + tmps ga.steps))) :: σ) :=
      SBelow.cons (show _ < _ by omega) (SBelow.cons (show _ < _ by omega) (hσ.mono (by omega)))
    have okb := gen_ok hgb hσb
    have hpb : (Formula.veq v .nil).Below (n + tmps gs.steps) := ⟨oks, trivial⟩
    obtain ⟨hta, hea⟩ := joinVal_not_fn hj
    obtain ⟨hvok, hwb⟩ := joinVal_ok hj (hpb.mono (by omega)) (oka.mono (by omega)) okb
    simp only [wrap_append] at hw
    simp only [wp]
    have ss := gen_store_ok hgs hσ hsb
    have sa := gen_store_ok hga (hσ.mono (Nat.le_add_right _ _)) ss
    have sb := gen_store_ok hgb hσb (ss.mono (by omega))
    refine gen_sound hgs hfs hL hn hag hσ hsb hst hw fun nc cc μ₁ hlc hwc hcc hsc => ?_
    rw [asList_some hv] at hcc
    obtain ⟨vs, rfl, hvs⟩ := hcc
    simp only [SVal.Is] at hvs
    subst hvs
    obtain ⟨hcd, hwc⟩ := hwc
    rw [wrap_append, wrap_append] at hwc
    have hl1 : (ρF.pushAll nc).tmps.length = n + tmps gs.steps := by
      rw [length_pushAll, hn, hlc]
    have hp1 : (Formula.veq v .nil).Below (ρF.pushAll nc).tmps.length := by rw [hl1]; exact hpb
    have hag1 := hag.pushAll (by rw [hn]; exact hσ) nc
    -- after the branch taken: the numbered integer of the `match`, its fact, and the store
    have join : ∀ (ns : List Slot) (r : Value) (μ' : Store),
        ns.length = tmps ga.steps + (2 + tmps gb.steps) →
        (wrap (hyps hj1) (wrap (joinSt (n + tmps gs.steps + tmps ga.steps + 2 + tmps gb.steps +
          hj1.length) (.veq v .nil) ga.store gb.store).1 P)).denote ((ρF.pushAll nc).pushAll ns) →
        ((Formula.veq v .nil).denote ((ρF.pushAll nc).pushAll ns) ∧
            StoreIs ((ρF.pushAll nc).pushAll ns) ga.store μ' ∨
          ¬ (Formula.veq v .nil).denote ((ρF.pushAll nc).pushAll ns) ∧
            StoreIs ((ρF.pushAll nc).pushAll ns) gb.store μ') →
        (∀ nv, HypsHold hj1 ((ρF.pushAll nc).pushAll ns) nv →
          w.Is (((ρF.pushAll nc).pushAll ns).pushAll (nv.map .int)) r) → K (.val r) μ' := by
      intro ns r μ' hl hw3 hs3 hs
      have hl3 : ((ρF.pushAll nc).pushAll ns).tmps.length =
          n + tmps gs.steps + tmps ga.steps + 2 + tmps gb.steps := by
        rw [length_pushAll, hl1, hl]
        omega
      obtain ⟨nj, hlj, hPj, hrj, hsj⟩ := hypsJoin_sound hl3 hvok (hpb.mono (by omega))
        (sa.mono (by omega)) sb hwb hw3 hs3 hs
      rw [pushAll_append, pushAll_append] at hPj hrj hsj
      exact hK (nc ++ (ns ++ nj)) (.val r) μ'
        (by simp [tmps_append, tmps_guard, tmps_hyps, tmps, guard, hlc, hl, hlj]; omega)
        hPj (SVal.of_val hrj) hsj
    refine ⟨listCond_sound hcl hcd, fun hnil => ?_, fun vh vt hcons => ?_⟩
    · -- the branch `[]`
      have hpd : (Formula.veq v .nil).denote (ρF.pushAll nc) := hnil
      have hwa := wrap_guard_true hp1 hpd hwc
      refine gen_sound hga (hfs.pushAll nc) (hL.pushAll nc) hl1 hag1 (hσ.mono (by omega)) ss hsc hwa
        fun na ca μ₂ hla hwa' hca hsa2 => ?_
      obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca hta
      have hl2 : ((ρF.pushAll nc).pushAll na).tmps.length =
          n + tmps gs.steps + tmps ga.steps := by
        rw [length_pushAll, hl1, hla]
      have hnp : ¬ (Formula.not (.veq v .nil)).denote ((ρF.pushAll nc).pushAll na) := fun h =>
        h ((Formula.denote_pushAll na _ hp1).mpr hpd)
      obtain ⟨nb, hlb, hwb⟩ := wrap_guard_false
        (show (Formula.not (.veq v .nil)).Below _ by rw [hl2]; exact hpb.mono (by omega)) hnp hwa'
      have hlb' : nb.length = 2 + tmps gb.steps := by
        rw [hlb, tmps_append]
        rfl
      have hl3 : (((ρF.pushAll nc).pushAll na).pushAll nb).tmps.length =
          n + tmps gs.steps + tmps ga.steps + 2 + tmps gb.steps := by
        rw [length_pushAll, hl2, hlb']
        omega
      rw [pushAll_append] at hwb hl3
      have hs3 := StoreIs.more (ms := nb) (by rw [hl2]; exact sa) hsa2
      have hp3 : (Formula.veq v .nil).denote ((ρF.pushAll nc).pushAll (na ++ nb)) :=
        (Formula.denote_pushAll _ _ hp1).mpr hpd
      rw [wrap_append] at hwb
      refine join (na ++ nb) va μ₂ (by simp [hla, hlb']) hwb
        (.inl ⟨hp3, hs3⟩) fun nv hnv => ?_
      rw [← hl3] at hj
      refine ((joinVal_sound hj (by rw [hl3]; exact hpb.mono (by omega))
        (by rw [hl3]; exact oka.mono (by omega)) (by rw [hl3]; exact okb) hnv) va).1 ?_ ?_
      · exact (Formula.denote_pushAll _ _ hp1).mpr hpd
      · rw [← pushAll_append]
        exact (SVal.is_pushAll nb (by rw [hl2]; exact oka)).mpr hva
    · -- the branch `::`: the head and the tail are the two numbered values
      have hcons' : v.denote (ρF.pushAll nc) = .cons vh vt := hcons
      have hpd : ¬ (Formula.veq v .nil).denote (ρF.pushAll nc) := by
        simp [Formula.denote, VTerm.denote, hcons']
      obtain ⟨na, hla, hwa⟩ := wrap_guard_false hp1 hpd hwc
      have hl2 : ((ρF.pushAll nc).pushAll na).tmps.length =
          n + tmps gs.steps + tmps ga.steps := by
        rw [length_pushAll, hl1, hla]
      have hnp : (Formula.not (.veq v .nil)).denote ((ρF.pushAll nc).pushAll na) := fun h =>
        hpd ((Formula.denote_pushAll na _ hp1).mp h)
      have hwb := wrap_guard_true
        (show (Formula.not (.veq v .nil)).Below _ by rw [hl2]; exact hpb.mono (by omega)) hnp hwa
      rw [wrap_append] at hwb
      have hvb2 : v.Below ((ρF.pushAll nc).pushAll na).tmps.length := by
        rw [hl2]
        exact oks.mono (by omega)
      have hv2 : v.denote ((ρF.pushAll nc).pushAll na) = .cons vh vt := by
        rw [VTerm.denote_pushAll _ na (by rw [hl1]; exact oks)]
        exact hcons'
      have hf := cons_fact hvb2 hv2
      have ⟨eh, et⟩ := vtmp_push2 ((ρF.pushAll nc).pushAll na) vh vt
      rw [hl2] at hf eh et
      have hwb2 := hwb vh trivial vt hf
      have e3 : (((ρF.pushAll nc).pushAll na).pushV vh).pushV vt =
          ((ρF.pushAll nc).pushAll na).pushAll [vh, vt] := by
        simp [Formula.Env.pushV, pushAll_append]
      rw [e3] at hwb2 eh et
      have hl3 : (((ρF.pushAll nc).pushAll na).pushAll [vh, vt]).tmps.length =
          n + tmps gs.steps + tmps ga.steps + 2 := by
        rw [length_pushAll, hl2]
        rfl
      have hag2 := (hag1.pushAll (by rw [hl1]; exact hσ.mono (by omega)) na).pushAll
        (by rw [hl2]; exact hσ.mono (by omega)) [vh, vt]
      have hagB := (hag2.cons (x := x) (s := .val (.tmp (n + tmps gs.steps + tmps ga.steps)))
        (v := vh) eh.symm).cons (x := xs)
        (s := .val (.tmp (n + tmps gs.steps + tmps ga.steps + 1))) (v := vt) et.symm
      have hfsB := (((hfs.pushAll nc).pushAll na).pushAll [vh, vt]).cons (v := vh) hfx |>.cons
        (v := vt) hfxs
      have hsc2 := StoreIs.pushAll [vh, vt] (by rw [hl2]; exact ss.mono (by omega))
        (StoreIs.pushAll na (by rw [hl1]; exact ss) hsc)
      refine gen_sound hgb hfsB (((hL.pushAll nc).pushAll na).pushAll [vh, vt]) hl3 hagB hσb
        (ss.mono (by omega)) hsc2 hwb2 fun nb cb μ₂ hlb hwb' hcb hsb2 => ?_
      obtain ⟨vb, rfl, hvb⟩ := SVal.of_not_fn hcb hea
      have hl4 : ((((ρF.pushAll nc).pushAll na).pushAll [vh, vt]).pushAll nb).tmps.length =
          n + tmps gs.steps + tmps ga.steps + 2 + tmps gb.steps := by
        rw [length_pushAll, hl3, hlb]
      rw [pushAll_append, pushAll_append] at hwb' hl4 hvb hsb2
      have hp4 : ¬ (Formula.veq v .nil).denote
          ((ρF.pushAll nc).pushAll (na ++ ([.val vh, .val vt] ++ nb))) := fun h =>
        hpd ((Formula.denote_pushAll _ _ hp1).mp h)
      rw [wrap_append] at hwb'
      refine join (na ++ ([.val vh, .val vt] ++ nb)) vb μ₂ (by simp [hla, hlb]; omega) hwb'
        (.inr ⟨hp4, hsb2⟩) fun nv hnv => ?_
      rw [← hl4] at hj
      refine ((joinVal_sound hj (by rw [hl4]; exact hpb.mono (by omega))
        (by rw [hl4]; exact oka.mono (by omega)) (by rw [hl4]; exact okb) hnv) vb).2 ?_ hvb
      exact fun h => hpd ((Formula.denote_pushAll _ _ hp1).mp h)
  | .letin x a b, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen] at hg
    split at hg
    case isTrue => cases hg
    case isFalse hx =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hg
      obtain ⟨ga, hga, ⟨hxs, sx⟩, hnv, gb, hgb, rfl⟩ := hg
      have hx' : findFun fs x = none := by simpa using hx
      have oka := gen_ok hga hσ
      obtain ⟨hxok, hxb⟩ := nameVal_ok hnv oka
      simp only [wrap_append] at hw
      simp only [wp]
      have sa := gen_store_ok hga hσ hsb
      refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun na ca μ₁ hla hwa hca hsa => ?_
      obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca (nameVal_not_fn hnv)
      have hl1 : (ρF.pushAll na).tmps.length = n + tmps ga.steps := by
        rw [length_pushAll, hn, hla]
      obtain ⟨nx, hnx⟩ := hxok.hold hl1
      have hwx := wrap_hyps hwa hnx
      rw [← hl1] at hnv
      have hsx := nameVal_sound hnv (by rw [hl1]; exact oka) hnx hva
      have hl2 : ((ρF.pushAll na).pushAll (nx.map .int)).tmps.length = n + tmps ga.steps + hxs.length := by
        rw [length_pushAll, hl1, List.length_map, hnx.length]
      have hag' : Agree σ ρ ((ρF.pushAll na).pushAll (nx.map .int)) := by
        rw [pushAll_append]
        exact hag.pushAll (by rw [hn]; exact hσ) _
      refine gen_sound hgb (((hfs.pushAll na).pushAll (nx.map .int)).cons hx') ((hL.pushAll na).pushAll (nx.map .int)) hl2 (hag'.cons hsx)
        (SBelow.cons hxb (hσ.mono (by omega))) (sa.mono (by omega))
        (StoreIs.pushAll (nx.map .int) (by rw [hl1]; exact sa) hsa) hwx
        fun nb cb μ₂ hlb hwb hcb hsb2 => ?_
      rw [pushAll_append, pushAll_append] at hwb hcb hsb2
      exact hK (na ++ (nx.map .int ++ nb)) cb μ₂
        (by simp [tmps_append, tmps_hyps, hla, hlb, hnx.length]) (by simpa using hwb)
        (by simpa using hcb) hsb2
  | .ite c t e, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, gt, hgt, ge, hge, ⟨hv, sv, jv⟩, hj, rfl⟩ := hg
    have hcv := asBool_some hp
    have okc := gen_ok hgc hσ
    have okt := gen_ok hgt (hσ.mono (by omega))
    have oke := gen_ok hge (hσ.mono (by omega))
    have hpb : p.Below (n + tmps gc.steps) := by
      rw [hcv] at okc
      exact okc
    simp only [wrap_append] at hw
    simp only [wp]
    have sc := gen_store_ok hgc hσ hsb
    have stt := gen_store_ok hgt (hσ.mono (by omega)) sc
    -- `k`: the numbered integers before the `intArg` steps of the branches
    generalize hk : n + tmps gc.steps + tmps gt.steps + tmps ge.steps = k at hj hw hK
    generalize gt.val.mixed ge.val = cm at hj hw hK
    have okt' := intArgIf_ok (c := cm) (show gt.val.Below k by rw [← hk]; exact okt.mono (by omega))
    have oke' := intArgIf_ok (c := cm) (m := k + tmps (intArgIf cm k gt.val).1)
      (show ge.val.Below _ by rw [← hk]; exact oke.mono (by omega))
    obtain ⟨hta, hea⟩ := joinValSt_not_fn hj
    have hta' := intArgIf_not_fn hta
    have hea' := intArgIf_not_fn hea
    obtain ⟨_, hvb⟩ := joinValSt_ok hj (hpb.mono (by omega)) (okt'.mono (by omega)) oke'
    have ste := gen_store_ok hge (hσ.mono (by omega)) (sc.mono (by omega))
    have stt' : StoreBelow k gt.store := by rw [← hk]; exact stt.mono (by omega)
    have ste' : StoreBelow k ge.store := by rw [← hk]; exact ste.mono (by omega)
    refine gen_sound hgc hfs hL hn hag hσ hsb hst hw fun nc cc μ₁ hlc hwc hcc hsc => ?_
    rw [hcv] at hcc
    obtain ⟨_, rfl, b, rfl, hb⟩ := hcc
    have hl1 : (ρF.pushAll nc).tmps.length = n + tmps gc.steps := by
      rw [length_pushAll, hn, hlc]
    have hp1 : p.Below (ρF.pushAll nc).tmps.length := by rw [hl1]; exact hpb
    have hag1 := hag.pushAll (by rw [hn]; exact hσ) nc
    -- after the branch taken and its `intArg` steps: the value and the store of the `if`.
    -- `ρ3` is the formula environment after the steps of both branches.
    have join : ∀ (ρ3 : Formula.Env) (ns : List Slot) (v : Value) (μ' : Store),
        ρ3.tmps.length = k → ns.length = tmps (intArgIf cm k gt.val).1 +
          tmps (intArgIf cm (k + tmps (intArgIf cm k gt.val).1) ge.val).1 →
        (∃ ms, ρ3 = (ρF.pushAll nc).pushAll ms ∧ ms.length = tmps gt.steps + tmps ge.steps) →
        (wrap (hyps hv) (wrap jv (wrap (joinSt (k + tmps (intArgIf cm k gt.val).1 +
          tmps (intArgIf cm (k + tmps (intArgIf cm k gt.val).1) ge.val).1 + hv.length +
          tmps jv) p gt.store ge.store).1 P))).denote (ρ3.pushAll ns) →
        (p.denote ρ3 ∧ (intArgIf cm k gt.val).2.Is (ρ3.pushAll ns) v ∧ StoreIs ρ3 gt.store μ' ∨
          ¬ p.denote ρ3 ∧
            (intArgIf cm (k + tmps (intArgIf cm k gt.val).1) ge.val).2.Is (ρ3.pushAll ns) v ∧
            StoreIs ρ3 ge.store μ') →
        K (.val v) μ' := by
      intro ρ3 ns v μ' hl3 hl hms hw3 hb3
      obtain ⟨ms, rfl, hlm⟩ := hms
      have hl4 : (((ρF.pushAll nc).pushAll ms).pushAll ns).tmps.length =
          k + tmps (intArgIf cm k gt.val).1 +
            tmps (intArgIf cm (k + tmps (intArgIf cm k gt.val).1) ge.val).1 := by
        rw [length_pushAll, hl3, hl]
        omega
      have hp4 : p.denote (((ρF.pushAll nc).pushAll ms).pushAll ns) ↔
          p.denote ((ρF.pushAll nc).pushAll ms) :=
        Formula.denote_pushAll ns _ (by rw [hl3]; exact hpb.mono (by omega))
      -- the value of the `if`
      have hab : p.denote (((ρF.pushAll nc).pushAll ms).pushAll ns) ∧
            (intArgIf cm k gt.val).2.Is (((ρF.pushAll nc).pushAll ms).pushAll ns) v ∨
          ¬ p.denote (((ρF.pushAll nc).pushAll ms).pushAll ns) ∧
            (intArgIf cm (k + tmps (intArgIf cm k gt.val).1) ge.val).2.Is
              (((ρF.pushAll nc).pushAll ms).pushAll ns) v := by
        cases hb3 with
        | inl h => exact .inl ⟨hp4.mpr h.1, h.2.1⟩
        | inr h => exact .inr ⟨fun h' => h.1 (hp4.mp h'), h.2.1⟩
      rw [← hl4] at hj
      obtain ⟨nv, hlv, hP, hsv⟩ := joinValSt_sound hj (by rw [hl4]; exact hpb.mono (by omega))
        (by rw [hl4]; exact okt'.mono (by omega)) (by rw [hl4]; exact oke') hab hw3
      -- the store of the `if`: `xs` are the slots after `ms`
      rw [pushAll_append] at hP hsv
      generalize hxs : ns ++ nv = xs at hP hsv
      have hl5 : (((ρF.pushAll nc).pushAll ms).pushAll xs).tmps.length =
          k + tmps (intArgIf cm k gt.val).1 +
            tmps (intArgIf cm (k + tmps (intArgIf cm k gt.val).1) ge.val).1 + hv.length +
            tmps jv := by
        rw [length_pushAll, hl3, ← hxs, List.length_append, hlv, hl]
        omega
      have hp5 : p.denote (((ρF.pushAll nc).pushAll ms).pushAll xs) ↔
          p.denote ((ρF.pushAll nc).pushAll ms) :=
        Formula.denote_pushAll xs _ (by rw [hl3]; exact hpb.mono (by omega))
      have hs5 : p.denote (((ρF.pushAll nc).pushAll ms).pushAll xs) ∧
            StoreIs (((ρF.pushAll nc).pushAll ms).pushAll xs) gt.store μ' ∨
          ¬ p.denote (((ρF.pushAll nc).pushAll ms).pushAll xs) ∧
            StoreIs (((ρF.pushAll nc).pushAll ms).pushAll xs) ge.store μ' := by
        cases hb3 with
        | inl h => exact .inl ⟨hp5.mpr h.1, StoreIs.pushAll xs (by rw [hl3]; exact stt') h.2.2⟩
        | inr h =>
          exact .inr ⟨fun h' => h.1 (hp5.mp h'), StoreIs.pushAll xs (by rw [hl3]; exact ste') h.2.2⟩
      obtain ⟨nj, hlj, hPj, hsj⟩ := joinSt_sound hl5 (hpb.mono (by omega))
        (stt'.mono (by omega)) (ste'.mono (by omega)) hs5 hP
      have hsv' := (SVal.is_pushAll nj (by rw [hl5]; exact hvb)).mpr hsv
      simp only [pushAll_append] at hPj hsv' hsj
      exact hK (nc ++ (ms ++ xs ++ nj)) (.val v) μ'
        (by simp [← hxs, tmps_append, tmps_guard, tmps_hyps, hlc, hlm, hl, hlv, hlj]; omega)
        (by simpa [List.append_assoc] using hPj) (SVal.of_val (by simpa [List.append_assoc] using hsv'))
        (by simpa [List.append_assoc] using hsj)
    refine ⟨rfl, fun hbt => ?_, fun hbf => ?_⟩
    · obtain rfl : b = true := by cases hbt; rfl
      have hpd : p.denote (ρF.pushAll nc) := hb.mp rfl
      have hwt := wrap_guard_true hp1 hpd hwc
      refine gen_sound hgt (hfs.pushAll nc) (hL.pushAll nc) hl1 hag1 (hσ.mono (by omega)) sc hsc hwt
        fun nt ct μ₂ hlt hwt' hct hst2 => ?_
      obtain ⟨vt, rfl, hvt⟩ := SVal.of_not_fn hct hta'
      have hl2 : ((ρF.pushAll nc).pushAll nt).tmps.length =
          n + tmps gc.steps + tmps gt.steps := by
        rw [length_pushAll, hl1, hlt]
      have hnp : ¬ (Formula.not p).denote ((ρF.pushAll nc).pushAll nt) := fun h =>
        h ((Formula.denote_pushAll nt _ hp1).mpr hpd)
      -- the steps of the other branch don't run
      obtain ⟨ne, hle, hwe⟩ := wrap_guard_false
        (show (Formula.not p).Below _ by rw [hl2]; exact hpb.mono (by omega)) hnp hwt'
      have hl3 : (((ρF.pushAll nc).pushAll nt).pushAll ne).tmps.length = k := by
        rw [length_pushAll, hl2, hle, ← hk]
      have hp3 : p.denote (((ρF.pushAll nc).pushAll nt).pushAll ne) :=
        (Formula.denote_pushAll ne _ (by rw [hl2]; exact hpb.mono (by omega))).mpr
          ((Formula.denote_pushAll nt _ hp1).mpr hpd)
      -- the `intArg` steps of this branch
      have hwi := wrap_guard_true (by rw [hl3, ← hk]; exact hpb.mono (by omega)) hp3 hwe
      have hvt3 : gt.val.Is (((ρF.pushAll nc).pushAll nt).pushAll ne) vt :=
        (SVal.is_pushAll ne (by rw [hl2]; exact okt)).mpr hvt
      obtain ⟨ni, hli, hwi', hvi⟩ := intArgIf_sound hl3
        (show gt.val.Below k by rw [← hk]; exact okt.mono (by omega)) hvt3 hwi
      have hl5 : ((((ρF.pushAll nc).pushAll nt).pushAll ne).pushAll ni).tmps.length =
          k + tmps (intArgIf cm k gt.val).1 := by
        rw [length_pushAll, hl3, hli]
      have hnp5 : ¬ (Formula.not p).denote ((((ρF.pushAll nc).pushAll nt).pushAll ne).pushAll ni) :=
        fun h => h ((Formula.denote_pushAll ni _ (by rw [hl3, ← hk]; exact hpb.mono (by omega))).mpr hp3)
      -- the `intArg` steps of the other branch don't run
      obtain ⟨nie, hlie, hwh⟩ := wrap_guard_false
        (show (Formula.not p).Below _ by rw [hl5, ← hk]; exact hpb.mono (by omega)) hnp5 hwi'
      have hs3 := StoreIs.more (ms := ne) (by rw [hl2]; exact stt) hst2
      rw [← pushAll_append] at hs3
      refine join (((ρF.pushAll nc).pushAll nt).pushAll ne) (ni ++ nie) vt μ₂ hl3
        (by simp [hli, hlie]) ⟨nt ++ ne, by rw [pushAll_append], by simp [hlt, hle]⟩
        (by rw [← pushAll_append]; exact hwh) (.inl ⟨hp3, ?_, hs3⟩)
      rw [← pushAll_append]
      exact (SVal.is_pushAll nie (by rw [hl5]; exact okt')).mpr hvi
    · obtain rfl : b = false := by cases hbf; rfl
      have hpd : ¬ p.denote (ρF.pushAll nc) := fun h => by simpa using hb.mpr h
      -- the steps of the other branch don't run
      obtain ⟨nt, hlt, hwt⟩ := wrap_guard_false hp1 hpd hwc
      have hl2 : ((ρF.pushAll nc).pushAll nt).tmps.length =
          n + tmps gc.steps + tmps gt.steps := by
        rw [length_pushAll, hl1, hlt]
      have hnp : (Formula.not p).denote ((ρF.pushAll nc).pushAll nt) := fun h =>
        hpd ((Formula.denote_pushAll nt _ hp1).mp h)
      have hwe := wrap_guard_true
        (show (Formula.not p).Below _ by rw [hl2]; exact hpb.mono (by omega)) hnp hwt
      refine gen_sound hge ((hfs.pushAll nc).pushAll nt) ((hL.pushAll nc).pushAll nt) hl2 (hag1.pushAll (by rw [hl1]; exact hσ.mono (by omega)) nt)
        (hσ.mono (by omega)) (sc.mono (by omega))
        (StoreIs.pushAll nt (by rw [hl1]; exact sc) hsc) hwe fun ne ce μ₂ hle hwe' hce hse2 => ?_
      obtain ⟨ve, rfl, hve⟩ := SVal.of_not_fn hce hea'
      have hl3 : (((ρF.pushAll nc).pushAll nt).pushAll ne).tmps.length = k := by
        rw [length_pushAll, hl2, hle, ← hk]
      have hnp3 : ¬ p.denote (((ρF.pushAll nc).pushAll nt).pushAll ne) := fun h =>
        hpd ((Formula.denote_pushAll nt _ hp1).mp
          ((Formula.denote_pushAll ne _ (by rw [hl2]; exact hpb.mono (by omega))).mp h))
      -- the `intArg` steps of the other branch don't run
      obtain ⟨ni, hli, hwi⟩ := wrap_guard_false (by rw [hl3, ← hk]; exact hpb.mono (by omega)) hnp3 hwe'
      have hl5 : ((((ρF.pushAll nc).pushAll nt).pushAll ne).pushAll ni).tmps.length =
          k + tmps (intArgIf cm k gt.val).1 := by
        rw [length_pushAll, hl3, hli]
      have hp5 : (Formula.not p).denote ((((ρF.pushAll nc).pushAll nt).pushAll ne).pushAll ni) :=
        fun h => hnp3 ((Formula.denote_pushAll ni _ (by rw [hl3, ← hk]; exact hpb.mono (by omega))).mp h)
      -- the `intArg` steps of this branch
      have hwi2 := wrap_guard_true (show (Formula.not p).Below _ by rw [hl5, ← hk]; exact hpb.mono (by omega)) hp5 hwi
      have hve5 : ge.val.Is ((((ρF.pushAll nc).pushAll nt).pushAll ne).pushAll ni) ve :=
        (SVal.is_pushAll ni (by rw [hl3, ← hk]; exact oke.mono (by omega))).mpr hve
      obtain ⟨nie, hlie, hwh, hvie⟩ := intArgIf_sound hl5
        (show ge.val.Below _ by rw [← hk]; exact oke.mono (by omega)) hve5 hwi2
      have hs3 := hse2
      refine join (((ρF.pushAll nc).pushAll nt).pushAll ne) (ni ++ nie) ve μ₂ hl3
        (by simp [hli, hlie]) ⟨nt ++ ne, by rw [pushAll_append], by simp [hlt, hle]⟩
        (by rw [← pushAll_append]; exact hwh) (.inr ⟨hnp3, ?_, hs3⟩)
      rw [← pushAll_append]
      exact hvie
  | .assert c, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gc, hgc, p, hp, rfl⟩ := hg
    simp only [wrap_append] at hw
    by_cases hc : c = .bool false
    · subst hc
      simp only [gen, Option.some.injEq] at hgc
      subst hgc
      simp only [SVal.asCond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      exact hw.1.elim
    · rw [wp_assert hc]
      refine gen_sound hgc hfs hL hn hag hσ hsb hst hw fun nc cc μ₁ hlc hwc hcc hsc => ?_
      obtain ⟨v, rfl, hv⟩ := SVal.of_not_fn hcc (asCond_not_fn hp)
      obtain ⟨hpd, hP⟩ := hwc
      exact ⟨(asCond_is hp hv).mp hpd, hK nc (.val .unit) μ₁ (by simp [tmps_append, tmps, hlc]) hP (SVal.of_val rfl) hsc⟩
  | .app f a, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨gf, hgf, ga, hga, hg⟩ := hg
    have okf := gen_ok hgf hσ
    have oka := gen_ok hga (hσ.mono (Nat.le_add_right _ _))
    split at hg
    case h_1 c ts t hf ha =>
      by_cases hstore : c.store
      case pos =>
        simp only [hstore, ↓reduceIte] at hg
        -- a function with global variables: the precondition on the store before the call,
        -- then the result and the store after, with the postcondition
        simp only [Option.map_eq_some_iff] at hg
        obtain ⟨s, hs, rfl⟩ := hg
        rw [hf] at okf
        have okt := asArg_below ha oka
        simp only [wrap_append] at hw
        simp only [wp]
        have sf := gen_store_ok hgf hσ hsb
        have sa := gen_store_ok hga (hσ.mono (Nat.le_add_right _ _)) sf
        rw [hs] at sa
        refine gen_sound hgf hfs hL hn hag hσ hsb hst hw fun nf cf μ₁ hlf hwf hcf hsf => ?_
        rw [hf] at hcf
        obtain ⟨g', hi, hfn, hleft, hargs, hob, hlink⟩ := hcf
        have hl1 : (ρF.pushAll nf).tmps.length = n + tmps gf.steps := by
          rw [length_pushAll, hn, hlf]
        refine gen_sound hga (hfs.pushAll nf) (hL.pushAll nf) hl1
          (hag.pushAll (by rw [hn]; exact hσ) nf) (hσ.mono (Nat.le_add_right _ _)) sf hsf hwf
          fun na ca μ₂ hla hwa hca hsa => ?_
        obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca (asArg_not_fn ha)
        obtain rfl := asArg_is ha hva
        have hl2 : ((ρF.pushAll nf).pushAll na).tmps.length =
            n + tmps gf.steps + tmps ga.steps := by
          rw [length_pushAll, hl1, hla]
        -- the contract of the function, on the stores
        rw [← Callable.link_pushAll na hob] at hlink
        simp only [Callable.Link, hstore, ↓reduceIte] at hlink
        obtain ⟨⟨lpre, lpost⟩, hgives⟩ := hlink
        -- the arguments
        have hts := map_vdenote_pushAll na (ρ := ρF.pushAll nf) (by rw [hl1]; exact okf)
        have hvals : calleeArgs cf ++ [t.denote ((ρF.pushAll nf).pushAll na)] =
            (ts ++ [t]).map (·.denote ((ρF.pushAll nf).pushAll na)) := by
          rw [hargs, List.map_append, hts]
          rfl
        -- the store before the call
        have hμ₂ : s.denote ((ρF.pushAll nf).pushAll na) = μ₂ := by
          rw [hs] at hsa
          exact hsa
        obtain ⟨hpre, hpost⟩ := hwa
        have hpre' : c.spre ((ρF.pushAll nf).pushAll na) μ₂
            ((ts ++ [t]).map (·.denote ((ρF.pushAll nf).pushAll na))) := by
          simpa only [Callable.spre, Formula.denote, List.map_cons, List.map_nil, hμ₂,
            List.append_assoc, List.map_append, map_int_denote] using hpre
        simp only [Callee.value]
        refine step_last hfn hleft (by rw [hvals]; exact lpre _ μ₂ hpre') fun v μ' hv => ?_
        rw [hvals] at hv
        have hq := lpost _ μ₂ v μ' hpre' hv
        -- the result `v` is the numbered entry `m`, and the store after is the numbered store
        -- `m + 1`
        have hfit := hgives.fits hv
        have hP1 := ResKind.step_sound hfit hpost
        have e3 : (((ρF.pushAll nf).pushAll na).pushAll [c.res.slot v]).pushS μ' =
            ((ρF.pushAll nf).pushAll na).pushAll [c.res.slot v, .store μ'] := by
          simp [Formula.Env.pushS, Formula.Env.pushAll, List.append_assoc]
        have hs3 := stmp_pushS (((ρF.pushAll nf).pushAll na).pushAll [c.res.slot v]) μ'
        simp only [length_pushAll, hl2, List.length_singleton] at hs3
        rw [e3] at hs3
        have hv3 : (c.res.term (n + tmps gf.steps + tmps ga.steps)).denote
            (((ρF.pushAll nf).pushAll na).pushAll [c.res.slot v, .store μ']) = v := by
          rw [← hl2]
          exact ResKind.term_denote [.store μ'] hfit
        have his : (c.res.sval (n + tmps gf.steps + tmps ga.steps)).Is
            (((ρF.pushAll nf).pushAll na).pushAll [c.res.slot v, .store μ']) v := by
          rw [← hl2]
          exact ResKind.sval_is [.store μ'] hfit
        have hbelow : ∀ u ∈ ts ++ [t], u.Below ((ρF.pushAll nf).pushAll na).tmps.length := by
          rw [hl2]
          intro u hu
          simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact (okf u hu).mono (by omega)
          · exact okt
        have hts3 := map_vdenote_pushAll [c.res.slot v, .store μ'] hbelow
        have hs3' : s.denote (((ρF.pushAll nf).pushAll na).pushAll [c.res.slot v, .store μ']) = μ₂ := by
          rw [STerm.denote_pushAll _ _ (by rw [hl2]; exact sa), hμ₂]
        have hob2 : ∀ u ∈ c.outer, u.Below ((ρF.pushAll nf).pushAll na).tmps.length :=
          fun u hu => Term.Below.mono (by rw [length_pushAll]; omega) (hob u hu)
        have hA : (Formula.appS (2 * c.spec + 2) [s, .tmp (n + tmps gf.steps + tmps ga.steps + 1)]
            (c.outer.map .int ++ ts ++ [t, c.res.term (n + tmps gf.steps + tmps ga.steps)])).denote
              ((((ρF.pushAll nf).pushAll na).pushAll [c.res.slot v]).pushS μ') := by
          rw [e3]
          show Formula.Env.spreds _ _ (List.map _ _) (List.map _ _)
          have hl : c.outer.map .int ++ ts ++ [t, c.res.term (n + tmps gf.steps + tmps ga.steps)] =
              c.outer.map .int ++ ((ts ++ [t]) ++ [c.res.term (n + tmps gf.steps + tmps ga.steps)]) := by
            simp
          rw [hl, List.map_append, List.map_append, hts3, map_int_denote,
            map_denote_pushAll _ hob2]
          simp only [List.map_cons, List.map_nil, hs3', hs3, hv3]
          exact hq
        have hP := hP1 μ' hA
        rw [e3, pushAll_append, pushAll_append] at hP
        rw [pushAll_append, pushAll_append] at hs3 his
        simp only [wrap] at hP
        exact hK (nf ++ (na ++ [c.res.slot v, Slot.store μ'])) _ μ'
          (by simp [tmps_append, tmps, hlf, hla]) hP (SVal.of_val his) hs3
      case neg =>
        -- the last argument: the precondition, then the result with the postcondition
        simp only [hstore, Bool.false_eq_true, ↓reduceIte] at hg
        cases hres : c.res
        case value =>
          -- a result that is a value: the numbered value `m`
          simp only [hres] at hg
          simp only [Option.some.injEq] at hg
          subst hg
          rw [hf] at okf
          have okt := asArg_below ha oka
          simp only [wrap_append] at hw
          simp only [wp]
          have sf := gen_store_ok hgf hσ hsb
          refine gen_sound hgf hfs hL hn hag hσ hsb hst hw fun nf cf μ₁ hlf hwf hcf hsf => ?_
          rw [hf] at hcf
          obtain ⟨g', hi, hfn, hleft, hargs, hob, hlink⟩ := hcf
          have hl1 : (ρF.pushAll nf).tmps.length = n + tmps gf.steps := by
            rw [length_pushAll, hn, hlf]
          refine gen_sound hga (hfs.pushAll nf) (hL.pushAll nf) hl1
            (hag.pushAll (by rw [hn]; exact hσ) nf)
            (hσ.mono (Nat.le_add_right _ _)) sf hsf hwf
            fun na ca μ₂ hla hwa hca hsa => ?_
          obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca (asArg_not_fn ha)
          obtain rfl := asArg_is ha hva
          have hl2 : ((ρF.pushAll nf).pushAll na).tmps.length =
              n + tmps gf.steps + tmps ga.steps := by
            rw [length_pushAll, hl1, hla]
          -- the contract of the function, where the argument is known
          rw [← Callable.link_pushAll na hob] at hlink
          simp only [Callable.Link, hstore, Bool.false_eq_true, ↓reduceIte, hres, ResKind.Link] at hlink
          obtain ⟨lpre, lpost⟩ := hlink
          -- the arguments
          have hts := map_vdenote_pushAll na (ρ := ρF.pushAll nf) (by rw [hl1]; exact okf)
          have hvals : calleeArgs cf ++ [t.denote ((ρF.pushAll nf).pushAll na)] =
              (ts ++ [t]).map (·.denote ((ρF.pushAll nf).pushAll na)) := by
            rw [hargs, List.map_append, hts]
            rfl
          obtain ⟨hpre, hpost⟩ := hwa
          have hpre' : c.pre ((ρF.pushAll nf).pushAll na)
              ((ts ++ [t]).map (·.denote ((ρF.pushAll nf).pushAll na))) := by
            simpa only [Callable.pre, Formula.denote, List.map_append, List.map_map,
              Function.comp_def, VTerm.denote, List.append_assoc] using hpre
          simp only [Callee.value]
          refine step_last hfn hleft (by rw [hvals]; exact lpre _ μ₂ hpre') fun v μ' hv => ?_
          rw [hvals] at hv
          have hq := lpost _ μ₂ v μ' hpre' hv
          -- the result is the numbered value `m`
          have hv3 := vtmp_pushV ((ρF.pushAll nf).pushAll na) v
          rw [hl2] at hv3
          have hus : ∀ u ∈ c.outer.map .int ++ ts ++ [t],
              u.Below ((ρF.pushAll nf).pushAll na).tmps.length := by
            rw [hl2]
            intro u hu
            simp only [List.mem_append, List.mem_map, List.mem_singleton] at hu
            rcases hu with (⟨w, hw, rfl⟩ | hu) | rfl
            · rw [hl1] at hob
              exact Term.Below.mono (by omega) (hob w hw)
            · exact (okf u hu).mono (by omega)
            · exact okt
          have hts2 := map_vdenote_pushAll [.val v] (ρ := (ρF.pushAll nf).pushAll na) hus
          have hP := hpost v (by
            show Formula.Env.preds _ _ (List.map _ _)
            rw [List.map_append]
            simp only [Formula.Env.pushV] at hts2 hv3
            simp only [Formula.Env.pushV, hts2, List.map_cons, List.map_nil, hv3]
            simp only [Callable.post, List.map_append, List.map_map, Function.comp_def,
              VTerm.denote, List.append_assoc] at hq ⊢
            exact hq)
          simp only [wrap] at hP
          simp only [Formula.Env.pushV, pushAll_append] at hP hv3
          exact hK (nf ++ na ++ [Slot.val v]) _ μ' (by simp [tmps_append, tmps, hlf, hla]) hP
            (SVal.of_val hv3.symm) trivial
        case int =>
          simp only [hres] at hg
          simp only [Option.some.injEq] at hg
          subst hg
          rw [hf] at okf
          have okt := asArg_below ha oka
          simp only [wrap_append] at hw
          simp only [wp]
          have sf := gen_store_ok hgf hσ hsb
          refine gen_sound hgf hfs hL hn hag hσ hsb hst hw fun nf cf μ₁ hlf hwf hcf hsf => ?_
          rw [hf] at hcf
          obtain ⟨g', hi, hfn, hleft, hargs, hob, hlink⟩ := hcf
          have hl1 : (ρF.pushAll nf).tmps.length = n + tmps gf.steps := by
            rw [length_pushAll, hn, hlf]
          refine gen_sound hga (hfs.pushAll nf) (hL.pushAll nf) hl1
            (hag.pushAll (by rw [hn]; exact hσ) nf)
            (hσ.mono (Nat.le_add_right _ _)) sf hsf hwf
            fun na ca μ₂ hla hwa hca hsa => ?_
          obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca (asArg_not_fn ha)
          obtain rfl := asArg_is ha hva
          have hl2 : ((ρF.pushAll nf).pushAll na).tmps.length =
              n + tmps gf.steps + tmps ga.steps := by
            rw [length_pushAll, hl1, hla]
          -- the contract of the function, where the argument is known
          rw [← Callable.link_pushAll na hob] at hlink
          simp only [Callable.Link, hstore, Bool.false_eq_true, ↓reduceIte, hres, ResKind.Link] at hlink
          obtain ⟨lpre, lpost⟩ := hlink
          -- the arguments
          have hts := map_vdenote_pushAll na (ρ := ρF.pushAll nf) (by rw [hl1]; exact okf)
          have hvals : calleeArgs cf ++ [t.denote ((ρF.pushAll nf).pushAll na)] =
              (ts ++ [t]).map (·.denote ((ρF.pushAll nf).pushAll na)) := by
            rw [hargs, List.map_append, hts]
            rfl
          obtain ⟨hpre, hpost⟩ := hwa
          have hpre' : c.pre ((ρF.pushAll nf).pushAll na)
              ((ts ++ [t]).map (·.denote ((ρF.pushAll nf).pushAll na))) := by
            simpa only [Callable.pre, Formula.denote, List.map_append, List.map_map,
              Function.comp_def, VTerm.denote, List.append_assoc] using hpre
          simp only [Callee.value]
          refine step_last hfn hleft (by rw [hvals]; exact lpre _ μ₂ hpre') fun v μ' hv => ?_
          rw [hvals] at hv
          obtain ⟨r, rfl, hr⟩ := lpost _ μ₂ v μ' hpre' hv
          -- the result is the numbered integer `r`
          have htmp := tmp_push ((ρF.pushAll nf).pushAll na) r
          rw [hl2] at htmp
          have hus : ∀ u ∈ c.outer.map .int ++ ts ++ [t],
              u.Below ((ρF.pushAll nf).pushAll na).tmps.length := by
            rw [hl2]
            intro u hu
            simp only [List.mem_append, List.mem_map, List.mem_singleton] at hu
            rcases hu with (⟨w, hw, rfl⟩ | hu) | rfl
            · rw [hl1] at hob
              exact Term.Below.mono (by omega) (hob w hw)
            · exact (okf u hu).mono (by omega)
            · exact okt
          have hts2 := map_vdenote_pushAll [.int r] (ρ := (ρF.pushAll nf).pushAll na) hus
          have hP := hpost r (by
            show Formula.Env.preds _ _ (List.map _ _)
            rw [List.map_append]
            simp only [Formula.Env.push] at hts2 htmp
            simp only [Formula.Env.push, hts2, List.map_cons, List.map_nil, VTerm.denote, htmp]
            simp only [Callable.post, List.map_append, List.map_map, Function.comp_def,
              VTerm.denote, List.append_assoc] at hr ⊢
            exact hr)
          simp only [wrap] at hP
          simp only [Formula.Env.push, pushAll_append] at hP htmp
          refine hK (nf ++ na ++ [.int r]) _ μ' (by simp [tmps_append, tmps, hlf, hla]) hP
            (SVal.of_val ?_) trivial
          show _ = Value.int (Term.denote _ (.tmp _))
          rw [htmp]
        case bool =>
          -- a boolean result: the numbered integer `m`, true if it isn't `0`
          simp only [hres] at hg
          simp only [Option.some.injEq] at hg
          subst hg
          rw [hf] at okf
          have okt := asArg_below ha oka
          simp only [wrap_append] at hw
          simp only [wp]
          have sf := gen_store_ok hgf hσ hsb
          refine gen_sound hgf hfs hL hn hag hσ hsb hst hw fun nf cf μ₁ hlf hwf hcf hsf => ?_
          rw [hf] at hcf
          obtain ⟨g', hi, hfn, hleft, hargs, hob, hlink⟩ := hcf
          have hl1 : (ρF.pushAll nf).tmps.length = n + tmps gf.steps := by
            rw [length_pushAll, hn, hlf]
          refine gen_sound hga (hfs.pushAll nf) (hL.pushAll nf) hl1
            (hag.pushAll (by rw [hn]; exact hσ) nf)
            (hσ.mono (Nat.le_add_right _ _)) sf hsf hwf
            fun na ca μ₂ hla hwa hca hsa => ?_
          obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca (asArg_not_fn ha)
          obtain rfl := asArg_is ha hva
          have hl2 : ((ρF.pushAll nf).pushAll na).tmps.length =
              n + tmps gf.steps + tmps ga.steps := by
            rw [length_pushAll, hl1, hla]
          -- the contract of the function, where the argument is known
          rw [← Callable.link_pushAll na hob] at hlink
          simp only [Callable.Link, hstore, Bool.false_eq_true, ↓reduceIte, hres, ResKind.Link] at hlink
          obtain ⟨lpre, lpost⟩ := hlink
          -- the arguments
          have hts := map_vdenote_pushAll na (ρ := ρF.pushAll nf) (by rw [hl1]; exact okf)
          have hvals : calleeArgs cf ++ [t.denote ((ρF.pushAll nf).pushAll na)] =
              (ts ++ [t]).map (·.denote ((ρF.pushAll nf).pushAll na)) := by
            rw [hargs, List.map_append, hts]
            rfl
          obtain ⟨hpre, hpost⟩ := hwa
          have hpre' : c.pre ((ρF.pushAll nf).pushAll na)
              ((ts ++ [t]).map (·.denote ((ρF.pushAll nf).pushAll na))) := by
            simpa only [Callable.pre, Formula.denote, List.map_append, List.map_map,
              Function.comp_def, VTerm.denote, List.append_assoc] using hpre
          simp only [Callee.value]
          refine step_last hfn hleft (by rw [hvals]; exact lpre _ μ₂ hpre') fun v μ' hv => ?_
          rw [hvals] at hv
          obtain ⟨b, rfl, hr⟩ := lpost _ μ₂ v μ' hpre' hv
          -- the result is the numbered integer `r`, `1` if `b` and `0` if not
          obtain ⟨r, rfl⟩ : ∃ r : Int, decide (r ≠ 0) = b := ⟨if b then 1 else 0, by cases b <;> decide⟩
          have htmp := tmp_push ((ρF.pushAll nf).pushAll na) r
          rw [hl2] at htmp
          have hus : ∀ u ∈ c.outer.map .int ++ ts ++ [t],
              u.Below ((ρF.pushAll nf).pushAll na).tmps.length := by
            rw [hl2]
            intro u hu
            simp only [List.mem_append, List.mem_map, List.mem_singleton] at hu
            rcases hu with (⟨w, hw, rfl⟩ | hu) | rfl
            · rw [hl1] at hob
              exact Term.Below.mono (by omega) (hob w hw)
            · exact (okf u hu).mono (by omega)
            · exact okt
          have hts2 := map_vdenote_pushAll [.int r] (ρ := (ρF.pushAll nf).pushAll na) hus
          have hP := hpost r (by
            show Formula.Env.preds _ _ (List.map _ _)
            rw [List.map_append]
            simp only [Formula.Env.push] at hts2 htmp
            simp only [Formula.Env.push, hts2, List.map_cons, List.map_nil, VTerm.denote, htmp]
            simp only [Callable.post, List.map_append, List.map_map, Function.comp_def,
              VTerm.denote, List.append_assoc] at hr ⊢
            exact hr)
          simp only [wrap] at hP
          simp only [Formula.Env.push, pushAll_append] at hP htmp
          refine hK (nf ++ na ++ [.int r]) _ μ' (by simp [tmps_append, tmps, hlf, hla]) hP
            (SVal.of_val ⟨_, rfl, ?_⟩) trivial
          simp only [Formula.denote, List.append_assoc] at htmp ⊢
          rw [htmp]
          simp [Term.denote]
    case h_2 i c ts k t hf ha =>
      -- an argument before the last one: the function waits for the next one
      simp only [Option.some.injEq] at hg
      subst hg
      rw [hf] at okf
      simp only [wrap_append] at hw
      simp only [wp]
      have sf := gen_store_ok hgf hσ hsb
      refine gen_sound hgf hfs hL hn hag hσ hsb hst hw fun nf cf μ₁ hlf hwf hcf hsf => ?_
      rw [hf] at hcf
      obtain ⟨g', hi, hfn, hleft, hargs, hob, hlink⟩ := hcf
      have hl1 : (ρF.pushAll nf).tmps.length = n + tmps gf.steps := by
        rw [length_pushAll, hn, hlf]
      refine gen_sound hga (hfs.pushAll nf) (hL.pushAll nf) hl1 (hag.pushAll (by rw [hn]; exact hσ) nf)
        (hσ.mono (Nat.le_add_right _ _)) sf hsf hwf
        fun na ca μ₂ hla hwa hca hsa => ?_
      obtain ⟨va, rfl, hva⟩ := SVal.of_not_fn hca (asArg_not_fn ha)
      obtain rfl := asArg_is ha hva
      simp only [Callee.value]
      refine step_next hfn hleft fun c' hfn' hleft' hargs' => ?_
      rw [pushAll_append] at hwa hsa
      have hob' : ∀ u ∈ c.outer, u.Below (ρF.pushAll (nf ++ na)).tmps.length := by
        intro u hu
        rw [← pushAll_append, length_pushAll]
        exact (hob u hu).mono (Nat.le_add_right _ _)
      rw [← Callable.link_pushAll na hob, pushAll_append] at hlink
      refine hK (nf ++ na) c' μ₂ (by simp [tmps_append, hlf, hla]) hwa
        ⟨g', hi, hfn', hleft', ?_, hob', hlink⟩ hsa
      have hts := map_vdenote_pushAll na (ρ := ρF.pushAll nf) (by rw [hl1]; exact okf)
      rw [hargs', hargs, ← hts, ← pushAll_append, List.map_append]
      rfl
    case h_3 => cases hg
  | .letrec f x b e₂, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    obtain ⟨l, os, gb, ge, hj, hos, hff, hσf, hxs, hkl, hgb, hge, hnf, rfl⟩ := gen_letrec hg
    have hσ0 : SBelow ρF.tmps.length σ := by rw [hn]; exact hσ
    obtain ⟨hlk, hob⟩ := outerInts_ok hag hσ0 hos
    obtain ⟨c, hc, hlink⟩ := hL f l hj
    have hBL := hlink ρ _ hlk
    simp only [wrap] at hw
    obtain ⟨hbody, hw2⟩ := hw
    rw [wp]
    refine ⟨c, hc, ?_⟩
    intro G
    obtain ⟨j, ys, ks, store, res⟩ := l
    cases store
    case true =>
      simp only [LocalFn.firstParam, LocalFn.bodyStore, LocalFn.bodyCheck,
        ↓reduceIte] at hgb hbody hBL
      -- `f` can be called in `e₂` and in its body, with its contract on the stores
      have hfs' : FunsOk ((f, .clos [(f, x, b)] x b ρ) :: ρ) ρF (G :: Γ)
          ((f, some ⟨(x :: (splitLams b).1).length, j, os, true, res⟩) :: fs) := by
        refine ⟨rfl, ⟨by simp [G], ?_, hob, hBL.1.1, hBL.2⟩, hfs.cons hff⟩
        simp [G, RecFun.clos, lams_splitLams]
      have hag' : Agree σ ((f, .clos [(f, x, b)] x b ρ) :: ρ) ρF := hag.cons_none hσf
      refine ⟨?_, gen_sound hge hfs' hL hn hag' hσ hsb hst hw2 fun ns c' μ' hl hp hof hs =>
        hK ns c' μ' (by simpa [tmps] using hl) hp (hof.of_not_isFn hnf) hs⟩
      -- the body, for all the stores and the arguments
      intro va
      show wpBody S (G :: Γ) (c ρ) [va] (callEnv [(f, x, b)] x b ρ va) b
      refine wpBody_of_all b [va] _ fun ws hws μ₁ hpre => ?_
      obtain ⟨hkh, hP⟩ := hBL.1.2.1 _ μ₁ hpre
      have hk : ([va] ++ ws).length = (x :: (splitLams b).1).length := by
        rw [hkh.length, hkl]
      -- the store is the numbered store `n`, and the arguments come after it
      have hn1 : (ρF.pushS μ₁).tmps.length = n + 1 := by rw [length_pushS, hn]
      have hin := forallParams_denote (hbody μ₁ trivial) _ hkh
      have hob1 : ∀ t ∈ os, t.Below (ρF.pushS μ₁).tmps.length :=
        fun t ht => Term.Below.mono (by rw [hn1, ← hn]; omega) (hob t ht)
      have hargs : (os.map VTerm.int ++ paramArgs (n + 1) ks).map
          (·.denote ((ρF.pushS μ₁).pushAll (([va] ++ ws).map .val))) =
          (os.map (·.denote ρF)).map Value.int ++ ([va] ++ ws) := by
        rw [List.map_append, paramArgs_denote hn1 hkh, map_int_denote, map_denote_pushAll _ hob1]
        exact congrArg (· ++ _) (congrArg (List.map Value.int)
          (map_denote_pushAll [Slot.store μ₁] hob))
      have hstore1 : (STerm.tmp n).denote ((ρF.pushS μ₁).pushAll (([va] ++ ws).map .val)) = μ₁ := by
        rw [STerm.denote_pushAll _ _ (by show n < (ρF.pushS μ₁).tmps.length; omega)]
        have h1 := stmp_pushS ρF μ₁
        rw [hn] at h1
        exact h1
      have hw' := hin (by
        show Formula.Env.spreds _ _ (List.map _ _) (List.map _ _)
        rw [hargs]
        simp only [List.map_cons, List.map_nil, hstore1]
        exact hP)
      have hsz := sizeOf_splitLams b
      show wp S (G :: Γ) (splitLams b).2
        (fun c' μ' => (c ρ).post ([va] ++ ws) μ₁ c'.value μ')
        (bindVals (x :: (splitLams b).1) ([va] ++ ws) ((f, .clos [(f, x, b)] x b ρ) :: ρ)) μ₁
      have hzs : ∀ z ∈ x :: (splitLams b).1,
          findFun ((f, some ⟨(x :: (splitLams b).1).length, j, os, true, res⟩) :: fs) z =
            none := by
        intro z hz
        obtain ⟨hzf, hzn⟩ := hxs z hz
        have hfz : (f == z) = false := by simpa using fun h => hzf h.symm
        simp [findFun, hfz, hzn]
      have hlen : ((ρF.pushS μ₁).pushAll (([va] ++ ws).map .val)).tmps.length =
          n + 1 + (x :: (splitLams b).1).length := by
        rw [length_pushAll, hn1, List.length_map, hk]
      have hσ1 : SBelow (ρF.pushS μ₁).tmps.length σ := hσ0.mono (by rw [hn1, ← hn]; omega)
      have hagB := agree_bind (R := (ρF.pushS μ₁).pushAll (([va] ++ ws).map .val))
        (x :: (splitLams b).1) ks ([va] ++ ws) σ ((f, .clos [(f, x, b)] x b ρ) :: ρ) (n + 1)
        hk.symm (paramArgs_denote hn1 hkh) ((hag'.pushAll hσ0 [.store μ₁]).pushAll hσ1 _)
      have hσB := sbelow_bind (x :: (splitLams b).1) ks σ (n + 1) (hσ.mono (by omega))
        (Nat.le_refl _)
      have hsB : StoreBelow (n + 1 + (x :: (splitLams b).1).length) (some (.tmp n)) := by
        show n < n + 1 + (x :: (splitLams b).1).length
        omega
      refine gen_sound (ρF := (ρF.pushS μ₁).pushAll (([va] ++ ws).map .val)) hgb
        (funsOk_bind _ _ _ hzs ((hfs'.pushAll [.store μ₁]).pushAll _))
        ((hL.pushAll _).pushAll _) hlen hagB hσB hsB hstore1 hw' fun nb c' μ' _ hp hof hs' => ?_
      -- the result and the store at the end: the postcondition holds on them
      cases hs2 : gb.store
      case none =>
        simp only [hs2, stResPost] at hp
        exact hp.elim
      case some s' =>
        cases ht : gb.val.asArg
        case none =>
          simp only [hs2, stResPost, ht] at hp
          exact hp.elim
        case some t =>
          obtain ⟨v, rfl, hv⟩ := SVal.of_not_fn hof (asArg_not_fn ht)
          have hvt := asArg_is ht hv
          rw [hs2] at hs'
          simp only [StoreIs] at hs'
          have hb : ∀ u ∈ os.map VTerm.int ++ paramArgs (n + 1) ks,
              u.Below ((ρF.pushS μ₁).pushAll (([va] ++ ws).map .val)).tmps.length := by
            rw [hlen, ← hkl]
            intro u hu
            rcases List.mem_append.mp hu with hu | hu
            · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
              rw [hn] at hob
              exact Term.Below.mono (by omega) (hob w hw)
            · exact paramArgs_below u hu
          have hsb1 : (STerm.tmp n).Below
              ((ρF.pushS μ₁).pushAll (([va] ++ ws).map .val)).tmps.length := by
            show n < _
            rw [hlen]
            omega
          have hq : ρF.spreds (2 * j + 2) [μ₁, μ'] ((os.map (·.denote ρF)).map .int ++
              (([va] ++ ws) ++ [v])) := by
            have h2 := hp
            simp only [hs2, stResPost, ht] at h2
            change Formula.Env.spreds _ _ (List.map _ _) (List.map _ _) at h2
            rw [List.map_append (l₁ := os.map VTerm.int ++ paramArgs (n + 1) ks),
              map_vdenote_pushAll nb hb, hargs, List.append_assoc] at h2
            simp only [List.map_cons, List.map_nil, STerm.denote_pushAll _ nb hsb1, hstore1, hs',
              ← hvt] at h2
            exact h2
          exact hBL.1.2.2 ([va] ++ ws) μ₁ v μ' hP hq
    simp only [LocalFn.firstParam, LocalFn.bodyStore, LocalFn.bodyCheck, Bool.false_eq_true,
      ↓reduceIte] at hgb hbody hBL
    -- `f` can be called in `e₂` and in its body, with its contract
    have hfs' : FunsOk ((f, .clos [(f, x, b)] x b ρ) :: ρ) ρF (G :: Γ)
        ((f, some ⟨(x :: (splitLams b).1).length, j, os, false, .int⟩) :: fs) := by
      refine ⟨rfl, ⟨by simp [G], ?_, hob, hBL.1⟩, hfs.cons hff⟩
      simp [G, RecFun.clos, lams_splitLams]
    have hag' : Agree σ ((f, .clos [(f, x, b)] x b ρ) :: ρ) ρF := hag.cons_none hσf
    refine ⟨?_, gen_sound hge hfs' hL hn hag' hσ hsb hst hw2 fun ns c' μ' hl hp hof hs =>
      hK ns c' μ' (by simpa [tmps] using hl) hp (hof.of_not_isFn hnf) hs⟩
    -- the body, for all the arguments
    intro va
    show wpBody S (G :: Γ) (c ρ) [va] (callEnv [(f, x, b)] x b ρ va) b
    refine wpBody_of_all b [va] _ fun ws hws μ₁ hpre => ?_
    obtain ⟨hkh, hP⟩ := hBL.2.1 _ μ₁ hpre
    have hk : ([va] ++ ws).length = (x :: (splitLams b).1).length := by
      rw [hkh.length, hkl]
    -- the arguments are the numbered entries from `n` on
    have hin := forallParams_denote hbody _ hkh
    have hargs : (os.map VTerm.int ++ paramArgs n ks).map
        (·.denote (ρF.pushAll (([va] ++ ws).map .val))) =
        (os.map (·.denote ρF)).map Value.int ++ ([va] ++ ws) := by
      rw [List.map_append, map_int_denote, map_denote_pushAll _ hob, paramArgs_denote hn hkh]
    have hw' := hin (by
      show Formula.Env.preds _ _ (List.map _ _)
      rw [hargs]
      exact hP)
    have hsz := sizeOf_splitLams b
    show wp S (G :: Γ) (splitLams b).2
      (fun c' μ' => (c ρ).post ([va] ++ ws) μ₁ c'.value μ')
      (bindVals (x :: (splitLams b).1) ([va] ++ ws) ((f, .clos [(f, x, b)] x b ρ) :: ρ)) μ₁
    have hzs : ∀ z ∈ x :: (splitLams b).1,
        findFun ((f, some ⟨(x :: (splitLams b).1).length, j, os, false, .int⟩) :: fs) z = none := by
      intro z hz
      obtain ⟨hzf, hzn⟩ := hxs z hz
      have hfz : (f == z) = false := by simpa using fun h => hzf h.symm
      simp [findFun, hfz, hzn]
    have hlen : (ρF.pushAll (([va] ++ ws).map .val)).tmps.length =
        n + (x :: (splitLams b).1).length := by
      rw [length_pushAll, hn, List.length_map, hk]
    have hagB := agree_bind (R := ρF.pushAll (([va] ++ ws).map .val)) (x :: (splitLams b).1) ks
      ([va] ++ ws) σ ((f, .clos [(f, x, b)] x b ρ) :: ρ) n hk.symm (paramArgs_denote hn hkh)
      (hag'.pushAll hσ0 _)
    have hσB := sbelow_bind (x :: (splitLams b).1) ks σ n
      (hσ.mono (Nat.le_add_right n (x :: (splitLams b).1).length)) (Nat.le_refl _)
    refine gen_sound hgb (funsOk_bind _ _ _ hzs (hfs'.pushAll _)) (hL.pushAll _) hlen hagB hσB
      trivial trivial hw' fun nb c' μ' _ hp hof _ => ?_
    -- the result: the postcondition holds on it
    cases hv : gb.val
    case int t =>
      rw [hv] at hp hof
      obtain ⟨_, rfl, rfl⟩ := hof
      have hb : ∀ u ∈ os.map VTerm.int ++ paramArgs n ks,
          u.Below (ρF.pushAll (([va] ++ ws).map .val)).tmps.length := by
        rw [hlen, ← hkl]
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
          rw [hn] at hob
          exact Term.Below.mono (Nat.le_add_right _ _) (hob w hw)
        · exact paramArgs_below u hu
      have hp' : ρF.preds (2 * j + 2) ((os.map (·.denote ρF)).map .int ++
          (([va] ++ ws) ++
            [.int (t.denote ((ρF.pushAll (([va] ++ ws).map .val)).pushAll nb))])) := by
        have h2 := hp
        simp only [resPost, Formula.denote] at h2
        rw [List.map_append (l₁ := os.map VTerm.int ++ paramArgs n ks), map_vdenote_pushAll nb hb,
          hargs, List.append_assoc] at h2
        exact h2
      exact hBL.2.2 ([va] ++ ws) μ₁ _ μ' hP hp'
    case bool => rw [hv] at hp; exact hp.elim
    case unit => rw [hv] at hp; exact hp.elim
    case val => rw [hv] at hp; exact hp.elim
    case fn => rw [hv] at hp; exact hp.elim
    case never => rw [hv] at hp; exact hp.elim
  | .ref _ e, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, s, hs, t, ht, rfl⟩ := hg
    have se := gen_store_ok hge hσ hsb
    rw [hs] at se
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hge hfs hL hn hag hσ hsb hst hw fun ne ce μ₁ hle hwe hce hse => ?_
    obtain ⟨ve, rfl, hve⟩ := SVal.of_not_fn hce (asArg_not_fn ht)
    obtain rfl := asArg_is ht hve
    rw [hs] at hse
    have hl1 : (ρF.pushAll ne).tmps.length = n + tmps ge.steps := by
      rw [length_pushAll, hn, hle]
    obtain ⟨w, hok, hP, hv, -, hs2⟩ :=
      opSteps_val (o := .ref t) hl1 se (asArg_below ht (gen_ok hge hσ)) hse hwe
    -- `ref` gives the cell after those of `μ₁`
    obtain rfl : Value.ref μ₁.length = w := Outcome.ok.inj hok
    simp only [pushAll_append] at hP hv hs2
    exact hK _ (.val _) _ (by simp [tmps_append, tmps, opSteps, hle]) hP (SVal.of_val hv) hs2
  | .deref r, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gr, hgr, s, hs, t, ht, rfl⟩ := hg
    have sr := gen_store_ok hgr hσ hsb
    rw [hs] at sr
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hgr hfs hL hn hag hσ hsb hst hw fun nr cr μ₁ hlr hwr hcr hsr => ?_
    rw [asList_some ht] at hcr
    obtain ⟨vr, rfl, hvr⟩ := hcr
    simp only [SVal.Is] at hvr
    subst hvr
    rw [hs] at hsr
    have hl1 : (ρF.pushAll nr).tmps.length = n + tmps gr.steps := by
      rw [length_pushAll, hn, hlr]
    obtain ⟨w, hok, hP, hv, hs1, -⟩ :=
      opSteps_val (o := .deref t) hl1 sr (asList_below ht (gen_ok hgr hσ)) hsr hwr
    refine ⟨w, hok, ?_⟩
    simp only [pushAll_append] at hP hv hs1
    exact hK _ (.val w) μ₁ (by simp [tmps_append, tmps, opSteps, hlr]) hP (SVal.of_val hv) hs1
  | .assign r e, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gr, hgr, ge, hge, s, hs, t, ht, u, hu, rfl⟩ := hg
    have okr := gen_ok hgr hσ
    have sr := gen_store_ok hgr hσ hsb
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hgr hfs hL hn hag hσ hsb hst hw fun nr cr μ₁ hlr hwr hcr hsr => ?_
    rw [asList_some ht] at hcr
    obtain ⟨vr, rfl, hvr⟩ := hcr
    simp only [SVal.Is] at hvr
    subst hvr
    have hl1 : (ρF.pushAll nr).tmps.length = n + tmps gr.steps := by
      rw [length_pushAll, hn, hlr]
    refine gen_sound hge (hfs.pushAll nr) (hL.pushAll nr) hl1 (hag.pushAll (by rw [hn]; exact hσ) nr)
      (hσ.mono (Nat.le_add_right _ _)) sr hsr hwr fun ne ce μ₂ hle hwe hce hse => ?_
    obtain ⟨ve, rfl, hve⟩ := SVal.of_not_fn hce (asArg_not_fn hu)
    obtain rfl := asArg_is hu hve
    rw [hs] at hse
    -- `r` was read before `e`
    have ea : t.denote ((ρF.pushAll nr).pushAll ne) = t.denote (ρF.pushAll nr) :=
      VTerm.denote_pushAll _ _ (by rw [hl1]; exact asList_below ht okr)
    obtain ⟨w, hok, hP, hs2⟩ := check_ok (o := .assign t u) hse hwe
    simp only [Formula.Op.denote, ea] at hok hs2
    refine ⟨w, hok, ?_⟩
    obtain rfl := assignV_unit hok
    simp only [pushAll_append] at hP hs2 ⊢
    exact hK _ (.val .unit) _ (by simp [tmps_append, tmps, hlr, hle]) hP (SVal.of_val rfl) hs2
  | .alloc _ k e, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gk, hgk, ge, hge, s, hs, tk, htk, te, hte, rfl⟩ := hg
    have okk := gen_ok hgk hσ
    have oke := gen_ok hge (hσ.mono (Nat.le_add_right _ _))
    have sk := gen_store_ok hgk hσ hsb
    have se := gen_store_ok hge (hσ.mono (Nat.le_add_right _ _)) sk
    rw [hs] at se
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hgk hfs hL hn hag hσ hsb hst hw fun nk ck μ₁ hlk hwk hck hsk => ?_
    obtain ⟨vk, rfl, hvk⟩ := SVal.of_not_fn hck (asArg_not_fn htk)
    obtain rfl := asArg_is htk hvk
    have hl1 : (ρF.pushAll nk).tmps.length = n + tmps gk.steps := by
      rw [length_pushAll, hn, hlk]
    refine gen_sound hge (hfs.pushAll nk) (hL.pushAll nk) hl1 (hag.pushAll (by rw [hn]; exact hσ) nk)
      (hσ.mono (Nat.le_add_right _ _)) sk hsk hwk fun ne ce μ₂ hle hwe hce hse => ?_
    obtain ⟨ve, rfl, hve⟩ := SVal.of_not_fn hce (asArg_not_fn hte)
    obtain rfl := asArg_is hte hve
    rw [hs] at hse
    have hl2 : ((ρF.pushAll nk).pushAll ne).tmps.length = n + tmps gk.steps + tmps ge.steps := by
      rw [length_pushAll, hl1, hle]
    -- the size was computed before the initial value
    have ek : tk.denote ((ρF.pushAll nk).pushAll ne) = tk.denote (ρF.pushAll nk) :=
      VTerm.denote_pushAll _ _ (by rw [hl1]; exact asArg_below htk okk)
    obtain ⟨w, hok, hP, hv, -, hs2⟩ := opSteps_val (o := .alloc tk te) hl2 se
      ⟨(asArg_below htk okk).mono (by omega), asArg_below hte oke⟩ hse hwe
    simp only [Formula.Op.denote, ek] at hok hs2
    refine ⟨w, hok, ?_⟩
    simp only [pushAll_append] at hP hv hs2 ⊢
    exact hK _ (.val w) _ (by simp [tmps_append, tmps, opSteps, hlk, hle]) hP (SVal.of_val hv) hs2
  | .get a i, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gi, hgi, s, hs, ta, hta, ti, hti, rfl⟩ := hg
    have oka := gen_ok hga hσ
    have oki := gen_ok hgi (hσ.mono (Nat.le_add_right _ _))
    have sa := gen_store_ok hga hσ hsb
    have si := gen_store_ok hgi (hσ.mono (Nat.le_add_right _ _)) sa
    rw [hs] at si
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun na ca μ₁ hla hwa hca hsa => ?_
    rw [asList_some hta] at hca
    obtain ⟨va, rfl, hva⟩ := hca
    simp only [SVal.Is] at hva
    subst hva
    have hl1 : (ρF.pushAll na).tmps.length = n + tmps ga.steps := by
      rw [length_pushAll, hn, hla]
    refine gen_sound hgi (hfs.pushAll na) (hL.pushAll na) hl1 (hag.pushAll (by rw [hn]; exact hσ) na)
      (hσ.mono (Nat.le_add_right _ _)) sa hsa hwa fun ni ci μ₂ hli hwi hci hsi => ?_
    obtain ⟨vi, rfl, hvi⟩ := SVal.of_not_fn hci (asArg_not_fn hti)
    obtain rfl := asArg_is hti hvi
    rw [hs] at hsi
    have hl2 : ((ρF.pushAll na).pushAll ni).tmps.length = n + tmps ga.steps + tmps gi.steps := by
      rw [length_pushAll, hl1, hli]
    -- the array was computed before the index
    have ea : ta.denote ((ρF.pushAll na).pushAll ni) = ta.denote (ρF.pushAll na) :=
      VTerm.denote_pushAll _ _ (by rw [hl1]; exact asList_below hta oka)
    obtain ⟨w, hok, hP, hv, hs1, -⟩ := opSteps_val (o := .get ta ti) hl2 si
      ⟨(asList_below hta oka).mono (by omega), asArg_below hti oki⟩ hsi hwi
    simp only [Formula.Op.denote, ea] at hok
    refine ⟨w, hok, ?_⟩
    simp only [pushAll_append] at hP hv hs1
    exact hK _ (.val w) μ₂ (by simp [tmps_append, tmps, opSteps, hla, hli]) hP (SVal.of_val hv) hs1
  | .set a i e, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, gi, hgi, ge, hge, s, hs, ta, hta, ti, hti, te, hte, rfl⟩ := hg
    have oka := gen_ok hga hσ
    have oki := gen_ok hgi (hσ.mono (Nat.le_add_right _ _))
    have sa := gen_store_ok hga hσ hsb
    have si := gen_store_ok hgi (hσ.mono (Nat.le_add_right _ _)) sa
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun na ca μ₁ hla hwa hca hsa => ?_
    rw [asList_some hta] at hca
    obtain ⟨va, rfl, hva⟩ := hca
    simp only [SVal.Is] at hva
    subst hva
    have hl1 : (ρF.pushAll na).tmps.length = n + tmps ga.steps := by
      rw [length_pushAll, hn, hla]
    have hag1 := hag.pushAll (by rw [hn]; exact hσ) na
    refine gen_sound hgi (hfs.pushAll na) (hL.pushAll na) hl1 hag1
      (hσ.mono (Nat.le_add_right _ _)) sa hsa hwa fun ni ci μ₂ hli hwi hci hsi => ?_
    obtain ⟨vi, rfl, hvi⟩ := SVal.of_not_fn hci (asArg_not_fn hti)
    obtain rfl := asArg_is hti hvi
    have hl2 : ((ρF.pushAll na).pushAll ni).tmps.length = n + tmps ga.steps + tmps gi.steps := by
      rw [length_pushAll, hl1, hli]
    refine gen_sound hge ((hfs.pushAll na).pushAll ni) ((hL.pushAll na).pushAll ni) hl2
      (hag1.pushAll (by rw [hl1]; exact hσ.mono (by omega)) ni) (hσ.mono (by omega)) si hsi hwi
      fun ne ce μ₃ hle hwe hce hse => ?_
    obtain ⟨ve, rfl, hve⟩ := SVal.of_not_fn hce (asArg_not_fn hte)
    obtain rfl := asArg_is hte hve
    rw [hs] at hse
    -- the array, then the index, were computed before the new value
    have ea : ta.denote (((ρF.pushAll na).pushAll ni).pushAll ne) = ta.denote (ρF.pushAll na) := by
      rw [VTerm.denote_pushAll _ ne (by rw [hl2]; exact (asList_below hta oka).mono (by omega)),
        VTerm.denote_pushAll _ ni (by rw [hl1]; exact asList_below hta oka)]
    have ei : ti.denote (((ρF.pushAll na).pushAll ni).pushAll ne) =
        ti.denote ((ρF.pushAll na).pushAll ni) :=
      VTerm.denote_pushAll _ _ (by rw [hl2]; exact asArg_below hti oki)
    obtain ⟨w, hok, hP, hs2⟩ := check_ok (o := .set ta ti te) hse hwe
    simp only [Formula.Op.denote, ea, ei] at hok hs2
    refine ⟨w, hok, ?_⟩
    obtain rfl := setV_unit hok
    simp only [pushAll_append] at hP hs2 ⊢
    exact hK _ (.val .unit) _ (by simp [tmps_append, tmps, hla, hli, hle]) hP (SVal.of_val rfl)
      hs2
  | .len a, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ga, hga, s, hs, t, ht, rfl⟩ := hg
    have sa := gen_store_ok hga hσ hsb
    rw [hs] at sa
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hga hfs hL hn hag hσ hsb hst hw fun na ca μ₁ hla hwa hca hsa => ?_
    rw [asList_some ht] at hca
    obtain ⟨va, rfl, hva⟩ := hca
    simp only [SVal.Is] at hva
    subst hva
    rw [hs] at hsa
    have hl1 : (ρF.pushAll na).tmps.length = n + tmps ga.steps := by
      rw [length_pushAll, hn, hla]
    obtain ⟨w, hok, hP, hv, hs1, -⟩ :=
      opSteps_val (o := .len t) hl1 sa (asList_below ht (gen_ok hga hσ)) hsa hwa
    refine ⟨w, hok, ?_⟩
    simp only [pushAll_append] at hP hv hs1
    exact hK _ (.val w) μ₁ (by simp [tmps_append, tmps, opSteps, hla]) hP (SVal.of_val hv) hs1
  | .ctor c e, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, o, ho, rfl⟩ := hg
    have oke := gen_ok hge hσ
    have se := gen_store_ok hge hσ hsb
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hge hfs hL hn hag hσ hsb hst hw fun ne ce μ₁ hle hwe hce hse => ?_
    obtain ⟨ve, rfl, hve⟩ := SVal.of_not_fn hce (ctorOp_not_fn ho)
    have hl1 : (ρF.pushAll ne).tmps.length = n + tmps ge.steps := by
      rw [length_pushAll, hn, hle]
    -- the value of `C e` is the numbered value after those of `e`
    have ht := vtmp_pushV (ρF.pushAll ne) (.ctor c ve)
    simp only [Formula.Env.pushV] at ht
    rw [hl1] at ht
    simp only [wrap] at hwe
    have hP := hwe (.ctor c ve) (by
      show o.denote ((ρF.pushAll ne).pushAll [Value.ctor c ve]) =
        .ok ((VTerm.tmp (n + tmps ge.steps)).denote ((ρF.pushAll ne).pushAll [Value.ctor c ve]))
      rw [VOp.denote_pushAll _ _ (by rw [hl1]; exact ctorOp_below ho oke), ctorOp_denote ho hve, ht])
    simp only [Formula.Env.pushV, pushAll_append] at hP ht
    exact hK (ne ++ [Slot.val (Value.ctor c ve)]) (.val (Value.ctor c ve)) μ₁
      (by simp [tmps_append, tmps, hle]) hP
      (SVal.of_val ht.symm) (StoreIs.more (by rw [hl1]; exact se) hse)
  | .ctorCase s c x hit miss, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb,
      hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨_, hfx, gs, hgs, v, hv, gh, hgh, gm, hgm, ⟨hj1, w⟩, hj, rfl⟩ := hg
    simp only [need_eq_some, Option.isNone_iff_eq_none] at hfx
    have oks : v.Below (n + tmps gs.steps) := by
      have h := gen_ok hgs hσ
      rw [asList_some hv] at h
      exact h
    have hσh : SBelow (n + tmps gs.steps + 1) ((x, .val (.tmp (n + tmps gs.steps))) :: σ) :=
      SBelow.cons (show _ < _ by omega) (hσ.mono (by omega))
    have okh := gen_ok hgh hσh
    have okm := gen_ok hgm (hσ.mono (by omega))
    have hpb : (Formula.vok (.payload c v)).Below (n + tmps gs.steps) := oks
    obtain ⟨hta, hea⟩ := joinVal_not_fn hj
    obtain ⟨hvok, hwb⟩ := joinVal_ok hj (hpb.mono (by omega)) (okh.mono (by omega)) okm
    have ss := gen_store_ok hgs hσ hsb
    have sh := gen_store_ok hgh hσh (ss.mono (by omega))
    have sm := gen_store_ok hgm (hσ.mono (by omega)) (ss.mono (by omega))
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hgs hfs hL hn hag hσ hsb hst hw fun nc cc μ₁ hlc hwc hcc hsc => ?_
    rw [asList_some hv] at hcc
    obtain ⟨vs, rfl, hvs⟩ := hcc
    simp only [SVal.Is] at hvs
    subst hvs
    obtain ⟨hcd, hwc⟩ := hwc
    rw [wrap_append, wrap_append] at hwc
    have hl1 : (ρF.pushAll nc).tmps.length = n + tmps gs.steps := by
      rw [length_pushAll, hn, hlc]
    have hp1 : (Formula.vok (.payload c v)).Below (ρF.pushAll nc).tmps.length := by
      rw [hl1]
      exact hpb
    have hag1 := hag.pushAll (by rw [hn]; exact hσ) nc
    -- after the branch taken: the numbered integer of the `match`, its fact, and the store
    have join : ∀ (ns : List Slot) (r : Value) (μ' : Store),
        ns.length = 1 + tmps gh.steps + tmps gm.steps →
        (wrap (hyps hj1) (wrap (joinSt (n + tmps gs.steps + 1 + tmps gh.steps + tmps gm.steps +
          hj1.length) (.vok (.payload c v)) gh.store gm.store).1 P)).denote
          ((ρF.pushAll nc).pushAll ns) →
        ((Formula.vok (.payload c v)).denote ((ρF.pushAll nc).pushAll ns) ∧
            StoreIs ((ρF.pushAll nc).pushAll ns) gh.store μ' ∨
          ¬ (Formula.vok (.payload c v)).denote ((ρF.pushAll nc).pushAll ns) ∧
            StoreIs ((ρF.pushAll nc).pushAll ns) gm.store μ') →
        (∀ nv, HypsHold hj1 ((ρF.pushAll nc).pushAll ns) nv →
          w.Is (((ρF.pushAll nc).pushAll ns).pushAll (nv.map .int)) r) → K (.val r) μ' := by
      intro ns r μ' hl hw3 hs3 hs
      have hl3 : ((ρF.pushAll nc).pushAll ns).tmps.length =
          n + tmps gs.steps + 1 + tmps gh.steps + tmps gm.steps := by
        rw [length_pushAll, hl1, hl]
        omega
      obtain ⟨nj, hlj, hPj, hrj, hsj⟩ := hypsJoin_sound hl3 hvok (hpb.mono (by omega))
        (sh.mono (by omega)) sm hwb hw3 hs3 hs
      rw [pushAll_append, pushAll_append] at hPj hrj hsj
      exact hK (nc ++ (ns ++ nj)) (.val r) μ'
        (by simp [tmps_append, tmps_guard, tmps_hyps, tmps, guard, hlc, hl, hlj]; omega)
        hPj (SVal.of_val hrj) hsj
    refine ⟨hcd, fun vh hhit => ?_, fun c' vm hmiss hne => ?_⟩
    · -- the branch `C x`: `x` is the numbered value after those of `s`
      have hhit' : v.denote (ρF.pushAll nc) = .ctor c vh := hhit
      have hpd : (Formula.vok (.payload c v)).denote (ρF.pushAll nc) := by
        show (payloadV c (v.denote (ρF.pushAll nc))).isOk = true
        rw [hhit']
        simp [payloadV, Outcome.isOk]
      have hwh := wrap_guard_true hp1 hpd hwc
      rw [wrap_append] at hwh
      have ev : v.denote ((ρF.pushAll nc).pushAll [vh]) = .ctor c vh := by
        rw [VTerm.denote_pushAll _ _ (by rw [hl1]; exact oks), hhit']
      have et := vtmp_pushV (ρF.pushAll nc) vh
      simp only [Formula.Env.pushV] at et
      rw [hl1] at et
      have hwh2 := hwh vh (by
        show payloadV c (v.denote ((ρF.pushAll nc).pushAll [vh])) =
          .ok ((VTerm.tmp _).denote ((ρF.pushAll nc).pushAll [vh]))
        rw [ev, et]
        simp [payloadV])
      have hl3 : ((ρF.pushAll nc).pushAll [vh]).tmps.length = n + tmps gs.steps + 1 := by
        rw [length_pushAll, hl1]
        rfl
      have hagH := (hag1.pushAll (by rw [hl1]; exact hσ.mono (by omega)) [vh]).cons (x := x)
        (s := .val (.tmp (n + tmps gs.steps))) (v := vh) et.symm
      have hfsH := ((hfs.pushAll nc).pushAll [vh]).cons (v := vh) hfx
      refine gen_sound hgh hfsH ((hL.pushAll nc).pushAll [vh]) hl3 hagH hσh (ss.mono (by omega))
        (StoreIs.pushAll [vh] (by rw [hl1]; exact ss) hsc) hwh2
        fun nh ch μ₂ hlh hwh' hch hsh => ?_
      obtain ⟨vb, rfl, hvb⟩ := SVal.of_not_fn hch hta
      have hl4 : (((ρF.pushAll nc).pushAll [vh]).pushAll nh).tmps.length =
          n + tmps gs.steps + 1 + tmps gh.steps := by
        rw [length_pushAll, hl3, hlh]
      -- the branch `_` is skipped
      have hnp : ¬ (Formula.not (.vok (.payload c v))).denote
          (((ρF.pushAll nc).pushAll [vh]).pushAll nh) := fun h => h (by
        rw [pushAll_append]
        exact (Formula.denote_pushAll _ _ hp1).mpr hpd)
      obtain ⟨nm, hlm, hwm⟩ := wrap_guard_false
        (show (Formula.not (.vok (.payload c v))).Below _ by rw [hl4]; exact hpb.mono (by omega))
        hnp hwh'
      have hl5 : ((((ρF.pushAll nc).pushAll [vh]).pushAll nh).pushAll nm).tmps.length =
          n + tmps gs.steps + 1 + tmps gh.steps + tmps gm.steps := by
        rw [length_pushAll, hl4, hlm]
      have hs3 := StoreIs.pushAll nm (by rw [hl4]; exact sh) hsh
      have hvb' := (SVal.is_pushAll nm (by rw [hl4]; exact okh)).mpr hvb
      rw [pushAll_append, pushAll_append] at hwm hl5 hs3 hvb'
      rw [wrap_append] at hwm
      refine join _ vb μ₂ (by simp [hlh, hlm]; omega) hwm
        (.inl ⟨(Formula.denote_pushAll _ _ hp1).mpr hpd, hs3⟩) fun nv hnv => ?_
      rw [← hl5] at hj
      refine ((joinVal_sound hj (by rw [hl5]; exact hpb.mono (by omega))
        (by rw [hl5]; exact okh.mono (by omega)) (by rw [hl5]; exact okm) hnv) vb).1 ?_ hvb'
      exact (Formula.denote_pushAll _ _ hp1).mpr hpd
    · -- the branch `_`: `s` is another constructor
      have hmiss' : v.denote (ρF.pushAll nc) = .ctor c' vm := hmiss
      have hpd : ¬ (Formula.vok (.payload c v)).denote (ρF.pushAll nc) := by
        show ¬ (payloadV c (v.denote (ρF.pushAll nc))).isOk = true
        rw [hmiss']
        simp [payloadV, hne, Outcome.isOk]
      obtain ⟨nh, hlh, hwh⟩ := wrap_guard_false hp1 hpd hwc
      have hlh' : nh.length = 1 + tmps gh.steps := by
        rw [hlh, tmps_append]
        rfl
      have hl2 : ((ρF.pushAll nc).pushAll nh).tmps.length = n + tmps gs.steps + 1 + tmps gh.steps := by
        rw [length_pushAll, hl1, hlh']
        omega
      have hnp : (Formula.not (.vok (.payload c v))).denote ((ρF.pushAll nc).pushAll nh) := fun h =>
        hpd ((Formula.denote_pushAll nh _ hp1).mp h)
      have hwm := wrap_guard_true
        (show (Formula.not (.vok (.payload c v))).Below _ by rw [hl2]; exact hpb.mono (by omega))
        hnp hwh
      have hagM := hag1.pushAll (by rw [hl1]; exact hσ.mono (by omega)) nh
      refine gen_sound hgm ((hfs.pushAll nc).pushAll nh) ((hL.pushAll nc).pushAll nh) hl2 hagM
        (hσ.mono (by omega)) (ss.mono (by omega)) (StoreIs.pushAll nh (by rw [hl1]; exact ss) hsc)
        hwm fun nm cm μ₂ hlm hwm' hcm hsm => ?_
      obtain ⟨vb, rfl, hvb⟩ := SVal.of_not_fn hcm hea
      have hl3 : (((ρF.pushAll nc).pushAll nh).pushAll nm).tmps.length =
          n + tmps gs.steps + 1 + tmps gh.steps + tmps gm.steps := by
        rw [length_pushAll, hl2, hlm]
      rw [pushAll_append] at hwm' hl3 hsm
      have hp3 : ¬ (Formula.vok (.payload c v)).denote ((ρF.pushAll nc).pushAll (nh ++ nm)) :=
        fun h => hpd ((Formula.denote_pushAll _ _ hp1).mp h)
      rw [wrap_append] at hwm'
      refine join (nh ++ nm) vb μ₂ (by simp [hlh', hlm]) hwm' (.inr ⟨hp3, hsm⟩)
        fun nv hnv => ?_
      rw [← hl3] at hj
      refine ((joinVal_sound hj (by rw [hl3]; exact hpb.mono (by omega))
        (by rw [hl3]; exact okh.mono (by omega)) (by rw [hl3]; exact okm) hnv) vb).2 ?_
        (by rw [← pushAll_append]; exact hvb)
      exact fun h => hpd ((Formula.denote_pushAll _ _ hp1).mp h)
  -- the fields run as the list `Expr.ofList es`
  | .record es, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨gl, hgl, t, ht, rfl⟩ := hg
    rw [genList_eq] at hgl
    have := sizeOf_ofList es
    have sl := gen_store_ok hgl hσ hsb
    simp only [wrap_append] at hw
    simp only [wp]
    rw [← wp_ofList]
    refine gen_sound hgl hfs hL hn hag hσ hsb hst hw fun nl cl μ₁ hll hwl hcl hsl => ?_
    rw [asList_some ht] at hcl
    obtain ⟨vl, rfl, hvl⟩ := hcl
    simp only [SVal.Is] at hvl
    subst hvl
    have hl1 : (ρF.pushAll nl).tmps.length = n + tmps gl.steps := by
      rw [length_pushAll, hn, hll]
    have hb : t.Below (ρF.pushAll nl).tmps.length := by
      rw [hl1]
      exact asList_below ht (gen_ok hgl hσ)
    -- the record is the numbered value after those of the fields
    have hv := vtmp_pushV (ρF.pushAll nl) (.record (t.denote (ρF.pushAll nl)).elems)
    simp only [Formula.Env.pushV] at hv
    rw [hl1] at hv
    simp only [wrap] at hwl
    have hP := hwl (.record (t.denote (ρF.pushAll nl)).elems) (by
      show (Formula.VOp.record t).denote ((ρF.pushAll nl).pushAll _) =
        .ok ((VTerm.tmp (n + tmps gl.steps)).denote ((ρF.pushAll nl).pushAll _))
      rw [VOp.denote_pushAll _ _ (o := .record t) hb, hv]
      rfl)
    simp only [Formula.Env.pushV, pushAll_append] at hP hv
    exact hK _ (.val _) μ₁ (by simp [tmps_append, tmps, hll]) hP (SVal.of_val hv.symm)
      (StoreIs.more (by rw [hl1]; exact sl) hsl)
  | .field e i, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, t, ht, rfl⟩ := hg
    have se := gen_store_ok hge hσ hsb
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hge hfs hL hn hag hσ hsb hst hw fun ne ce μ₁ hle hwe hce hse => ?_
    rw [asList_some ht] at hce
    obtain ⟨ve, rfl, hve⟩ := hce
    simp only [SVal.Is] at hve
    subst hve
    have hl1 : (ρF.pushAll ne).tmps.length = n + tmps ge.steps := by
      rw [length_pushAll, hn, hle]
    obtain ⟨w, hok, hP, hv⟩ :=
      vopSteps_val (o := .field i t) hl1 (asList_below ht (gen_ok hge hσ)) hwe
    refine ⟨w, hok, ?_⟩
    simp only [pushAll_append] at hP hv
    exact hK _ (.val w) μ₁ (by simp [tmps_append, tmps, vopSteps, hle]) hP (SVal.of_val hv)
      (StoreIs.more (by rw [hl1]; exact se) hse)
  | .setField e i w, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw,
      hK => by
    simp only [gen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨ge, hge, gw, hgw, t, ht, u, hu, rfl⟩ := hg
    have oke := gen_ok hge hσ
    have okw := gen_ok hgw (hσ.mono (Nat.le_add_right _ _))
    have se := gen_store_ok hge hσ hsb
    have sw := gen_store_ok hgw (hσ.mono (Nat.le_add_right _ _)) se
    simp only [wrap_append] at hw
    simp only [wp]
    refine gen_sound hge hfs hL hn hag hσ hsb hst hw fun ne ce μ₁ hle hwe hce hse => ?_
    rw [asList_some ht] at hce
    obtain ⟨ve, rfl, hve⟩ := hce
    simp only [SVal.Is] at hve
    subst hve
    have hl1 : (ρF.pushAll ne).tmps.length = n + tmps ge.steps := by
      rw [length_pushAll, hn, hle]
    refine gen_sound hgw (hfs.pushAll ne) (hL.pushAll ne) hl1 (hag.pushAll (by rw [hn]; exact hσ) ne)
      (hσ.mono (Nat.le_add_right _ _)) se hse hwe fun nw cw μ₂ hlw hww hcw hsw => ?_
    obtain ⟨vw, rfl, hvw⟩ := SVal.of_not_fn hcw (asArg_not_fn hu)
    obtain rfl := asArg_is hu hvw
    -- `e` was computed before `w`
    have ea : t.denote ((ρF.pushAll ne).pushAll nw) = t.denote (ρF.pushAll ne) :=
      VTerm.denote_pushAll _ _ (by rw [hl1]; exact asList_below ht oke)
    have hl2 : ((ρF.pushAll ne).pushAll nw).tmps.length = n + tmps ge.steps + tmps gw.steps := by
      rw [length_pushAll, hl1, hlw]
    have hob : (Formula.VOp.setField i t u).Below (n + tmps ge.steps + tmps gw.steps) :=
      ⟨(asList_below ht oke).mono (by omega), asArg_below hu okw⟩
    obtain ⟨r, hok, hP, hv⟩ := vopSteps_val hl2 hob hww
    simp only [Formula.VOp.denote, ea] at hok
    refine ⟨r, hok, ?_⟩
    simp only [pushAll_append] at hP hv hsw hl2
    exact hK _ (.val r) μ₂ (by simp [tmps_append, tmps, vopSteps, hle, hlw]) hP (SVal.of_val hv)
      (StoreIs.more (by rw [hl2]; exact sw) hsw)
  | .lam .., Γ, fs, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .letand .., Γ, fs, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [gen] at hg
  -- the step `check ff` doesn't hold, so the run never gets to `raise`
  | .raise _, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen, Option.some.injEq] at hg
    subst hg
    simp [wrap, Formula.denote] at hw
  | .tryw e _ _, Γ, fs, σ, n, st, g, hg, ρF, ρ, μ, K, P, hfs, hL, hn, hag, hσ, hsb, hst, hw, hK => by
    simp only [gen] at hg
    simp only [wp]
    exact gen_sound hg hfs hL hn hag hσ hsb hst hw hK
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- `vc` is sound: its formula, in `ρF`, gives `wp` of `e` for `K`, if `Q` gives `K`. -/
theorem vc_sound {S : Contracts} {locals : List (Var × LocalFn)} {Γ : List RecFun}
    {fs : List (Var × Option Callable)} {σ : List (Var × SVal)} {n : Nat} {e : Expr}
    {Q : SVal → Formula} {ρF : Formula.Env} {ρ : Diva.Env} {μ : Store} {K : CPost}
    (h : (vc locals fs σ n e Q).denote ρF) (hfs : FunsOk ρ ρF Γ fs) (hL : LocalsOk S locals ρF)
    (hn : ρF.tmps.length = n) (hσ : Agree σ ρ ρF) (hσb : SBelow n σ) (hμ : ρF.store = μ)
    (hQ : ∀ ns s c μ', (Q s).denote (ρF.pushAll ns) → s.Of Γ (ρF.pushAll ns) c → K c μ') :
    wp S Γ e K ρ μ := by
  unfold vc at h
  split at h
  case h_1 g hg =>
    exact gen_sound hg hfs hL hn hσ hσb trivial hμ h fun ns c μ' _ hq hc _ => hQ ns _ c μ' hq hc
  case h_2 => exact h.elim

/-- `vcSt` is sound, as `vc_sound`, where `Q` gets the store at the end. -/
theorem vcSt_sound {S : Contracts} {locals : List (Var × LocalFn)} {Γ : List RecFun}
    {fs : List (Var × Option Callable)} {σ : List (Var × SVal)} {n : Nat} {e : Expr}
    {Q : Option STerm → SVal → Formula} {int : Bool} {ρF : Formula.Env} {ρ : Diva.Env}
    {μ : Store} {K : CPost} (h : (vcSt locals fs σ n e Q int).denote ρF)
    (hfs : FunsOk ρ ρF Γ fs) (hL : LocalsOk S locals ρF) (hn : ρF.tmps.length = n)
    (hσ : Agree σ ρ ρF) (hσb : SBelow n σ) (hμ : ρF.store = μ)
    (hQ : ∀ ns st s c μ', (Q st s).denote (ρF.pushAll ns) → s.Of Γ (ρF.pushAll ns) c →
      StoreIs (ρF.pushAll ns) st μ' → K c μ') :
    wp S Γ e K ρ μ := by
  unfold vcSt at h
  split at h
  case h_1 g hg =>
    rw [wrap_append] at h
    refine gen_sound hg hfs hL hn hσ hσb trivial hμ h fun ns c μ' hl hw hc hs => ?_
    by_cases hnf : ∀ i c' ts k, g.val ≠ .fn i c' ts k
    case neg =>
      -- a function as the result: `intArgIf` keeps it, with no steps
      simp only [Classical.not_forall, Classical.not_not] at hnf
      obtain ⟨i, c', ts, k, hv⟩ := hnf
      rw [hv] at hw hc
      have hf : intArgIf int (n + tmps g.steps) (.fn i c' ts k) = ([], .fn i c' ts k) := by
        cases int <;> rfl
      rw [hf] at hw
      exact hQ ns g.store _ c μ' hw hc hs
    case pos =>
      obtain ⟨v, rfl, hv⟩ := SVal.of_not_fn hc hnf
      have hm : (ρF.pushAll ns).tmps.length = n + tmps g.steps := by
        rw [length_pushAll, hn, hl]
      obtain ⟨ns2, _, hP, hi⟩ := intArgIf_sound hm (gen_ok hg hσb) hv hw
      have hs2 := StoreIs.pushAll ns2 (by rw [hm]; exact gen_store_ok hg hσb trivial) hs
      rw [pushAll_append] at hP hi hs2
      exact hQ (ns ++ ns2) g.store _ (.val v) μ' hP (SVal.of_val hi) hs2
  case h_2 => exact h.elim

/-- `vcInt` is sound: `post` on the store at the end and the integer result gives `K`. -/
theorem vcInt_sound {S : Contracts} {locals : List (Var × LocalFn)} {Γ : List RecFun}
    {fs : List (Var × Option Callable)} {σ : List (Var × SVal)} {n : Nat} {e : Expr}
    {post : Option STerm → Term → Formula} {ρF : Formula.Env} {ρ : Diva.Env} {μ : Store}
    {K : CPost} (h : (vcInt locals fs σ n e post).denote ρF) (hfs : FunsOk ρ ρF Γ fs)
    (hL : LocalsOk S locals ρF) (hn : ρF.tmps.length = n) (hσ : Agree σ ρ ρF)
    (hσb : SBelow n σ) (hμ : ρF.store = μ)
    (hQ : ∀ ns st t c μ', (post st t).denote (ρF.pushAll ns) →
      (SVal.int t).Of Γ (ρF.pushAll ns) c → StoreIs (ρF.pushAll ns) st μ' → K c μ') :
    wp S Γ e K ρ μ := by
  unfold vcInt at h
  split at h
  case h_1 g hg =>
    rw [wrap_append] at h
    refine gen_sound hg hfs hL hn hσ hσb trivial hμ h fun ns c μ' hl hw hc hs => ?_
    -- a function as the result gives `ff`
    have hnf : ∀ i c' ts k, g.val ≠ .fn i c' ts k := by
      rintro i c' ts k hv
      rw [hv] at hw
      simp [intArg, wrap, Formula.denote] at hw
    obtain ⟨v, rfl, hv⟩ := SVal.of_not_fn hc hnf
    have hm : (ρF.pushAll ns).tmps.length = n + tmps g.steps := by
      rw [length_pushAll, hn, hl]
    obtain ⟨ns2, _, hP, hi⟩ := intArg_sound hm (gen_ok hg hσb) hv hw
    have hs2 := StoreIs.pushAll ns2 (by rw [hm]; exact gen_store_ok hg hσb trivial) hs
    rw [pushAll_append] at hP hi hs2
    revert hP hi
    generalize (intArg (n + tmps g.steps) g.val).2 = s
    cases s
    case int t =>
      intro hP hi
      exact hQ (ns ++ ns2) g.store t (.val v) μ' hP (SVal.of_val hi) hs2
    all_goals intro hP
    all_goals exact hP.elim
  case h_2 => exact h.elim

/-! ## The body of a function on integers and lists -/

/-- The integer that the name `x` holds in `ρ`, or `0`. A boolean is `1` or `0`. -/
def intOf (ρ : Diva.Env) (x : Var) : Int :=
  match ρ.lookup x with
  | some (.int n) => n
  | some (.bool b) => if b then 1 else 0
  | _ => 0

/-- The name `x` holds an integer in `ρ`. -/
def holdsInt (ρ : Diva.Env) (x : Var) : Bool :=
  match ρ.lookup x with
  | some (.int _) => true
  | _ => false

/-- The name `x` holds a boolean in `ρ`. -/
def holdsBool (ρ : Diva.Env) (x : Var) : Bool :=
  match ρ.lookup x with
  | some (.bool _) => true
  | _ => false

/-- The name `x` holds a value in `ρ`. -/
def holdsVal (ρ : Diva.Env) (x : Var) : Bool := (ρ.lookup x).isSome

/-- The value that the name `x` holds in `ρ`, or `()`. -/
def valOf (ρ : Diva.Env) (x : Var) : Value := (ρ.lookup x).getD .unit

/-- The boolean parameter `b` in a formula: its integer isn't `0`. -/
def boolVar (b : Var) : Formula := .not (.eq (.var b) (.lit 0))

/-- The name `p.1` holds the address `p.2` in `ρ`. -/
def holdsRef (ρ : Diva.Env) (p : Var × Nat) : Bool :=
  match ρ.lookup p.1 with
  | some (.ref l) => l == p.2
  | _ => false

/-- The parameters: the integers `xs`, the lists `ls`, the booleans `bs`, then the global
    variables `gs` with their addresses. -/
def params (xs ls : List Var) (bs : List Var := []) (gs : List (Var × Nat) := []) :
    List (Var × SVal) :=
  xs.map (fun x => (x, .int (.var x))) ++ ls.map (fun l => (l, .val (.var l))) ++
    bs.map (fun b => (b, .bool (boolVar b))) ++ gs.map fun p => (p.1, .val (.ref p.2))

/-- The contract of a function with an integer result. `pre` is on the arguments, `post`
    on the arguments then the result. -/
structure IntSpec where
  pre : List Value → Prop
  post : List Value → Prop
  /-- The kind of the result. -/
  res : ResKind := .int

/-- `s` says what the contract `sp` says: `s.pre` implies the precondition,
    and the postcondition gives a result of the kind `s.res`, where `s.post` holds. -/
def IntSpec.Link (s : IntSpec) (sp : FunSpec) : Prop := s.res.Link s.pre s.post sp

/-- The kind of the result of each contract of `specs`. -/
def IntSpec.results (specs : List (Option IntSpec)) : List ResKind :=
  specs.map fun o => (o.map (·.res)).getD .int

/-- Each function of `Γ` with a contract `some s` in `specs` has a `Link` to `s`. -/
def SpecsOk : List RecFun → List (Option IntSpec) → Prop
  | [], [] => True
  | g :: Γ, s :: ss => (match s with | some s => s.Link g.spec | none => True) ∧ SpecsOk Γ ss
  | _, _ => False

/-- The predicate `k + 1` of `bodyEnv`: the precondition of the function `k / 2` if `k`
    is even, its postcondition if `k` is odd. -/
def specPred (specs : List (Option IntSpec)) (k : Nat) (vs : List Value) : Prop :=
  match specs[k / 2]? with
  | some (some s) => if k % 2 = 0 then s.pre vs else s.post vs
  | _ => False

/-- The predicate `k + 1` of `spreds`: the precondition (`k` even) or the postcondition (`k` odd)
    of `Γ[k / 2]`. -/
def stPred (Γ : List RecFun) (k : Nat) (ss : List Store) (vs : List Value) : Prop :=
  match Γ[k / 2]? with
  | some g =>
    if k % 2 = 0 then (match ss with | [μ] => g.spec.pre vs μ | _ => False)
    else (match ss with
      | [μ, μ'] => g.spec.post vs.dropLast μ (vs.getLast?.getD .unit) μ'
      | _ => False)
  | none => False

/-- The contract of a loop that reads the store. -/
structure StoreSpec where
  pre : Store → List Value → Prop
  post : Store → Store → List Value → Prop

/-- The contract of a loop: on integers, or on the store if the loop reads the store. -/
inductive LocalSpec where
  | int (s : IntSpec)
  | store (s : StoreSpec)

/-- The contract reads the store. -/
def LocalSpec.readsStore : LocalSpec → Bool
  | .int _ => false
  | .store _ => true

/-- The predicate `k + 1` of `preds`: from `specs` (`specPred`), then from the loops. -/
def bodyPred (specs : List (Option IntSpec)) (lspecs : List LocalSpec) (k : Nat)
    (vs : List Value) : Prop :=
  if k / 2 < specs.length then specPred specs k vs
  else match lspecs[k / 2 - specs.length]? with
    | some (.int s) => if k % 2 = 0 then s.pre vs else s.post vs
    | _ => False

/-- The predicate `k + 1` of `spreds`: from `Γ` (`stPred`), then from the loops. -/
def bodySpred (Γ : List RecFun) (lspecs : List LocalSpec) (k : Nat) (ss : List Store)
    (vs : List Value) : Prop :=
  if k / 2 < Γ.length then stPred Γ k ss vs
  else match lspecs[k / 2 - Γ.length]? with
    | some (.store s) =>
      if k % 2 = 0 then (match ss with | [μ] => s.pre μ vs | _ => False)
      else (match ss with | [μ, μ'] => s.post μ μ' vs | _ => False)
    | _ => False

/-- The postcondition `post` on an integer, as a predicate on values. -/
def onInt (post : Int → Prop) : Value → Prop
  | .int r => post r
  | _ => False

/-- The formula environment of a body that runs in `ρ` and the store `μ`: the integers
    and values of `ρ`, the store `μ`, the postcondition `post` as the predicate `0`, and the
    contracts `specs` of the functions of `Γ`. With global variables: the postcondition `spost`
    on the store at the end, and the contracts on the stores of the functions of `Γ`. After
    the functions come the loops, with their contracts `lspecs`. -/
def bodyEnv (ρ : Diva.Env) (μ : Store) (post : Value → Prop) (specs : List (Option IntSpec))
    (spost : Store → List Value → Prop := fun _ _ => False) (Γ : List RecFun := [])
    (lspecs : List LocalSpec := []) : Formula.Env where
  store := μ
  spreds := fun k ss vs => match k, ss with
    | 0, [μ'] => spost μ' vs
    | 0, _ => False
    | k + 1, ss => bodySpred Γ lspecs k ss vs
  ints := intOf ρ
  vals := valOf ρ
  preds := fun k ns => match k, ns with
    | 0, [v] => post v
    | 0, _ => False
    | k + 1, ns => bodyPred specs lspecs k ns

/-- A name that `ys.map (·, f ·)` finds is in `ys`, and stands for `f` of it. -/
theorem lookup_map {f : Var → SVal} {x : Var} {s : SVal} :
    ∀ {ys : List Var}, (ys.map fun y => (y, f y)).lookup x = some s → x ∈ ys ∧ s = f x
  | [], h => by simp at h
  | y :: ys, h => by
    simp only [List.map_cons, List.lookup] at h
    split at h
    case h_1 hxy =>
      cases h
      have hyx : x = y := beq_iff_eq.mp hxy
      subst hyx
      exact ⟨List.mem_cons_self .., rfl⟩
    case h_2 =>
      obtain ⟨hx, hs⟩ := lookup_map h
      exact ⟨List.mem_cons_of_mem _ hx, hs⟩

/-- A name that `a ++ b` finds is found by `a` or by `b`. -/
theorem lookup_append_some {b : List (Var × SVal)} {x : Var} {s : SVal} :
    ∀ {a : List (Var × SVal)}, (a ++ b).lookup x = some s → a.lookup x = some s ∨ b.lookup x = some s
  | [], h => .inr h
  | (y, v) :: a, h => by
    simp only [List.cons_append, List.lookup] at h ⊢
    split at h
    case h_1 => exact .inl h
    case h_2 => exact lookup_append_some h

/-- A name that `gs.map (·.1, .val (.ref ·.2))` finds has its address in `gs`. -/
theorem lookup_globals {x : Var} {s : SVal} :
    ∀ {gs : List (Var × Nat)}, (gs.map fun p => (p.1, SVal.val (.ref p.2))).lookup x = some s →
      ∃ l, (x, l) ∈ gs ∧ s = .val (.ref l)
  | [], h => by simp at h
  | (y, l) :: gs, h => by
    simp only [List.map_cons, List.lookup] at h
    split at h
    case h_1 hxy =>
      cases h
      have hyx : x = y := beq_iff_eq.mp hxy
      subst hyx
      exact ⟨l, List.mem_cons_self .., rfl⟩
    case h_2 =>
      obtain ⟨l', hl, hs⟩ := lookup_globals h
      exact ⟨l', List.mem_cons_of_mem _ hl, hs⟩

/-- A name of `params xs ls bs gs` stands for its integer, its value, its boolean or its
    address. -/
theorem lookup_params {x : Var} {s : SVal} {xs ls bs : List Var} {gs : List (Var × Nat)}
    (h : (params xs ls bs gs).lookup x = some s) :
    (x ∈ xs ∧ s = .int (.var x)) ∨ (x ∈ ls ∧ s = .val (.var x)) ∨
      (x ∈ bs ∧ s = .bool (boolVar x)) ∨ (∃ l, (x, l) ∈ gs ∧ s = .val (.ref l)) := by
  rcases lookup_append_some h with h | h
  · rcases lookup_append_some h with h | h
    · rcases lookup_append_some h with h | h
      · exact .inl (lookup_map h)
      · exact .inr (.inl (lookup_map h))
    · exact .inr (.inr (.inl (lookup_map h)))
  · exact .inr (.inr (.inr (lookup_globals h)))

theorem agree_params {ρ : Diva.Env} {post : Value → Prop} {specs : List (Option IntSpec)}
    {spost : Store → List Value → Prop} {Γb : List RecFun} {lspecs : List LocalSpec} {xs ls bs : List Var}
    {gs : List (Var × Nat)}
    (hx : xs.all (holdsInt ρ) = true) (hl : ls.all (holdsVal ρ) = true)
    (hb : bs.all (holdsBool ρ) = true) (hg : gs.all (holdsRef ρ) = true) :
    Agree (params xs ls bs gs) ρ (bodyEnv ρ μ post specs spost Γb lspecs) := by
  intro x s h
  rcases lookup_params h with ⟨hmem, rfl⟩ | ⟨hmem, rfl⟩ | ⟨hmem, rfl⟩ | ⟨l, hmem, rfl⟩
  · have hint := List.all_eq_true.mp hx x hmem
    simp only [holdsInt] at hint
    split at hint
    case h_1 n hn =>
      exact ⟨.int n, hn, by simp [SVal.Is, Term.denote, bodyEnv, intOf, hn]⟩
    case h_2 => cases hint
  · have hval := List.all_eq_true.mp hl x hmem
    simp only [holdsVal, Option.isSome_iff_exists] at hval
    obtain ⟨v, hv⟩ := hval
    exact ⟨v, hv, by simp [SVal.Is, VTerm.denote, bodyEnv, valOf, hv]⟩
  · have hbool := List.all_eq_true.mp hb x hmem
    simp only [holdsBool] at hbool
    split at hbool
    case h_1 b hv =>
      refine ⟨.bool b, hv, b, rfl, ?_⟩
      cases b <;> simp [boolVar, Formula.denote, Term.denote, bodyEnv, intOf, hv]
    case h_2 => cases hbool
  · have href := List.all_eq_true.mp hg (x, l) hmem
    simp only [holdsRef] at href
    split at href
    case h_1 l' hv =>
      have hl' : l' = l := beq_iff_eq.mp href
      subst hl'
      exact ⟨.ref l', hv, by simp [SVal.Is, VTerm.denote]⟩
    case h_2 => cases href

theorem sbelow_params (xs ls bs : List Var) (gs : List (Var × Nat) := []) :
    SBelow 0 (params xs ls bs gs) := by
  intro p hp
  simp only [params, List.mem_append, List.mem_map] at hp
  rcases hp with ((⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩
  · trivial
  · trivial
  · simp [SVal.Below, boolVar, Formula.Below, Term.Below]
  · trivial

/-- The predicates of a contract `s` of `specs`, in `bodyEnv`. -/
theorem bodyEnv_preds {ρ : Diva.Env} {post : Value → Prop} {specs : List (Option IntSpec)}
    {spost : Store → List Value → Prop} {Γb : List RecFun} {lspecs : List LocalSpec}
    {j : Nat} {s : IntSpec} (h : specs[j]? = some (some s)) :
    (bodyEnv ρ μ post specs spost Γb lspecs).preds (2 * j + 1) = s.pre ∧
      (bodyEnv ρ μ post specs spost Γb lspecs).preds (2 * j + 2) = s.post := by
  have hj : j < specs.length := (List.getElem?_eq_some_iff.mp h).1
  constructor
  · funext ns
    show bodyPred specs lspecs (2 * j) ns = s.pre ns
    simp only [bodyPred, specPred, show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega, h,
      hj, ↓reduceIte]
  · funext ns
    show bodyPred specs lspecs (2 * j + 1) ns = s.post ns
    simp only [bodyPred, specPred, hj, ↓reduceIte, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega,
      h, Nat.one_ne_zero, ↓reduceIte]

/-- Without a contract in `specs`, the precondition `2 * j + 1` of `bodyEnv` is `False`. -/
theorem bodyEnv_pre_none {ρ : Diva.Env} {post : Value → Prop} {specs : List (Option IntSpec)}
    {spost : Store → List Value → Prop} {Γb : List RecFun} {lspecs : List LocalSpec}
    {j : Nat} {ns : List Value} (hj : j < specs.length) (h : ∀ s, specs[j]? ≠ some (some s))
    (hp : (bodyEnv ρ μ post specs spost Γb lspecs).preds (2 * j + 1) ns) : False := by
  change bodyPred specs lspecs (2 * j) ns at hp
  simp only [bodyPred, show 2 * j / 2 = j by omega, hj, ↓reduceIte] at hp
  cases hs : specs[j]? with
  | none => simp [specPred, hs] at hp
  | some o =>
    cases o with
    | none => simp [specPred, hs] at hp
    | some s => exact h s hs

/-- The functions of `Γ`, from the place `i` on, as `gen` reads them: the function at the
    place `i + k` has the contract `i + k` of `specs`, and reads no other name. `store`: the
    functions read or write global variables. `vals[i + k]`: the kind of the result of the
    function `i + k`. -/
def topFuns (i : Nat) (fs : List (Var × Option Nat)) (store : Bool := false)
    (vals : List ResKind := []) : List (Var × Option Callable) :=
  match fs with
  | [] => []
  | (x, o) :: fs =>
    (x, o.map fun k => { arity := k, spec := i, store, res := vals[i]?.getD .int }) ::
      topFuns (i + 1) fs store vals

/-- Each function of `Γ` gives results of the kind at the same place in `ks`. -/
def GivesOk : List RecFun → List ResKind → Prop
  | [], [] => True
  | g :: Γ, k :: ks => g.spec.Gives k ∧ GivesOk Γ ks
  | _, _ => False

/-- The names of `fs` are those of `Γ`, and each function that `fs` says can be called
    has its number of parameters, and its closure in `ρ`. -/
def NamesOk (ρ : Diva.Env) : List RecFun → List (Var × Option Nat) → Prop
  | [], [] => True
  | g :: Γ, (x, o) :: fs => x = g.name ∧
      (match o with
       | some k => k = g.rest.length + 1 ∧ ρ.lookup x = some g.clos
       | none => True) ∧
      NamesOk ρ Γ fs
  | _, _ => False

/-- `SpecsOk` gives one contract for each function. -/
theorem SpecsOk.length : ∀ {Γ : List RecFun} {specs : List (Option IntSpec)}, SpecsOk Γ specs →
    Γ.length = specs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [SpecsOk.length h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- The first contract of `specs.drop i`, and the others. -/
theorem SpecsOk.drop {g : RecFun} {Γ : List RecFun} {specs : List (Option IntSpec)} {i : Nat}
    (h : SpecsOk (g :: Γ) (specs.drop i)) :
    (∀ s, specs[i]? = some (some s) → s.Link g.spec) ∧ SpecsOk Γ (specs.drop (i + 1)) ∧
      i < specs.length := by
  have hd : specs.drop (i + 1) = (specs.drop i).drop 1 := by simp [List.drop_drop]
  have hi : specs[i]? = (specs.drop i)[0]? := by simp
  have hlen : i < specs.length ↔ (specs.drop i).length ≠ 0 := by simp; omega
  rw [hd, hi, hlen]
  cases hs : specs.drop i with
  | nil =>
    rw [hs] at h
    exact h.elim
  | cons s0 ss =>
    rw [hs] at h
    obtain ⟨h0, h1⟩ := h
    refine ⟨fun s h' => ?_, h1, by simp⟩
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    subst h'
    exact h0

/-- The functions of `Γ` with the contracts `specs`, from the place `i` on, as `gen` reads
    them in `bodyEnv`. -/
theorem funsOk_top {ρ : Diva.Env} {post : Value → Prop} {specs : List (Option IntSpec)}
    {spost : Store → List Value → Prop} {Γb : List RecFun} {lspecs : List LocalSpec} :
    ∀ {Γ : List RecFun} {fs : List (Var × Option Nat)} {i : Nat}, NamesOk ρ Γ fs →
      SpecsOk Γ (specs.drop i) →
        FunsOk ρ (bodyEnv ρ μ post specs spost Γb lspecs) Γ (topFuns i fs (vals := IntSpec.results specs))
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim
  | g :: Γ, (x, none) :: fs, i, ⟨hx, _, hfs⟩, hs =>
    ⟨hx, trivial, funsOk_top hfs hs.drop.2.1⟩
  | g :: Γ, (x, some k) :: fs, i, ⟨hx, ⟨hk, hl⟩, hfs⟩, hs => by
    refine ⟨hx, ⟨hk, hl, fun t ht => by simp at ht, ?_⟩, funsOk_top hfs hs.drop.2.1⟩
    have hpre : ∀ v, ({ arity := k, spec := i, res := v } : Callable).pre
        (bodyEnv ρ μ post specs spost Γb lspecs) =
        (bodyEnv ρ μ post specs spost Γb lspecs).preds (2 * i + 1) := by
      intro v
      funext ns
      simp [Callable.pre]
    have hpost : ∀ v, ({ arity := k, spec := i, res := v } : Callable).post
        (bodyEnv ρ μ post specs spost Γb lspecs) =
        (bodyEnv ρ μ post specs spost Γb lspecs).preds (2 * i + 2) := by
      intro v
      funext ns
      simp [Callable.post]
    simp only [Callable.Link, Bool.false_eq_true, ↓reduceIte]
    rw [hpre, hpost]
    cases hsi : specs[i]? with
    | some o =>
      cases o with
      | some s =>
        have hv : (IntSpec.results specs)[i]?.getD .int = s.res := by
          simp [IntSpec.results, hsi]
        rw [hv, (bodyEnv_preds hsi).1, (bodyEnv_preds hsi).2]
        exact hs.drop.1 s hsi
      | none =>
        have hno : ∀ s, specs[i]? ≠ some (some s) := by simp [hsi]
        have hj := hs.drop.2.2
        cases (IntSpec.results specs)[i]?.getD .int
        all_goals exact ⟨fun _ _ hp => (bodyEnv_pre_none hj hno hp).elim,
          fun _ _ _ _ hp => (bodyEnv_pre_none hj hno hp).elim⟩
    | none =>
      have hj := hs.drop.2.2
      simp at hsi
      omega

/-- `funsOk_top` for functions with global variables: their contracts on the stores are those
    of `Γb`, from the place `i` on. -/
theorem funsOk_top_st {ρ : Diva.Env} {post : Value → Prop} {specs : List (Option IntSpec)}
    {spost : Store → List Value → Prop} {Γb : List RecFun} {lspecs : List LocalSpec}
    {vals : List ResKind} :
    ∀ {Γ : List RecFun} {fs : List (Var × Option Nat)} {i : Nat}, NamesOk ρ Γ fs →
      Γb.drop i = Γ → GivesOk Γ (vals.drop i) →
        FunsOk ρ (bodyEnv ρ μ post specs spost Γb lspecs) Γ (topFuns i fs true vals)
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim
  | g :: Γ, (x, o) :: fs, i, ⟨hx, ho, hfs⟩, hd, hv => by
    have hnext : Γb.drop (i + 1) = Γ := by
      rw [← List.drop_drop, hd]
      rfl
    have hg : Γb[i]? = some g := by
      have h0 := congrArg (·[0]?) hd
      simpa using h0
    -- the kind of the result of `g`
    obtain ⟨r, hr, hgr, hv'⟩ : ∃ r, vals[i]? = some r ∧ g.spec.Gives r ∧
        GivesOk Γ (vals.drop (i + 1)) := by
      cases hdi : vals.drop i with
      | nil =>
        rw [hdi] at hv
        exact hv.elim
      | cons r rs =>
        rw [hdi] at hv
        have h0 := congrArg (·[0]?) hdi
        refine ⟨r, by simpa using h0, hv.1, ?_⟩
        rw [← List.drop_drop, hdi]
        exact hv.2
    cases o with
    | none => exact ⟨hx, trivial, funsOk_top_st hfs hnext hv'⟩
    | some k =>
      obtain ⟨hk, hl⟩ := ho
      refine ⟨hx, ⟨hk, hl, fun t ht => by simp at ht, ?_⟩, funsOk_top_st hfs hnext hv'⟩
      simp only [Callable.Link, ↓reduceIte, hr, Option.getD_some]
      refine ⟨?_, hgr⟩
      have hi : i < Γb.length := (List.getElem?_eq_some_iff.mp hg).1
      constructor
      · intro vs μ₁ h
        have h' : bodySpred Γb lspecs (2 * i) [μ₁] vs := h
        simp only [bodySpred, show 2 * i / 2 = i by omega, hi, ↓reduceIte] at h'
        simpa [stPred, hg] using h'
      · intro vs μ₁ v μ₂ _ h
        show bodySpred Γb lspecs (2 * i + 1) [μ₁, μ₂] (vs ++ [v])
        simp only [bodySpred, show (2 * i + 1) / 2 = i by omega, hi, ↓reduceIte]
        simp only [stPred, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega,
          hg, Nat.one_ne_zero, ↓reduceIte, List.dropLast_concat, List.getLast?_concat,
          Option.getD_some]
        exact h

/-- `s` says what the contract `S f` of a loop says, where the names `ys` hold the integers
    `os`: `s` reads `os`, then the arguments, of the kinds `ks`. A contract on the store gives
    results of the kind `k`. -/
def LocalSpec.LocalLink (s : LocalSpec) (S : Contracts) (f : Var) (ys : List Var)
    (ks : List ParamKind) (k : ResKind := .value) : Prop :=
  ∃ c, S f = some c ∧ ∀ E os, Lookups E ys os →
    match s with
    | .int s =>
      BodyLink ks (fun vs => s.pre (os.map .int ++ vs)) (fun vs => s.post (os.map .int ++ vs))
        (c E)
    | .store s =>
      StBodyLink ks (fun μ vs => s.pre μ (os.map .int ++ vs))
        (fun μ μ' vs => s.post μ μ' (os.map .int ++ vs)) (c E) ∧ (c E).Gives k

/-- The first values of `vs`, one for each name of `ys`, as an environment, and the other
    values. -/
def splitEnv : List Var → List Value → Diva.Env × List Value
  | [], vs => ([], vs)
  | _ :: _, [] => ([], [])
  | y :: ys, v :: vs => ((y, v) :: (splitEnv ys vs).1, (splitEnv ys vs).2)

theorem splitEnv_append {vs : List Value} :
    ∀ {ys : List Var} {os : List Value}, os.length = ys.length →
      splitEnv ys (os ++ vs) = (ys.zip os, vs)
  | [], [], _ => rfl
  | y :: ys, o :: os, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [splitEnv, splitEnv_append h]

/-- The contract of the loop `f` in `S`, as a `StoreSpec`. The contract reads the names `ys`
    outside the loop: their values are the first arguments. `post` reads the arguments, then
    the result. -/
def StoreSpec.ofContract (S : Contracts) (f : Var) (ys : List Var) : StoreSpec where
  pre μ vs := match S f with
    | some c => (c (splitEnv ys vs).1).pre (splitEnv ys vs).2 μ
    | none => False
  post μ μ' vs := match S f with
    | some c => (c (splitEnv ys vs).1).post (splitEnv ys vs).2.dropLast μ
      ((splitEnv ys vs).2.getLast?.getD .unit) μ'
    | none => False

/-- `ofContract` says what the contract `c` of `f` says, if `c` reads its environment only at
    the names `ys`, its precondition gives arguments of the kinds `ks`, and its postcondition
    results of the kind `k`. -/
theorem StoreSpec.ofContract_link {S : Contracts} {f : Var} {c : Diva.Env → FunSpec}
    {ys : List Var} {ks : List ParamKind} {k : ResKind} (hc : S f = some c)
    (henv : ∀ E os, Lookups E ys os → c E = c (ys.zip (os.map .int)))
    (hk : ∀ E vs μ, (c E).pre vs μ → KindsHold ks vs) (hg : ∀ E, (c E).Gives k) :
    (LocalSpec.store (StoreSpec.ofContract S f ys)).LocalLink S f ys ks k := by
  refine ⟨c, hc, fun E os hl => ?_⟩
  have hn : (os.map Value.int).length = ys.length := by simp [Lookups.length hl]
  have hs : ∀ vs, splitEnv ys (os.map .int ++ vs) = (ys.zip (os.map .int), vs) :=
    fun _ => splitEnv_append hn
  simp only [StoreSpec.ofContract, hc, hs, ← henv E os hl]
  refine ⟨⟨⟨fun vs μ h => h, fun vs μ v μ' _ h => ?_⟩, fun vs μ h => ⟨hk E vs μ h, h⟩,
    fun vs μ v μ' _ h => ?_⟩, hg E⟩
  · simpa using h
  · simpa using h

/-- Each loop `f` of `locals`, `l`, has the contract `l.spec - n` of `lspecs`, after the `n`
    functions, with its `LocalLink`. The contract reads the store if `l` does. -/
def LocalSpecsOk (S : Contracts) (n : Nat) (lspecs : List LocalSpec) :
    List (Var × LocalFn) → Prop
  | [] => True
  | (f, l) :: ls =>
    (n ≤ l.spec ∧ ∃ s, lspecs[l.spec - n]? = some s ∧ s.readsStore = l.store ∧
      s.LocalLink S f l.outer l.kinds l.res) ∧ LocalSpecsOk S n lspecs ls

/-- The contract of a loop of `locals`. -/
theorem LocalSpecsOk.get {S : Contracts} {n : Nat} {lspecs : List LocalSpec} {f : Var}
    {l : LocalFn} : ∀ {ls : List (Var × LocalFn)}, LocalSpecsOk S n lspecs ls →
      ls.lookup f = some l → n ≤ l.spec ∧ ∃ s, lspecs[l.spec - n]? = some s ∧
        s.readsStore = l.store ∧ s.LocalLink S f l.outer l.kinds l.res
  | [], _, h => by simp at h
  | (f', l') :: ls, ⟨h0, h1⟩, h => by
    simp only [List.lookup] at h
    split at h
    case h_1 hf =>
      simp only [Option.some.injEq] at h
      subst h
      rw [beq_iff_eq.mp hf]
      exact h0
    case h_2 => exact LocalSpecsOk.get h1 h

/-- The loops in `bodyEnv`: their contracts come after those of the `n` functions, of `specs`
    if they don't read the store, of `Γ` if they do. -/
theorem localsOk_bodyEnv {S : Contracts} {ρ : Diva.Env} {post : Value → Prop}
    {specs : List (Option IntSpec)} {spost : Store → List Value → Prop} {Γ : List RecFun}
    {lspecs : List LocalSpec} {locals : List (Var × LocalFn)} {n : Nat}
    (h : LocalSpecsOk S n lspecs locals) (hs : specs.length = n) (hΓ : Γ.length = n) :
    LocalsOk S locals (bodyEnv ρ μ post specs spost Γ lspecs) := by
  intro f l hf
  obtain ⟨hle, s, hs', hst, c, hc, hl⟩ := h.get hf
  refine ⟨c, hc, fun E os hos => ?_⟩
  have hl' := hl E os hos
  cases s with
  | int s =>
    simp only [LocalSpec.readsStore] at hst
    simp only [← hst, Bool.false_eq_true, ↓reduceIte]
    have hn : ¬ l.spec < n := by omega
    have hpre : ∀ vs, (bodyEnv ρ μ post specs spost Γ lspecs).preds (2 * l.spec + 1) vs =
        s.pre vs := by
      intro vs
      show bodyPred specs lspecs (2 * l.spec) vs = s.pre vs
      simp only [bodyPred, show 2 * l.spec / 2 = l.spec by omega, hn, hs, hs', ↓reduceIte,
        show 2 * l.spec % 2 = 0 by omega]
    have hpost : ∀ vs, (bodyEnv ρ μ post specs spost Γ lspecs).preds (2 * l.spec + 2) vs =
        s.post vs := by
      intro vs
      show bodyPred specs lspecs (2 * l.spec + 1) vs = s.post vs
      simp only [bodyPred, show (2 * l.spec + 1) / 2 = l.spec by omega, hn, hs, hs', ↓reduceIte,
        show (2 * l.spec + 1) % 2 = 1 by omega, Nat.one_ne_zero]
    simp only [hpre, hpost]
    exact hl'
  | store s =>
    simp only [LocalSpec.readsStore] at hst
    simp only [← hst, ↓reduceIte]
    have hn : ¬ l.spec < n := by omega
    have hpre : ∀ μ₁ vs, (bodyEnv ρ μ post specs spost Γ lspecs).spreds (2 * l.spec + 1) [μ₁] vs =
        s.pre μ₁ vs := by
      intro μ₁ vs
      show bodySpred Γ lspecs (2 * l.spec) [μ₁] vs = s.pre μ₁ vs
      simp only [bodySpred, show 2 * l.spec / 2 = l.spec by omega, hn, hΓ, hs', ↓reduceIte,
        show 2 * l.spec % 2 = 0 by omega]
    have hpost : ∀ μ₁ μ₂ vs,
        (bodyEnv ρ μ post specs spost Γ lspecs).spreds (2 * l.spec + 2) [μ₁, μ₂] vs =
          s.post μ₁ μ₂ vs := by
      intro μ₁ μ₂ vs
      show bodySpred Γ lspecs (2 * l.spec + 1) [μ₁, μ₂] vs = s.post μ₁ μ₂ vs
      simp only [bodySpred, show (2 * l.spec + 1) / 2 = l.spec by omega, hn, hΓ, hs', ↓reduceIte,
        show (2 * l.spec + 1) % 2 = 1 by omega, Nat.one_ne_zero]
    simp only [hpre, hpost]
    exact hl'


/-- The body `e` of a function whose parameters `xs` hold integers in `ρ`: the formula
    of `e` for `post` on its result, simplified to `f`, gives `wp`, if `post` gives `K`.
    `fs` and `specs` give the functions of `Γ` that `e` calls, and their contracts.
    `locals` gives the functions that `e` defines by `let rec`, and their contracts in
    `specs`. `diva prove` gives `f` written out, and `hf` lets the kernel compute it once. -/
theorem vc_body {S : Contracts} {Γ : List RecFun} {e : Expr} {K : CPost} {ρ : Diva.Env}
    {μ : Store} (xs ls bs : List Var) (post : Int → Prop)
    (fs : List (Var × Option Nat)) (specs : List (Option IntSpec))
    (lspecs : List LocalSpec) (locals : List (Var × LocalFn)) (f : Formula)
    (hf : simplify (vcInt locals (topFuns 0 fs (vals := IntSpec.results specs))
      (params xs ls bs) 0 e) = f)
    (hx : xs.all (holdsInt ρ) = true) (hv : ls.all (holdsVal ρ) = true)
    (hb : bs.all (holdsBool ρ) = true) (hfs : NamesOk ρ Γ fs) (hs : SpecsOk Γ specs)
    (hl : LocalSpecsOk S specs.length lspecs locals)
    (hK : ∀ r μ', post r → K (.val (.int r)) μ')
    (h : f.denote (bodyEnv ρ μ (onInt post) specs (Γ := Γ) (lspecs := lspecs))) : wp S Γ e K ρ μ := by
  subst hf
  apply vcInt_sound ((simplify_sound _ _).mp h) (funsOk_top hfs (by simpa using hs))
    (localsOk_bodyEnv hl rfl hs.length) rfl (agree_params hx hv hb rfl) (sbelow_params xs ls bs) rfl
  intro ns _ t c μ' hq hc _
  obtain ⟨v, rfl, rfl⟩ := hc
  exact hK _ μ' hq

/-- `vc_body` for a function whose result `post` doesn't name, such as a `void` function. -/
theorem vc_body_unit {S : Contracts} {Γ : List RecFun} {e : Expr} {K : CPost} {ρ : Diva.Env}
    {μ : Store} (xs ls bs : List Var) (post : Prop)
    (fs : List (Var × Option Nat)) (specs : List (Option IntSpec))
    (lspecs : List LocalSpec) (locals : List (Var × LocalFn)) (f : Formula)
    (hf : simplify (vc locals (topFuns 0 fs (vals := IntSpec.results specs)) (params xs ls bs) 0 e
      (fun _ => .app 0 [.int (.lit 0)])) = f)
    (hx : xs.all (holdsInt ρ) = true) (hv : ls.all (holdsVal ρ) = true)
    (hb : bs.all (holdsBool ρ) = true) (hfs : NamesOk ρ Γ fs)
    (hs : SpecsOk Γ specs) (hl : LocalSpecsOk S specs.length lspecs locals) (hK : ∀ c μ', post → K c μ')
    (h : f.denote (bodyEnv ρ μ (fun _ => post) specs (Γ := Γ) (lspecs := lspecs))) : wp S Γ e K ρ μ := by
  subst hf
  exact vc_sound ((simplify_sound _ _).mp h) (funsOk_top hfs (by simpa using hs))
    (localsOk_bodyEnv hl rfl hs.length) rfl (agree_params hx hv hb rfl) (sbelow_params xs ls bs) rfl
    fun _ _ c μ' hq _ => hK c μ' hq

/-- The postcondition on a boolean result: the predicate `0` holds on `1` or `0`. -/
def boolPost : SVal → Formula
  | .bool p => .and (.imp p (.app 0 [.int (.lit 1)])) (.imp (.not p) (.app 0 [.int (.lit 0)]))
  | _ => .ff

/-- `vc_body` for a function with a boolean result. -/
theorem vc_body_bool {S : Contracts} {Γ : List RecFun} {e : Expr} {K : CPost} {ρ : Diva.Env}
    {μ : Store} (xs ls bs : List Var) (post : Bool → Prop)
    (fs : List (Var × Option Nat)) (specs : List (Option IntSpec))
    (lspecs : List LocalSpec) (locals : List (Var × LocalFn)) (f : Formula)
    (hf : simplify (vc locals (topFuns 0 fs (vals := IntSpec.results specs))
      (params xs ls bs) 0 e boolPost) = f)
    (hx : xs.all (holdsInt ρ) = true) (hv : ls.all (holdsVal ρ) = true)
    (hb : bs.all (holdsBool ρ) = true) (hfs : NamesOk ρ Γ fs)
    (hs : SpecsOk Γ specs) (hl : LocalSpecsOk S specs.length lspecs locals)
    (hK : ∀ b μ', post b → K (.val (.bool b)) μ')
    (h : f.denote (bodyEnv ρ μ (onInt fun r => post (decide (r ≠ 0))) specs (Γ := Γ) (lspecs := lspecs))) : wp S Γ e K ρ μ := by
  subst hf
  apply vc_sound ((simplify_sound _ _).mp h) (funsOk_top hfs (by simpa using hs))
    (localsOk_bodyEnv hl rfl hs.length) rfl (agree_params hx hv hb rfl) (sbelow_params xs ls bs) rfl
  intro ns s c μ' hq hc
  cases s
  case bool p =>
    obtain ⟨v, rfl, b, rfl, hpb⟩ := hc
    simp only [boolPost, Formula.denote] at hq
    cases b
    case true => simpa using hK true μ' (by simpa [bodyEnv, onInt, Formula.Env.pushAll, VTerm.denote, Term.denote] using hq.1 (hpb.mp rfl))
    case false =>
      have hnp : ¬ p.denote (Formula.Env.pushAll _ ns) := fun hp => by simpa using hpb.mpr hp
      simpa using hK false μ' (by simpa [bodyEnv, onInt, Formula.Env.pushAll, VTerm.denote, Term.denote] using hq.2 hnp)
  case int => exact hq.elim
  case val => exact hq.elim
  case unit => exact hq.elim
  case fn => exact hq.elim
  case never => exact hq.elim

/-- The postcondition on a result that is a value, such as a record: the predicate `0` holds
    on it. -/
def valPost : SVal → Formula
  | .val t => .app 0 [t]
  | _ => .ff

/-- `vc_body` for a function whose result is a value, such as a record. -/
theorem vc_body_val {S : Contracts} {Γ : List RecFun} {e : Expr} {K : CPost} {ρ : Diva.Env}
    {μ : Store} (xs ls bs : List Var) (post : Value → Prop)
    (fs : List (Var × Option Nat)) (specs : List (Option IntSpec))
    (lspecs : List LocalSpec) (locals : List (Var × LocalFn)) (f : Formula)
    (hf : simplify (vc locals (topFuns 0 fs (vals := IntSpec.results specs))
      (params xs ls bs) 0 e valPost) = f)
    (hx : xs.all (holdsInt ρ) = true) (hv : ls.all (holdsVal ρ) = true)
    (hb : bs.all (holdsBool ρ) = true) (hfs : NamesOk ρ Γ fs)
    (hs : SpecsOk Γ specs) (hl : LocalSpecsOk S specs.length lspecs locals)
    (hK : ∀ v μ', post v → K (.val v) μ')
    (h : f.denote (bodyEnv ρ μ post specs (Γ := Γ) (lspecs := lspecs))) : wp S Γ e K ρ μ := by
  subst hf
  apply vc_sound ((simplify_sound _ _).mp h) (funsOk_top hfs (by simpa using hs))
    (localsOk_bodyEnv hl rfl hs.length) rfl (agree_params hx hv hb rfl) (sbelow_params xs ls bs) rfl
  intro ns s c μ' hq hc
  cases s
  case val t =>
    obtain ⟨v, rfl, hvt⟩ := hc
    subst hvt
    exact hK _ μ' hq
  case int => exact hq.elim
  case bool => exact hq.elim
  case unit => exact hq.elim
  case fn => exact hq.elim
  case never => exact hq.elim

/-- The postcondition, the predicate `0` of `spreds`, on the store `st` at the end and the
    result `s`. A boolean result is `true` or `false`. `ff` if `st` is unknown. -/
def resultPost : Option STerm → SVal → Formula
  | some st, .bool p =>
    .and (.imp p (.appS 0 [st] [.bool (.lit 1)])) (.imp (.not p) (.appS 0 [st] [.bool (.lit 0)]))
  | some st, s => match s.asArg with
    | some t => .appS 0 [st] [t]
    | none => .ff
  | none, _ => .ff

/-- `vc` proves the body `e` of a function whose parameters are `xs` (integers), `ls`
    (values) and `bs` (booleans), where the global variables `gs` are at their addresses.
    `post` is on the result and the store at the end. `int`: the result is an integer. -/
theorem vc_body_st {S : Contracts} {Γ : List RecFun} {e : Expr} {K : CPost} {ρ : Diva.Env}
    {μ : Store} (xs ls bs : List Var) (gs : List (Var × Nat)) (post : Value → Store → Prop)
    (fs : List (Var × Option Nat)) (vals : List ResKind) (lspecs : List LocalSpec)
    (locals : List (Var × LocalFn)) (int : Bool) (f : Formula)
    (hf : simplify (vcSt locals (topFuns 0 fs true vals) (params xs ls bs gs) 0 e resultPost int) = f)
    (hx : xs.all (holdsInt ρ) = true) (hv : ls.all (holdsVal ρ) = true)
    (hb : bs.all (holdsBool ρ) = true) (hg : gs.all (holdsRef ρ) = true)
    (hfs : NamesOk ρ Γ fs) (hres : GivesOk Γ vals) (hl : LocalSpecsOk S Γ.length lspecs locals)
    (hK : ∀ v μ', post v μ' → K (.val v) μ')
    (h : f.denote (bodyEnv ρ μ (fun _ => False) (Γ.map fun _ => none)
      (fun μ' vs => match vs with | [v] => post v μ' | _ => False) Γ lspecs)) :
    wp S Γ e K ρ μ := by
  subst hf
  apply vcSt_sound ((simplify_sound _ _).mp h) (funsOk_top_st hfs List.drop_zero hres)
    (localsOk_bodyEnv hl (by simp) rfl) rfl (agree_params hx hv hb hg)
    (sbelow_params xs ls bs gs) rfl
  intro ns st s c μ' hq hc hst
  cases st
  case none => exact hq.elim
  case some st =>
    simp only [StoreIs] at hst
    subst hst
    cases s
    case bool p =>
      obtain ⟨v, rfl, b, rfl, hpb⟩ := hc
      simp only [resultPost, Formula.denote] at hq
      cases b
      case true => simpa [VTerm.denote, Term.denote] using hK _ _ (hq.1 (hpb.mp rfl))
      case false =>
        have hnp : ¬ p.denote (Formula.Env.pushAll _ ns) := fun hp => by simpa using hpb.mpr hp
        simpa [VTerm.denote, Term.denote] using hK _ _ (hq.2 hnp)
    all_goals
      simp only [resultPost] at hq
      split at hq
      case h_2 => exact hq.elim
      case h_1 t ha =>
        obtain ⟨v, rfl, hv⟩ := SVal.of_not_fn hc (asArg_not_fn ha)
        obtain rfl := asArg_is ha hv
        exact hK _ _ hq

/-- `vc_body_unit` for a function that reads or writes the global variables `gs`. `post`
    is on the store at the end. -/
theorem vc_body_unit_st {S : Contracts} {Γ : List RecFun} {e : Expr} {K : CPost}
    {ρ : Diva.Env} {μ : Store} (xs ls bs : List Var) (gs : List (Var × Nat))
    (post : Store → Prop) (fs : List (Var × Option Nat)) (vals : List ResKind) (lspecs : List LocalSpec)
    (locals : List (Var × LocalFn)) (f : Formula)
    (hf : simplify (vcSt locals (topFuns 0 fs true vals) (params xs ls bs gs) 0 e
      fun st _ => stPost [] st) = f)
    (hx : xs.all (holdsInt ρ) = true) (hv : ls.all (holdsVal ρ) = true)
    (hb : bs.all (holdsBool ρ) = true) (hg : gs.all (holdsRef ρ) = true)
    (hfs : NamesOk ρ Γ fs) (hres : GivesOk Γ vals) (hl : LocalSpecsOk S Γ.length lspecs locals)
    (hK : ∀ c μ', post μ' → K c μ')
    (h : f.denote (bodyEnv ρ μ (fun _ => False) (Γ.map fun _ => none) (fun μ' _ => post μ') Γ lspecs)) :
    wp S Γ e K ρ μ := by
  subst hf
  apply vcSt_sound ((simplify_sound _ _).mp h) (funsOk_top_st hfs List.drop_zero hres)
    (localsOk_bodyEnv hl (by simp) rfl) rfl (agree_params hx hv hb hg)
    (sbelow_params xs ls bs gs) rfl
  intro ns st _ c μ' hq _ hst
  cases st
  case none => exact hq.elim
  case some s =>
    simp only [StoreIs] at hst
    subst hst
    exact hK c _ hq

/-- `vc` proves a top-level expression `e` with the loops `locals`, for any `K` that always
    holds. -/
theorem vc_top_loops {S : Contracts} {Γ : List RecFun} {e : Expr} {K : CPost} {ρ : Diva.Env}
    {μ : Store} (fs : List (Var × Option Nat)) (specs : List (Option IntSpec))
    (lspecs : List LocalSpec) (locals : List (Var × LocalFn)) (f : Formula)
    (hf : simplify (vc locals (topFuns 0 fs (vals := IntSpec.results specs)) [] 0 e
      (fun _ => .tt)) = f)
    (hfs : NamesOk ρ Γ fs) (hs : SpecsOk Γ specs) (hl : LocalSpecsOk S specs.length lspecs locals)
    (hK : ∀ c μ', K c μ')
    (h : f.denote (bodyEnv ρ μ (fun _ => True) specs (Γ := Γ) (lspecs := lspecs))) : wp S Γ e K ρ μ := by
  subst hf
  exact vc_sound ((simplify_sound _ _).mp h) (funsOk_top hfs (by simpa using hs))
    (localsOk_bodyEnv hl rfl hs.length) rfl
    (agree_params (xs := []) (ls := []) (bs := []) (gs := []) rfl rfl rfl rfl)
    (sbelow_params [] [] []) rfl fun _ _ c μ' _ _ => hK c μ'

/-- `vc` proves a top-level expression `e` without loops, for any `K` that always holds. -/
theorem vc_top {S : Contracts} {Γ : List RecFun} {e : Expr} {K : CPost} {ρ : Diva.Env}
    {μ : Store} (fs : List (Var × Option Nat)) (specs : List (Option IntSpec)) (f : Formula)
    (hf : simplify (vc [] (topFuns 0 fs (vals := IntSpec.results specs)) [] 0 e
      (fun _ => .tt)) = f)
    (hfs : NamesOk ρ Γ fs) (hs : SpecsOk Γ specs) (hK : ∀ c μ', K c μ')
    (h : f.denote (bodyEnv ρ μ (fun _ => True) specs (Γ := Γ))) : wp S Γ e K ρ μ :=
  vc_top_loops fs specs [] [] f hf hfs hs trivial hK h

end Diva.Vc

open Lean Elab Tactic in
/-- The proof of a goal that `vc` doesn't cover: it fails with a message, without the goal. -/
elab "vc_unsupported" : tactic =>
  throwError "`vc` doesn't support a construct of this code yet"
