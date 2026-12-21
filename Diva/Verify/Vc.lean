import Diva.Verify.Simplify
import Diva.Verify.Wp

/-!
# Proof obligations as formulas (trusted)

`vc fs σ n e Q` is a `Formula` that implies `wp S Γ e K` (`vc_sound` in `VcSound`), where
`fs` are the names of the functions of `Γ`, and `Q` is on the store at the end and the
result. On code that `gen` doesn't cover it gives `ff`.

`gen` gives the steps of `e` in the order of the run: a numbered integer with its fact,
or a condition. A `let`, an `if` and a call each name their value with a numbered
integer, so the formula is linear in the size of the program. A call checks the
precondition, and its result gets the postcondition.

A formula names a contract by its function: a function of `Γ` or a loop.
-/

namespace Diva.Vc

open Formula


/-- A function with a contract, as `vc` sees it at a call: its number of parameters. Its
    contract, which reads the store, is the contract of its name. `outer` are extra first
    arguments: the values of the outer names a loop reads. -/
structure Callable where
  arity : Nat
  outer : List VTerm := []
  /-- The kind of the result. -/
  res : SlotKind := .int
  deriving Repr, Inhabited

/-- The value of a program expression, as a formula sees it. -/
inductive SVal where
  | int (t : Term)
  | bool (p : Formula)
  | unit
  /-- A value, such as a list. -/
  | val (v : VTerm)
  /-- The function `f` of `Γ`, known as `c`, after the arguments `ts`. It waits for `k`
      more. -/
  | fn (f : Var) (c : Callable) (ts : List VTerm) (k : Nat)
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
  /-- `∀ t, h → ...`: a new numbered entry `t` of the kind `k`, with its fact `h`. -/
  | hyp (k : Formula.SlotKind) (h : Formula)
  /-- `c ∧ ...`: the condition `c` must hold at this point of the run. -/
  | check (c : Formula)
  deriving Repr, Inhabited

/-- The number of numbered integers, values and stores of the steps `s`. -/
def tmps : List Step → Nat
  | [] => 0
  | .hyp _ _ :: s => tmps s + 1
  | .check _ :: s => tmps s

/-- What `gen` gives for an expression: its steps and its value. -/
structure Gen where
  steps : List Step
  val : SVal
  /-- The store after. -/
  store : STerm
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

/-- The boolean term `b` where `p` says that `b` is `true`, if `p` is a literal or of this
    form. -/
def boolArg : Formula → Option BTerm
  | .tt => some (.lit true)
  | .ff => some (.lit false)
  | .isTrue b => some b
  | _ => none

/-- The value term of an argument of a call, or of an element of a list. A boolean is a
    boolean term (`VTerm.bool`) if it is a literal, a name or a numbered boolean. `none` for
    another boolean or a function. -/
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
  [.check (.isInt v), .hyp .int (.veq v (.int (.tmp m)))]

/-- `s` as an operand of `binop`, with its steps. A value named by `.var` or `.tmp`, such
    as the head of a list, gets `intSteps m` and becomes the numbered integer `m`. An integer
    written out as a value is that integer. The other values stay as they are. -/
def intArg (m : Nat) : SVal → List Step × SVal
  | .val (.int t) => ([], .int t)
  | .val (.var x) => (intSteps m (.var x), .int (.tmp m))
  | .val (.tmp i) => (intSteps m (.tmp i), .int (.tmp m))
  | s => ([], s)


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
  | .val v => some (.veq v (.bool (.lit true)))
  | _ => none

/-- The numbered boolean `m` is `true`. -/
def isTrue (m : Nat) : Formula := .isTrue (.tmp m)

/-- The numbered entry `i` of the kind `k`, as an argument. A store is read as a value. -/
def _root_.Diva.Formula.SlotKind.arg : SlotKind → Nat → VTerm
  | .int, i => .int (.tmp i)
  | .bool, i => .bool (.tmp i)
  | _, i => .tmp i

/-- The numbered entry `i` of the kind `k`, as a value of the program. A store is read as a
    value. -/
def _root_.Diva.Formula.SlotKind.sval : SlotKind → Nat → SVal
  | .int, i => .int (.tmp i)
  | .bool, i => .bool (isTrue i)
  | _, i => .val (.tmp i)

/-- `s` is a function. -/
def SVal.isFn : SVal → Bool
  | .fn .. => true
  | _ => false


/-- The value of `assert p`: `()`, or no value if `p` is `false`. As in OCaml, where
    `assert false` has any type. -/
def assertVal : Formula → SVal
  | .ff => .never
  | _ => .unit

/-- The steps and the value of a `let` of `s`: an integer or a boolean is the numbered entry
    `m`, with its fact. A `unit` needs no entry. A list keeps its term. `none` for a function
    or a `raise`. -/
def nameVal (m : Nat) : SVal → Option (List Step × SVal)
  | .int t => some ([.hyp .int (.eq (.tmp m) t)], .int (.tmp m))
  | .bool p => some ([.hyp .bool (.iff (isTrue m) p)], .bool (isTrue m))
  | .unit => some ([], .unit)
  | .val t => some ([], .val t)
  | .fn .. | .never => none

/-- The steps and the value of `if p then a else b`. An integer is the numbered integer `m`,
    with its fact. `none` if the branches give values of different sorts. -/
def joinVal (m : Nat) (p : Formula) : SVal → SVal → Option (List Step × SVal)
  | .int a, .int b =>
    some ([.hyp .int (.and (.imp p (.eq (.tmp m) a)) (.imp (.not p) (.eq (.tmp m) b)))],
      .int (.tmp m))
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
def joinSt (k : Nat) (p : Formula) (a b : STerm) : List Step × STerm :=
  if a = b then ([], a)
  else ([.hyp .store (.and (.imp p (.seq (.tmp k) a)) (.imp (.not p) (.seq (.tmp k) b)))], .tmp k)

/-- The steps and the value of `if p then a else b`: `joinVal`, else for two values of
    different sorts, such as a value and `()`, the numbered value `m`, which is the value of
    the branch that runs. -/
def joinValSt (m : Nat) (p : Formula) (a b : SVal) : Option (List Step × SVal) :=
  match joinVal m p a b with
  | some r => some r
  | none => do
    let ta ← a.asArg
    let tb ← b.asArg
    some ([.hyp .val (.and (.imp p (.veq (.tmp m) ta)) (.imp (.not p) (.veq (.tmp m) tb)))],
      .val (.tmp m))

/-- The step `s`, only when `q` holds: the steps of a branch of an `if`. -/
def guard (q : Formula) : Step → Step
  | .hyp k h => .hyp k (.imp q h)
  | .check c => .check (.imp q c)


/-- The steps after the two branches of a test on `p`, where the numbered entries go up to
    `k`, then the value and the store after these steps. `a` and `b` are the values of the
    branches, `sa` and `sb` their stores. `joinValSt` names the value of the branch that
    runs, and `joinSt` its store. -/
def joinBranches (k : Nat) (p : Formula) (a b : SVal) (sa sb : STerm) :
    Option (List Step × SVal × STerm) := do
  let (jv, v) ← joinValSt k p a b
  let js := joinSt (k + tmps jv) p sa sb
  return (jv ++ js.1, v, js.2)


/-- `p` after the steps `s`: a `∀` for each numbered integer, and a `∧` for each
    condition. -/
def wrap : List Step → Formula → Formula
  | [], p => p
  | .hyp k h :: s, p => .forall_ k h (wrap s p)
  | .check c :: s, p => .and c (wrap s p)

/-- The values `outer` of a local function: the values in `σ` of the names `ys`, as
    arguments. `none` if one of them isn't an argument, such as a function. -/
def outerVals (σ : List (Var × SVal)) : List Var → Option (List VTerm)
  | [] => some []
  | y :: ys => do
    let t ← (← σ.lookup y).asArg
    return t :: (← outerVals σ ys)

/-- The parameters of kinds `ks`, the numbered entries from `n` on, as arguments. -/
def paramArgs : Nat → List SlotKind → List VTerm
  | _, [] => []
  | n, k :: ks => k.arg n :: paramArgs (n + 1) ks

/-- `∀` over new parameters of kinds `ks`, around `p`. -/
def forallParams : List SlotKind → Formula → Formula
  | [], p => p
  | k :: ks, p => .forall_ k .tt (forallParams ks p)

/-- The postcondition of the contract of the local function `f`, on the arguments `ts`, the
    store `s` before, the result `v` and the store `s'` at the end. A boolean result is
    `true` or `false`. -/
def stResPost (f : Var) (s : STerm) (ts : List VTerm) (s' : STerm) : SVal → Formula
  | .bool p => .and (.imp p (.postOf f ts s (.bool (.lit true)) s'))
      (.imp (.not p) (.postOf f ts s (.bool (.lit false)) s'))
  | v => match v.asArg with
    | some t => .postOf f ts s t s'
    | none => .ff

/-- A function defined by `let rec`, such as a loop, as `vc` sees it. Its contract is the
    contract of its name. -/
structure LocalFn where
  /-- The names outside the function that its contract reads. -/
  outer : List Var
  /-- What each parameter holds. -/
  kinds : List SlotKind
  /-- The kind of the result. -/
  res : SlotKind := .val
  deriving Repr, Inhabited

/-- What a call of `l` needs, for `arity` parameters and the values `os` of its outer
    names. -/
def LocalFn.callable (l : LocalFn) (arity : Nat) (os : List VTerm) : Callable :=
  ⟨arity, os, l.res⟩

/-- The check of the body of `l`, the function `f`, whose steps and value are `gb`, on the
    arguments `args`: for all stores (the numbered store `n`) and all arguments, the
    precondition gives the postcondition. -/
def LocalFn.bodyCheck (l : LocalFn) (f : Var) (n : Nat) (args : List VTerm) (gb : Gen) :
    Formula :=
  .forall_ .store .tt (forallParams l.kinds (.imp (.pre f args (.tmp n))
    (wrap gb.steps (stResPost f (.tmp n) args gb.store gb.val))))

/-- The steps of the operation `o` on the store `s` that gives a value: `o` doesn't fail,
    and its value is the numbered value `m`. -/
def opSteps (s : STerm) (o : Formula.Op) (m : Nat) : List Step :=
  [.check (.ok s o), .hyp .val (.gives s o (.tmp m))]

/-- The steps of the operation `o` on values: `o` doesn't fail, and its value is the numbered
    value `m`. -/
def vopSteps (o : Formula.VOp) (m : Nat) : List Step :=
  [.check (.vok o), .hyp .val (.vgives o (.tmp m))]

/-- `some ()` if `b` holds, else `none`: a condition in the middle of a `do` block. -/
def need (b : Bool) : Option Unit := if b then some () else none

@[simp] theorem need_eq_some {b : Bool} {u : Unit} : need b = some u ↔ b = true := by
  cases b <;> simp [need]

mutual

/-- The steps and the value of `e`. `fs` has the name of each function of `Γ`, in order,
    with what a call needs if `e` can call it. `σ` gives the value of each name in scope.
    The numbered integers of `e` start at `n`. `locals` gives the contract of each function
    defined by `let rec`: the names that its contract reads, and its kinds. `st` is
    the store before `e`. -/
def gen (locals : List (Var × LocalFn)) (fs : List (Var × Option Callable))
    (σ : List (Var × SVal)) (n : Nat) (st : STerm) : Expr → Option Gen
  | .int k => some ⟨[], .int (.lit k), st⟩
  | .bool b => some ⟨[], .bool (if b then .tt else .ff), st⟩
  | .unit => some ⟨[], .unit, st⟩
  | .var x =>
    match fs.lookup x with
    | some (some c) => some ⟨[], .fn x c [] c.arity, st⟩
    | some none => none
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
    need ((fs.lookup x).isNone && (fs.lookup xs).isNone)
    let gs ← gen locals fs σ n st s
    let v ← gs.val.asList
    let cl ← listCond v
    let p := .veq v .nil
    let m := n + tmps gs.steps
    let ga ← gen locals fs σ m gs.store a
    let k := m + tmps ga.steps
    let gb ← gen locals fs ((xs, .val (.tmp (k + 1))) :: (x, .val (.tmp k)) :: σ) (k + 2)
      gs.store b
    let (js, w, s') ← joinBranches (k + 2 + tmps gb.steps) p ga.val gb.val ga.store gb.store
    let split := [.hyp .val .tt, .hyp .val (.veq v (.cons (.tmp k) (.tmp (k + 1))))]
    return ⟨gs.steps ++ (.check cl :: (ga.steps.map (guard p) ++
      ((split ++ gb.steps).map (guard (.not p)) ++ js))), w, s'⟩
  | .letin x a b =>
    -- the name of a function of `Γ` stays the name of that function
    if (fs.lookup x).isSome then none else do
    let ga ← gen locals fs σ n st a
    match ga.val with
    -- `a` gives no value, so `b` never runs
    | .never => return ⟨ga.steps, .never, ga.store⟩
    | va => do
      let m := n + tmps ga.steps
      let (hx, sx) ← nameVal m va
      let gb ← gen locals fs ((x, sx) :: σ) (m + tmps hx) ga.store b
      return ⟨ga.steps ++ (hx ++ gb.steps), gb.val, gb.store⟩
  | .ite c t e => do
    let gc ← gen locals fs σ n st c
    let p ← gc.val.asBool
    let gt ← gen locals fs σ (n + tmps gc.steps) gc.store t
    let ge ← gen locals fs σ (n + tmps gc.steps + tmps gt.steps) gc.store e
    let (js, v, s) ← joinBranches (n + tmps gc.steps + tmps gt.steps + tmps ge.steps) p gt.val
      ge.val gt.store ge.store
    return ⟨gc.steps ++ (gt.steps.map (guard p) ++ (ge.steps.map (guard (.not p)) ++ js)), v, s⟩
  -- `raise e`: proved code never raises, so the run must not get here
  | .raise _ => some ⟨[.check .ff], .never, st⟩
  -- `try e with x -> h`: `e` must not raise, so `h` never runs
  | .tryw e _ _ => gen locals fs σ n st e
  | .assert c => do
    let gc ← gen locals fs σ n st c
    let p ← gc.val.asCond
    return ⟨gc.steps ++ [.check p], assertVal p, gc.store⟩
  -- `ref e`: the new reference is a numbered value
  | .ref _ e => do
    let ge ← gen locals fs σ n st e
    let s := ge.store
    let o := .ref (← ge.val.asArg)
    let m := n + tmps ge.steps
    return ⟨ge.steps ++ opSteps s o m, .val (.tmp m), .after s o⟩
  -- `!r`: the value in the cell is a numbered value
  | .deref r => do
    let gr ← gen locals fs σ n st r
    let s := gr.store
    let o := .deref (← gr.val.asList)
    let m := n + tmps gr.steps
    return ⟨gr.steps ++ opSteps s o m, .val (.tmp m), s⟩
  -- `r := e`: the cell of `r` holds the value of `e` in the store after
  | .assign r e => do
    let gr ← gen locals fs σ n st r
    let ge ← gen locals fs σ (n + tmps gr.steps) gr.store e
    let s := ge.store
    let o := .assign (← gr.val.asList) (← ge.val.asArg)
    return ⟨gr.steps ++ (ge.steps ++ [.check (.ok s o)]), .unit, .after s o⟩
  -- `Array.make k e`: the new array is a numbered value
  | .alloc _ k e => do
    let gk ← gen locals fs σ n st k
    let ge ← gen locals fs σ (n + tmps gk.steps) gk.store e
    let s := ge.store
    let o := .alloc (← gk.val.asArg) (← ge.val.asArg)
    let m := n + tmps gk.steps + tmps ge.steps
    return ⟨gk.steps ++ (ge.steps ++ opSteps s o m), .val (.tmp m), .after s o⟩
  -- `a.(i)`: the element is a numbered value
  | .get a i => do
    let ga ← gen locals fs σ n st a
    let gi ← gen locals fs σ (n + tmps ga.steps) ga.store i
    let s := gi.store
    let o := .get (← ga.val.asList) (← gi.val.asArg)
    let m := n + tmps ga.steps + tmps gi.steps
    return ⟨ga.steps ++ (gi.steps ++ opSteps s o m), .val (.tmp m), s⟩
  -- `a.(i) <- e`: the element `i` of `a` holds the value of `e` in the store after
  | .set a i e => do
    let ga ← gen locals fs σ n st a
    let gi ← gen locals fs σ (n + tmps ga.steps) ga.store i
    let ge ← gen locals fs σ (n + tmps ga.steps + tmps gi.steps) gi.store e
    let s := ge.store
    let o := .set (← ga.val.asList) (← gi.val.asArg) (← ge.val.asArg)
    return ⟨ga.steps ++ (gi.steps ++ (ge.steps ++ [.check (.ok s o)])), .unit,
      .after s o⟩
  -- `Array.length a`: the length is a numbered value
  | .len a => do
    let ga ← gen locals fs σ n st a
    let s := ga.store
    let o := .len (← ga.val.asList)
    let m := n + tmps ga.steps
    return ⟨ga.steps ++ opSteps s o m, .val (.tmp m), s⟩
  -- `C e`: the value is a numbered value
  | .ctor c e => do
    let ge ← gen locals fs σ n st e
    let o ← ge.val.ctorOp c
    let m := n + tmps ge.steps
    return ⟨ge.steps ++ [.hyp .val (.vgives o (.tmp m))], .val (.tmp m), ge.store⟩
  -- `match s with C x -> hit | _ -> miss`: as `if` on "`s` is `C` applied to a value",
  -- where `hit` first names that value with a numbered value
  | .ctorCase s c x hit miss => do
    need (fs.lookup x).isNone
    let gs ← gen locals fs σ n st s
    let v ← gs.val.asList
    let p := .vok (.payload c v)
    let k := n + tmps gs.steps
    let gh ← gen locals fs ((x, .val (.tmp k)) :: σ) (k + 1) gs.store hit
    let gm ← gen locals fs σ (k + 1 + tmps gh.steps) gs.store miss
    let (js, w, s') ← joinBranches (k + 1 + tmps gh.steps + tmps gm.steps) p gh.val gm.val
      gh.store gm.store
    let split := [.hyp .val (.vgives (.payload c v) (.tmp k))]
    return ⟨gs.steps ++ (.check (.isCtor v) :: ((split ++ gh.steps).map (guard p) ++
      (gm.steps.map (guard (.not p)) ++ js))), w, s'⟩
  -- `{e₀; ...; eₙ}`: the record of the elements of the list `Expr.ofList [e₀, ..., eₙ]`
  | .record es => do
    let gl ← genList locals fs σ n st es
    let m := n + tmps gl.steps
    return ⟨gl.steps ++ [.hyp .val (.vgives (.record (← gl.val.asList)) (.tmp m))], .val (.tmp m),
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
  -- the call of a function of `Γ`, one argument at a time. The store after is the numbered
  -- store `m + 1`, and the result the numbered entry `m` of the kind `c.res`.
  | .app f a => do
    let gf ← gen locals fs σ n st f
    let ga ← gen locals fs σ (n + tmps gf.steps) gf.store a
    let m := n + tmps gf.steps + tmps ga.steps
    match gf.val, ga.val.asArg with
    | .fn y c ts 1, some t =>
      some ⟨gf.steps ++ (ga.steps ++
          [.check (.pre y (c.outer ++ ts ++ [t]) ga.store),
          .hyp c.res .tt, .hyp .store (.postOf y (c.outer ++ ts ++ [t]) ga.store
            (c.res.arg m) (.tmp (m + 1)))]),
          c.res.sval m, .tmp (m + 1)⟩
    | .fn i c ts (k + 2), some t =>
      some ⟨gf.steps ++ ga.steps, .fn i c (ts ++ [t]) (k + 1), ga.store⟩
    | _, _ => none
  -- a function defined by `let rec`, with its contract: the check of its body, then `e₂`,
  -- where calls of the function use the contract. The body starts from any store: the
  -- numbered store `n`.
  | .letrec f x b e₂ => do
    let l ← locals.lookup f
    let os ← outerVals σ l.outer
    let xs := x :: (splitLams b).1
    -- `f` and its parameters are new names
    need ((fs.lookup f).isNone && (σ.lookup f).isNone &&
      xs.all fun z => z != f && (fs.lookup z).isNone)
    -- one kind for each parameter
    need (l.kinds.length == xs.length)
    let fs' := (f, some (l.callable xs.length os)) :: fs
    let p := n + 1
    let σx := (x, (l.kinds.headD .int).sval p) :: σ
    let gb ← (match b with
      | .lam .. => genFun locals fs' σx (p + 1) l.kinds.tail (.tmp n) b
      | _ => gen locals fs' σx (p + 1) (.tmp n) b)
    let ge ← gen locals fs' σ n st e₂
    need !ge.val.isFn
    return ⟨.check (l.bodyCheck f n (os ++ paramArgs p l.kinds) gb) :: ge.steps, ge.val,
      ge.store⟩
  | _ => none

/-- The steps and the value of the body of `fun y -> e`, where `y` and the parameters of
    `e` are the numbered entries from `n` on, of the kinds `ks`. The body starts from the
    store `st`. -/
def genFun (locals : List (Var × LocalFn)) (fs : List (Var × Option Callable))
    (σ : List (Var × SVal)) (n : Nat) (ks : List SlotKind) (st : STerm) :
    Expr → Option Gen
  | .lam y e =>
    match e with
    | .lam .. => genFun locals fs ((y, (ks.headD .int).sval n) :: σ) (n + 1) ks.tail st e
    | _ => gen locals fs ((y, (ks.headD .int).sval n) :: σ) (n + 1) st e
  | _ => none

/-- The steps and the value of the list `Expr.ofList es`, as `gen` of `::` gives them
    (`genList_eq`). -/
def genList (locals : List (Var × LocalFn)) (fs : List (Var × Option Callable))
    (σ : List (Var × SVal)) (n : Nat) (st : STerm) : List Expr → Option Gen
  | [] => some ⟨[], .val .nil, st⟩
  | a :: as => do
    let ga ← gen locals fs σ n st a
    let gb ← genList locals fs σ (n + tmps ga.steps) ga.store as
    let (c, v) ← consVal ga.val gb.val
    return ⟨ga.steps ++ (gb.steps ++ [.check c]), v, gb.store⟩

end

/-- `σ` with the names `ys`, the numbered entries from `n` on, of the kinds `ks`. -/
def bindParams : List Var → List SlotKind → List (Var × SVal) → Nat → List (Var × SVal)
  | [], _, σ, _ => σ
  | y :: ys, ks, σ, n => bindParams ys ks.tail ((y, (ks.headD .int).sval n) :: σ) (n + 1)

/-- `genFun` gives the steps of the body after the parameters. -/
theorem genFun_lam {locals : List (Var × LocalFn)} {fs : List (Var × Option Callable)} :
    ∀ (e : Expr) (y : Var) (σ : List (Var × SVal)) (n : Nat) (ks : List SlotKind)
      (st : STerm),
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
    (σ : List (Var × SVal)) (n : Nat) (ks : List SlotKind) (st : STerm) (x : Var)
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


/-- The name `x` as a parameter of the kind `k`. A store is read as a value. -/
def _root_.Diva.Formula.SlotKind.var : SlotKind → Var → SVal
  | .int, x => .int (.var x)
  | .bool, x => .bool (.isTrue (.var x))
  | _, x => .val (.var x)

/-- The parameters `ps` with their kinds, then the global variables `gs` with their
    addresses. -/
def params (ps : List (Var × SlotKind)) (gs : List (Var × Nat) := []) : List (Var × SVal) :=
  ps.map (fun p => (p.1, p.2.var p.1)) ++ gs.map fun p => (p.1, .val (.ref p.2))

/-- The postcondition `post` on the store `st` at the end and the result `s`. A boolean
    result is `true` or `false`. -/
def resultPost (st : STerm) : SVal → Formula
  | .bool p =>
    .and (.imp p (.post st [.bool (.lit true)])) (.imp (.not p) (.post st [.bool (.lit false)]))
  | s => match s.asArg with
    | some t => .post st [t]
    | none => .ff


/-- The proof obligation of `e` for the postcondition `Q`: `e` runs without failure, and `Q`
    holds for the store at the end and the value of `e`. `ff` if
    `gen` doesn't cover `e`. `e` starts in the store `STerm.init`. If `int`, a result that is a
    value, such as `!r`, is checked to be an integer and named as one. -/
def vc (locals : List (Var × LocalFn)) (fs : List (Var × Option Callable))
    (σ : List (Var × SVal)) (n : Nat) (e : Expr) (Q : STerm → SVal → Formula)
    (int : Bool := false) : Formula :=
  match gen locals fs σ n .init e with
  | some g =>
    wrap (g.steps ++ (intArgIf int (n + tmps g.steps) g.val).1)
      (Q g.store (intArgIf int (n + tmps g.steps) g.val).2)
  | none => .ff

end Diva.Vc
