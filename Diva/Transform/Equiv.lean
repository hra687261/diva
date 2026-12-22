import Diva.Frontend.Resolve

/-!
# Equivalence of two functions (trusted)

`diva equiv A B --fn f`: `f` gives the same results in `A` and `B`. `prove` proves:
- `f_equiv`: on the `requires` of `A`, both bodies succeed with equal results.
- `f_requires_a_b`, `f_requires_b_a`: the two `requires` are equivalent.

Overflows are failures. Only runs that end are covered: if a body runs forever on some
arguments, nothing is proved for them.

Two loops at the end run in lockstep, related by `--invariant`. They must stop together,
use no store or calls, and have no `break`, `continue` or `return`. Each rule of the loops
is its own theorem.

Trusted: the product. `f` can't be recursive yet.
-/

namespace Diva.Equiv

/-- One of the two programs. -/
inductive Side where
  | first
  | second
  deriving BEq

instance : ToString Side where
  toString
    | .first => "first"
    | .second => "second"

/-- Why the two programs can't be compared. -/
inductive Error where
  | noFunction (fn : String) (side : Side)
  | arity (fn : String) (nA nB : Nat)
  /-- The body in `side` uses the store or calls a function. -/
  | notLocal (side : Side)
  /-- The loop in `side` has a `break`, a `continue` or a `return`. -/
  | jumps (side : Side)
  | goesOn (side : Side)
  | needsInvariant (fn : String)
  | oneLoop (fn : String)
  /-- The invariant `text` can't be read. -/
  | invariantSyntax (text : String) (e : SrcError)
  | unknownName (s : String) (side : Side)
  deriving BEq

/-- The text of `e`. -/
def Error.msg : Error → String
  | .noFunction fn side => s!"the {side} program has no function `{fn}` that isn't recursive"
  | .arity fn nA nB =>
    s!"`{fn}` doesn't have the same number of parameters in the two programs: \
      {nA} in the first, {nB} in the second"
  | .notLocal side =>
    s!"the body of the function in the {side} program reads or writes memory, or calls a function"
  | .jumps side => s!"the loop of the {side} program has a `break`, a `continue` or a `return`"
  | .goesOn side => s!"the loop of the {side} program goes on after it ends"
  | .needsInvariant fn =>
    s!"`{fn}` has a loop in both programs: give the relational invariant of the two \
      loops with `--invariant`"
  | .oneLoop fn => s!"`{fn}` has a loop at its end in only one of the two programs"
  | .invariantSyntax text e => (SourceMap.ofText text).error e
  | .unknownName s side =>
    s!"`{s}` in the invariant isn't a parameter of the loop or of the function \
      in the {side} program"

/-- A rule of two loops side by side, checked by its own theorem. -/
inductive Rule where
  | start
  | kept
  | stopTogether
  | results
  deriving BEq

/-- What it means when `r` can't be proved. -/
def Rule.msg : Rule → String
  | .start => "the invariant doesn't hold at the start of the loops"
  | .kept => "the invariant isn't kept by one iteration of both loops, or an iteration may fail"
  | .stopTogether => "the two loops may stop after different numbers of iterations"
  | .results => "the results after the loops may differ"

/-- The last non-recursive function named `fn` in `items`. -/
def findFn (fn : String) (items : List Item) :
    Option (Var × List Var × Expr × Option Spec × ItemInfo) :=
  items.reverse.findSome? fun
    | .decl (.val f e) sp info =>
      let (xs, body) := splitLams e
      if f.name == fn && !xs.isEmpty then some (f, xs, body, sp, info) else none
    | _ => none

/-! ## Two loops side by side -/

/-- `e` as a function and its arguments: `f a b` gives `f` and `[a, b]`. -/
def unApp : Expr → Expr × List Expr
  | .app f a => let (g, as) := unApp f; (g, as ++ [a])
  | e => (e, [])

/-- `f` applied to `args`. -/
def apps (f : Expr) (args : List Expr) : Expr := args.foldl .app f

/-- A body that ends with a loop, as the frontends write it:
    `let rec %loop ps = if cond then step else done in %loop inits`, after some `let`s. -/
structure Loop where
  /-- The `let`s before the loop, around `e`. -/
  before : Expr → Expr
  /-- The function `%loop` of the loop. -/
  f : Var
  ps : List Var
  cond : Expr
  step : Expr
  done : Expr
  inits : List Expr

/-- The loop at the end of `e`, if `e` is `let`s then a loop of `loops`. -/
def loopAtEnd (loops : List Var) : Expr → Option Loop
  | .letin x a b => (loopAtEnd loops b).map fun l => { l with before := fun e => .letin x a (l.before e) }
  | .letrec f x b r => do
    guard (loops.contains f)
    let (ps, inner) := splitLams b
    let .ite cond step done := inner | none
    let (.var g, inits) := unApp r | none
    guard (g == f && inits.length == ps.length + 1)
    return { before := id, f, ps := x :: ps, cond, step, done, inits }
  | _ => none

/-- Every path of `e` ends with a call of a function of `fs`. A local function whose body
    does so counts as one of `fs` after it. -/
partial def endsWithCall (fs : List Var) : Expr → Bool
  | .letin x a b =>
    endsWithCall (if a.isLam && endsWithCall fs (splitLams a).2 then x :: fs else fs) b
  | .ite _ t e => endsWithCall fs t && endsWithCall fs e
  | e => match unApp e with
    | (.var g, _ :: _) => fs.contains g
    | _ => false

/-- `e` doesn't read or write the store, and calls only the functions `fs` and those that
    it defines. -/
partial def localCode (fs : List Var) : Expr → Bool
  | .alloc .. | .get .. | .set .. | .len _ | .ref .. | .deref _ | .assign .. | .letand .. => false
  | .letin x a b => localCode fs a && localCode (if a.isLam then x :: fs else fs) b
  | .letrec f _ a b => localCode (f :: fs) a && localCode (f :: fs) b
  | e@(.app ..) => match unApp e with
    | (.var g, args) => fs.contains g && args.all (localCode fs)
    | _ => false
  | e => e.kids.all (localCode fs)

/-- Why the loop `l` of the body `e` can't run side by side with another loop, if it
    can't. `side` names the program. -/
def Loop.check (side : Side) (e : Expr) (l : Loop) : Option Error :=
  if !localCode [] e then some (.notLocal side)
  else if (freeNames [] l.step).count l.f != 1 || !endsWithCall [l.f] l.step then
    some (.jumps side)
  else if (freeNames [] l.done).contains l.f then some (.goesOn side)
  else none

/-- The code before `a` and `b`, then the loop `p` on the parameters of both, then `rest`. -/
def sideBySide (a b : Loop) (p : Var) (body rest : Expr) : Expr :=
  a.before (b.before (.letrec p (a.ps.headD p) (lams (a.ps.tail ++ b.ps) body) rest))

/-- One iteration of `a`, then one of `b`, then `next` on the new parameters `qa ++ qb`. -/
def iteration (a b : Loop) (qa qb : List Var) (next : Var) : Expr :=
  .letin a.f (lams qa (.letin b.f (lams qb (apps (.var next) ((qa ++ qb).map .var))) b.step))
    a.step

/-- `assert false`. -/
def fail : Expr := .assert (.bool false)

/-- The loops `a` and `b` side by side in the loop `p`, which fails if they don't stop
    together, then the comparison of their results. -/
def fuse (a b : Loop) (p : Var) (qa qb : List Var) : Expr :=
  sideBySide a b p
    (.ite a.cond (.ite b.cond (iteration a b qa qb p) fail)
      (.ite b.cond fail (.binop .eq a.done b.done)))
    (apps (.var p) (a.inits ++ b.inits))

/-- `e` without the local functions of its first `let`s that it never calls. -/
def dropUnused : Expr → Expr
  | .letin x a b =>
    let b := dropUnused b
    if a.isLam && !(freeNames [] b).contains x then b else .letin x a b
  | e => e

/-- One check for each rule of the loops, given the name of its loop, with its rule.
    Each loop is never called: `prove` checks its body. `chk` asserts `inv`. -/
def loopChecks (a b : Loop) (chk : Var) (qa qb : List Var) (inv : Term) :
    List ((Var → Expr) × Rule) :=
  let assertInv := Expr.letin chk (lams (a.ps ++ b.ps) (.assert inv.toExpr))
  let checks : List ((Var → Expr) × Rule) := [
    (fun _ => a.before (b.before (assertInv (apps (.var chk) (a.inits ++ b.inits)))), .start),
    (fun p => sideBySide a b p
      (assertInv (.ite a.cond (.ite b.cond (iteration a b qa qb chk) .unit) .unit)) .unit, .kept),
    (fun p => sideBySide a b p (.ite a.cond (.ite b.cond .unit fail) (.ite b.cond fail .unit))
      .unit, .stopTogether),
    (fun p => sideBySide a b p
      (.ite a.cond .unit (.ite b.cond .unit (.assert (.binop .eq a.done b.done)))) .unit,
      .results)]
  -- `vc` doesn't read a local function that is never called, such as a join point
  checks.map fun (e, note) => (fun p => .letin .wild (dropUnused (e p)) .unit, note)

/-- The invariant `text`, with its names resolved: in `a` or `xs`, or in `b` or `ys` if
    primed. -/
def invariant (text : String) (a b : Loop) (xs ys : List Var) : Except Error Term := do
  let t ← (parseTerm text).mapError (.invariantSyntax text)
  t.mapM fun s =>
    let (name, names, side) := if s.endsWith "'" then (s.dropEnd 1 |>.toString, b.ps ++ ys, Side.second)
      else (s, a.ps ++ xs, .first)
    match names.find? (·.name == name) with
    | some x => pure x
    | none => throw (.unknownName s side)

/-- The items given to `prove`, and the functions that `product` adds. `notes`: the
    functions of the rules of the loops, with their rule. -/
structure Product where
  items : List Item
  equiv : Var
  requires : List Var
  notes : List (Var × Rule) := []

/-- The functions of `p` with the three functions of the top of the file added. The first
    `nA` items of `p` are those of `A`, the rest those of `B`. -/
def product (fn : String) (nA : Nat) (p : Program) (inv : Option String := none) :
    Except Error Product := do
  let items := p.items.map (·.1)
  let some (_, xs, bodyA, spA, infoA) := findFn fn (items.take nA)
    | throw (.noFunction fn .first)
  let some (_, ys, bodyB, spB, infoB) := findFn fn (items.drop nA)
    | throw (.noFunction fn .second)
  if xs.length != ys.length then
    throw (.arity fn xs.length ys.length)
  -- the parameters of `B` become those of `A`
  let rename (y : Var) : Var := ((ys.zip xs).lookup y).getD y
  let bodyB := (ys.zip xs).foldr (fun (y, x) e => .letin y (.var x) e) bodyB
  let reqA := (spA.map (·.requires)).getD []
  let reqB := ((spB.map (·.requires)).getD []).map fun c =>
    { c with term := Id.run (c.term.mapM (pure ∘ rename)) }
  let kinds := (spA.map (·.kinds)).getD [] ++
    ((spB.map (·.kinds)).getD []).map fun (y, k) => (rename y, k)
  let fresh (i : Nat) (name : String) : Var := ⟨p.next + i, name⟩
  let r := fresh 0 "r"
  -- the loops and join points of both bodies are in `f_equiv`
  let info : ItemInfo := {
    infoA with
    result := none
    invariants := infoA.invariants ++ infoB.invariants
    loops := infoA.loops ++ infoB.loops
    joins := infoA.joins ++ infoB.joins
    bareLoops := [] }
  let (body, info, checks) : Expr × ItemInfo × List (Item × Var × Rule) ←
      match loopAtEnd (infoA.loops.map (·.1)) bodyA, loopAtEnd (infoB.loops.map (·.1)) bodyB with
    | some la, some lb => do
      if let some why := la.check .first bodyA then throw why
      if let some why := lb.check .second bodyB then throw why
      let some text := inv
        | throw (.needsInvariant fn)
      let t ← invariant text la lb xs ys
      -- the loop side by side, and new names for the parameters of its iteration
      let lp := fresh 4 "%loop"
      let qa := la.ps.zipIdx.map fun (x, i) => fresh (5 + i) x.name
      let qb := lb.ps.zipIdx.map fun (y, i) => fresh (5 + la.ps.length + i) y.name
      let tys (info : ItemInfo) (l : Loop) := (info.loops.lookup l.f).getD []
      -- the info of a body with the loop `l` side by side. `la.f` and `lb.f` are now local
      -- functions, copied at their calls as the joins.
      let loopInfo (l : Var) (joins : List Var) : ItemInfo := { info with
        invariants := [(l, [t])]
        loops := [(l, tys infoA la ++ tys infoB lb)]
        joins := info.joins ++ [la.f, lb.f] ++ joins }
      -- the checks of the rules, each with its own loop and its own name
      let k := 5 + la.ps.length + lb.ps.length
      let chk := fresh k "%inv"
      let checks := (loopChecks la lb chk qa qb t).zipIdx.map fun ((e, note), i) =>
        let f := fresh (k + 1 + 2 * i) s!"{fn}_loops{i + 1}"
        let l := fresh (k + 2 + 2 * i) "%loop"
        (Item.decl (.val f (lams xs (e l))) (some { result := r, requires := reqA, kinds })
          (loopInfo l [chk]), (f, note))
      pure (fuse la lb lp qa qb, loopInfo lp [], checks)
    | none, none => pure (.binop .eq bodyA bodyB, info, [])
    | _, _ => throw (.oneLoop fn)
  let equiv : Item := .decl (.val (fresh 1 s!"{fn}_equiv") (lams xs body))
    (some { result := r, requires := reqA, ensures := [{ term := .var r }],
            kinds := (r, .bool) :: kinds }) info
  -- the clauses `src` give the clauses `dst`
  let implies (i : Nat) (name : String) (src dst : List Clause) : Item :=
    .decl (.val (fresh i name) (lams xs .unit))
      (some { result := r, requires := src, ensures := dst, kinds })
      { infoA with result := none, invariants := [], loops := [], joins := [], bareLoops := [] }
  let decls := items.filter fun | .decl .. => true | .expr .. => false
  return {
    items := decls ++ [equiv, implies 2 s!"{fn}_requires_a_b" reqA reqB,
      implies 3 s!"{fn}_requires_b_a" reqB reqA] ++ checks.map (·.1)
    equiv := fresh 1 s!"{fn}_equiv"
    requires := [fresh 2 s!"{fn}_requires_a_b", fresh 3 s!"{fn}_requires_b_a"]
    notes := checks.map (·.2) }

end Diva.Equiv
