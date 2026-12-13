import Diva.Frontend.Loc
import Diva.Core.Interp

/-!
# Copies of functions at their calls (untrusted)

`expand` replaces a call `f a b` of a non-recursive `let f = fun x -> fun y -> e` by
`let x = a in let y = b in e`. Names are unique (`Resolve`), so a copy hides no name.
With a fuel (`--fuel`), a call on literals is run and replaced by its result.

Untrusted. `prove` copies every call of a local function (`Copies.all`): these have no
contract, and `wp` doesn't go through them. `analyze` copies only the calls that get a
function as an argument (`Copies.fnArgs`): the other calls use summaries (`Infer`).
-/

namespace Diva.Inline

/-- A function whose calls can be replaced: its parameters, its body, and the positions of
    the body. -/
structure Def where
  params : List Var
  body : Expr
  loc : Loc

/-- The functions and the literals defined around a place of the program, from the
    outermost one: the calls on literals are run with them (see the top of the file). -/
abbrev Scope := List Binding

/-- The literal `v`, if it is one: a number, a boolean, `()`, or a list of literals. -/
def literal : Value → Option Expr
  | .int n => some (.int n)
  | .bool b => some (.bool b)
  | .unit => some .unit
  | .nil => some .nil
  | .cons a b => do return .cons (← literal a) (← literal b)
  | _ => none

/-- `e` is a literal. -/
def isLiteral : Expr → Bool
  | .int _ | .bool _ | .unit | .nil => true
  | .cons a b => isLiteral a && isLiteral b
  | _ => false

/-- `e` is a literal, or the name of a literal of the scope `s`. -/
def known (s : Scope) : Expr → Bool
  | .var x => s.any fun | .val y a => y == x && isLiteral a | .recFn .. | .recAnd .. => false
  | e => isLiteral e

/-- The result of the call `e`, run by the interpreter with the functions of `s` and the
    fuel `fuel`, if the run gives a literal. -/
def runCall (fuel : Nat) (s : Scope) (e : Expr) : Option Expr :=
  match eval fuel [] [] (s.foldr (·.bind) e) with
  | .ok v _ => literal v
  | _ => none

/-- The parameters and the body of `e` if it is a `fun`, with the positions `l` of `e`. -/
def lamsOf : Expr → Loc → List Var × Expr × Loc
  | .lam x b, l =>
    let (xs, body, lb) := lamsOf b (l.kid 0)
    (x :: xs, body, lb)
  | e, l => ([], e, l)

/-- The function called by `e` and the arguments, with their positions: `f a b` gives
    `f` and `[a, b]`. -/
def spine : Expr → Loc → Expr × List LExpr
  | .app f a, l =>
    let (g, args) := spine f (l.kid 0)
    (g, args ++ [⟨a, l.kid 1⟩])
  | e, _ => (e, [])

/-- The copy of the body `d` of a call, with the arguments `args`:
    `let %call = () in let x = a in let y = b in body`, where `%call` is `Var.call`. `sp` is
    the span of the call: the messages about the copy name the call (`Report.diagnose`). -/
def copy (sp : Span) (d : Def) (args : List LExpr) : LExpr :=
  let e : LExpr := (d.params.zip args).foldr
    (fun ((x, a) : Var × LExpr) (e : LExpr) => ⟨.letin x a.expr e.expr, .node sp [a.loc, e.loc]⟩)
    ⟨d.body, d.loc⟩
  ⟨.letin Var.call .unit e.expr, .node sp [.leaf sp, e.loc]⟩

/-- Which calls `expand` replaces by copies of the functions called. -/
inductive Copies where
  /-- No call. -/
  | none
  /-- The calls that get a function as an argument: a context can't describe it. -/
  | fnArgs
  /-- Every call that gives all the parameters of a function that isn't recursive. -/
  | all
  deriving BEq

/-- `a` is a function: a `fun`, a function of `D`, or a name of `s` defined as one. -/
def isFnArg (D : List (Var × Def)) (s : Scope) : Expr → Bool
  | .lam .. => true
  | .var y => D.any (·.1 == y) || s.any fun
    | .val z a => z == y && !(lamsOf a default).1.isEmpty
    | .recFn z .. | .recAnd z .. => z == y
  | _ => false

/-- `e` with the calls chosen by `copies` replaced by copies of the functions of `D`. With a
    fuel, the calls on literals are run, with the scope `sc`. `skip`: never copied. -/
partial def expand (copies : Copies) (skip : List Var) (D : List (Var × Def)) (fuel : Option Nat)
    (sc : Scope) :
    Expr → Loc → LExpr
  | .letin f a b, l =>
    let a' := expand copies skip D fuel sc a (l.kid 0)
    let (xs, body, lb) := lamsOf a'.expr a'.loc
    -- the functions of `skip` aren't copied, nor any function with `Copies.none`
    let D' := if copies == .none || xs.isEmpty || skip.contains f then D
      else (f, ⟨xs, body, lb⟩) :: D
    -- a function or a literal is in the scope of `b`, another value isn't
    let isFn := !(lamsOf a (l.kid 0)).1.isEmpty
    let sc' := if isFn || isLiteral a then sc ++ [Binding.val f a] else sc
    let b' := expand copies skip D' fuel sc' b (l.kid 1)
    -- `f` is dropped if it was called, and all its calls were replaced
    if !xs.isEmpty && (freeNames [] b).contains f && !(freeNames [] b'.expr).contains f then b'
    else ⟨.letin f a'.expr b'.expr, .node l.span [a'.loc, b'.loc]⟩
  | e@(.app f a), l =>
    let (g, args) := spine e l
    let args := args.map fun (a : LExpr) => expand copies skip D fuel sc a.expr a.loc
    -- a call on literals, which the interpreter runs: its result
    let result := match fuel, g with
      | some n, .var _ =>
        if args.all (known sc ·.expr) then
          runCall n sc (args.foldl (fun g (a : LExpr) => .app g a.expr) g)
        else none
      | _, _ => none
    match result with
    | some v => ⟨v, .leaf l.span⟩
    | none =>
    -- a call with all the arguments of a function of `D` is replaced (with `Copies.fnArgs`,
    -- only if an argument is a function). Another call is kept: the calls in its parts may
    -- be replaced.
    let wanted := copies == .all || args.any (isFnArg D sc ·.expr)
    let full := match g with
      | .var g => (D.lookup g).filter fun (d : Def) => wanted && d.params.length == args.length
      | _ => none
    match full, copies with
    -- the copy knows the functions given as arguments: the calls in the copy that get
    -- one of them are replaced too
    | some d, .fnArgs =>
      let c := copy l.span d args
      expand copies skip D fuel sc c.expr c.loc
    | some d, _ => copy l.span d args
    | none, _ => two .app (expand copies skip D fuel sc f (l.kid 0))
      (expand copies skip D fuel sc a (l.kid 1)) l
  | .lam x b, l => one (.lam x) (expand copies skip D fuel sc b (l.kid 0)) l
  | .letrec f x b e, l =>
    let sc' := sc ++ [Binding.recFn f x b]
    two (.letrec f x) (expand copies skip D fuel sc' b (l.kid 0))
      (expand copies skip D fuel sc' e (l.kid 1)) l
  -- mutually recursive functions: not in the scope, so their calls aren't
  -- run
  | .letand f x b r, l =>
    two (.letand f x)
      (expand copies skip D fuel sc b (l.kid 0)) (expand copies skip D fuel sc r (l.kid 1)) l
  | .ite c t e, l =>
    three .ite (expand copies skip D fuel sc c (l.kid 0)) (expand copies skip D fuel sc t (l.kid 1))
      (expand copies skip D fuel sc e (l.kid 2)) l
  | .binop op a b, l =>
    two (.binop op)
      (expand copies skip D fuel sc a (l.kid 0)) (expand copies skip D fuel sc b (l.kid 1)) l
  | .cons a b, l => two .cons (expand copies skip D fuel sc a (l.kid 0))
    (expand copies skip D fuel sc b (l.kid 1)) l
  | .matchList s n x xs c, l =>
    three (fun s n c => .matchList s n x xs c) (expand copies skip D fuel sc s (l.kid 0))
      (expand copies skip D fuel sc n (l.kid 1)) (expand copies skip D fuel sc c (l.kid 2)) l
  | .assert c, l => one .assert (expand copies skip D fuel sc c (l.kid 0)) l
  | .alloc s n v, l =>
    two (.alloc s)
      (expand copies skip D fuel sc n (l.kid 0)) (expand copies skip D fuel sc v (l.kid 1)) l
  | .get a i, l => two .get (expand copies skip D fuel sc a (l.kid 0))
    (expand copies skip D fuel sc i (l.kid 1)) l
  | .set a i v, l =>
    three .set (expand copies skip D fuel sc a (l.kid 0)) (expand copies skip D fuel sc i (l.kid 1))
      (expand copies skip D fuel sc v (l.kid 2)) l
  | .len a, l => one .len (expand copies skip D fuel sc a (l.kid 0)) l
  | .listLen a, l => one .listLen (expand copies skip D fuel sc a (l.kid 0)) l
  | .ref s v, l => one (.ref s) (expand copies skip D fuel sc v (l.kid 0)) l
  | .deref r, l => one .deref (expand copies skip D fuel sc r (l.kid 0)) l
  | .assign r v, l =>
    two .assign (expand copies skip D fuel sc r (l.kid 0))
      (expand copies skip D fuel sc v (l.kid 1)) l
  | .ctor c v, l => one (.ctor c) (expand copies skip D fuel sc v (l.kid 0)) l
  | .raise v, l => one .raise (expand copies skip D fuel sc v (l.kid 0)) l
  | .tryw a k h, l =>
    two (fun a h => .tryw a k h) (expand copies skip D fuel sc a (l.kid 0))
      (expand copies skip D fuel sc h (l.kid 1)) l
  | .ctorCase s c x h m, l =>
    three (fun s h m => .ctorCase s c x h m) (expand copies skip D fuel sc s (l.kid 0))
      (expand copies skip D fuel sc h (l.kid 1))
      (expand copies skip D fuel sc m (l.kid 2)) l
  | .record e, l => one .record (expand copies skip D fuel sc e (l.kid 0)) l
  | .field e i, l => one (.field · i) (expand copies skip D fuel sc e (l.kid 0)) l
  | .setField e i v, l =>
    two (.setField · i ·) (expand copies skip D fuel sc e (l.kid 0))
      (expand copies skip D fuel sc v (l.kid 1)) l
  | .recordOf fs, l =>
    let fs := fs.mapIdx fun i f => expand copies skip D fuel sc f (l.kid i)
    ⟨.recordOf (fs.map (·.expr)), .node l.span (fs.map (·.loc))⟩
  | e@(.int _), l | e@(.bool _), l | e@.unit, l | e@(.var _), l | e@.nil, l => ⟨e, l⟩
where
  one (k : Expr → Expr) (a : LExpr) (l : Loc) : LExpr := ⟨k a.expr, .node l.span [a.loc]⟩
  two (k : Expr → Expr → Expr) (a b : LExpr) (l : Loc) : LExpr :=
    ⟨k a.expr b.expr, .node l.span [a.loc, b.loc]⟩
  three (k : Expr → Expr → Expr → Expr) (a b c : LExpr) (l : Loc) : LExpr :=
    ⟨k a.expr b.expr c.expr, .node l.span [a.loc, b.loc, c.loc]⟩

end Diva.Inline
