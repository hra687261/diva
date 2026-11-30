import Diva.Frontend.Loc
import Diva.Core.Interp

/-!
# Copies of functions at their calls (untrusted)

A function has one summary for all its calls, so a call can be reported because of
another: in `let f x = if x < 0 then raise E else x in f 1; f (-1)`, `f 1` may raise `E`.

`expand` replaces a call `f a b` of `let f = fun x -> fun y -> e` by
`let x = a in let y = b in e`, which is analysed with the values of `a` and `b` only.
Only calls that give all the parameters of a non-recursive `f` are replaced. `f` is dropped
if all its calls are.

**Calls on literals.** With a fuel (option `--fuel`), a call whose arguments are literals
(numbers, booleans, `()`, lists of literals, or names bound to them), is run by the
interpreter and replaced by its result.
The run sees only the functions and literals defined around the call (`Scope`). If it fails
or runs out of fuel, the call is kept.

Only the analysis that isn't proved yet uses the copies (`Report.mayFailUnproved`). The
names must be unique (`resolve`), so that a copy hides no name at the call.

TODO: one summary per abstract argument (tabulation), so that calls on exact abstract
values that aren't literals are precise too.
-/

namespace Diva.Inline

/-- A function whose calls can be replaced: its parameters, its body, and the positions of
    the body. -/
structure Def where
  params : List String
  body : Expr
  loc : Loc

/-- The functions and the literals defined around a place of the program, from the
    outermost one: the calls on literals are run with them (see the top of the file). -/
abbrev Scope := List Binding

/-- `s` without the functions named `x`: `x` is bound to something else, such as a
    parameter or a value. -/
def Scope.hide (s : Scope) (x : String) : Scope := s.filter (·.name != x)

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
  | .var x => s.any fun | .val y a => y == x && isLiteral a | .recFn .. => false
  | e => isLiteral e

/-- The result of the call `e`, run by the interpreter with the functions of `s` and the
    fuel `fuel`, if the run gives a literal. -/
def runCall (fuel : Nat) (s : Scope) (e : Expr) : Option Expr :=
  match eval fuel [] [] (s.foldr (·.bind) e) with
  | .ok v _ => literal v
  | _ => none

/-- The parameters and the body of `e` if it is a `fun`, with the positions `l` of `e`. -/
def lamsOf : Expr → Loc → List String × Expr × Loc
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

/-- The start of the names of the join points of C (`C.join`): `%join`, `%join%2`, ... Only `prove`
    copies them, since `wp` doesn't go through local functions. -/
def joinMark : String := "%join"

/-- The name that marks a copy: `let %call = () in ...`, with the span of the call, so
    that the messages about the copy can name the call (`Report.diagnose`). -/
def callMark : String := "%call"

/-- The copy of the body `d` of a call, with the arguments `args`:
    `let %call = () in let x = a in let y = b in body`. `sp` is the span of the call. -/
def copy (sp : Span) (d : Def) (args : List LExpr) : LExpr :=
  let e : LExpr := (d.params.zip args).foldr
    (fun ((x, a) : String × LExpr) (e : LExpr) => ⟨.letin x a.expr e.expr, .node sp [a.loc, e.loc]⟩)
    ⟨d.body, d.loc⟩
  ⟨.letin callMark .unit e.expr, .node sp [.leaf sp, e.loc]⟩

/-- `e` with its calls replaced by copies, where `D` gives the functions whose calls can
    be replaced. With a fuel, the calls on literals are also run, with the fuel and the
    functions `sc` defined around `e`, and replaced by their results. Without a fuel
    (`none`), they aren't. With `joins`, the join points of C are copied too (`joinMark`).
    `l` has the positions of `e`. -/
partial def expand (joins : Bool) (D : List (String × Def)) (fuel : Option Nat) (sc : Scope) :
    Expr → Loc → LExpr
  | .letin f a b, l =>
    let a' := expand joins D fuel sc a (l.kid 0)
    let (xs, body, lb) := lamsOf a'.expr a'.loc
    -- a join point of C is copied only with `joins`
    let D' := if xs.isEmpty || (!joins && f.startsWith joinMark) then D.filter (·.1 != f)
      else (f, ⟨xs, body, lb⟩) :: D
    -- a function or a literal is in the scope of `b`, another value isn't
    let isFn := !(lamsOf a (l.kid 0)).1.isEmpty
    let sc' := if isFn || isLiteral a then Scope.hide sc f ++ [Binding.val f a]
      else Scope.hide sc f
    let b' := expand joins D' fuel sc' b (l.kid 1)
    -- `f` is dropped if it was called, and all its calls were replaced
    if !xs.isEmpty && (freeNames [] b).contains f && !(freeNames [] b'.expr).contains f then b'
    else ⟨.letin f a'.expr b'.expr, .node l.span [a'.loc, b'.loc]⟩
  | e@(.app f a), l =>
    let (g, args) := spine e l
    let args := args.map fun (a : LExpr) => expand joins D fuel sc a.expr a.loc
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
    -- a call with all the arguments of a function of `D` is replaced. Another call is
    -- kept: the calls in its parts may be replaced.
    let full := match g with
      | .var g => (D.lookup g).filter fun (d : Def) => d.params.length == args.length
      | _ => none
    match full with
    | some d => copy l.span d args
    | none => two .app (expand joins D fuel sc f (l.kid 0)) (expand joins D fuel sc a (l.kid 1)) l
  | .lam x b, l => one (.lam x) (expand joins D fuel (Scope.hide sc x) b (l.kid 0)) l
  | .letrec f x b e, l =>
    let sc' := Scope.hide sc f ++ [Binding.recFn f x b]
    two (.letrec f x) (expand joins D fuel (Scope.hide sc' x) b (l.kid 0))
      (expand joins D fuel sc' e (l.kid 1)) l
  | .ite c t e, l =>
    three .ite (expand joins D fuel sc c (l.kid 0)) (expand joins D fuel sc t (l.kid 1))
      (expand joins D fuel sc e (l.kid 2)) l
  | .binop op a b, l =>
    two (.binop op) (expand joins D fuel sc a (l.kid 0)) (expand joins D fuel sc b (l.kid 1)) l
  | .cons a b, l => two .cons (expand joins D fuel sc a (l.kid 0)) (expand joins D fuel sc b (l.kid 1)) l
  | .matchList s n x xs c, l =>
    three (fun s n c => .matchList s n x xs c) (expand joins D fuel sc s (l.kid 0))
      (expand joins D fuel sc n (l.kid 1)) (expand joins D fuel (Scope.hide (Scope.hide sc x) xs) c (l.kid 2)) l
  | .assert c, l => one .assert (expand joins D fuel sc c (l.kid 0)) l
  | .alloc s n v, l =>
    two (.alloc s) (expand joins D fuel sc n (l.kid 0)) (expand joins D fuel sc v (l.kid 1)) l
  | .get a i, l => two .get (expand joins D fuel sc a (l.kid 0)) (expand joins D fuel sc i (l.kid 1)) l
  | .set a i v, l =>
    three .set (expand joins D fuel sc a (l.kid 0)) (expand joins D fuel sc i (l.kid 1))
      (expand joins D fuel sc v (l.kid 2)) l
  | .len a, l => one .len (expand joins D fuel sc a (l.kid 0)) l
  | .listLen a, l => one .listLen (expand joins D fuel sc a (l.kid 0)) l
  | .ref s v, l => one (.ref s) (expand joins D fuel sc v (l.kid 0)) l
  | .deref r, l => one .deref (expand joins D fuel sc r (l.kid 0)) l
  | .assign r v, l =>
    two .assign (expand joins D fuel sc r (l.kid 0)) (expand joins D fuel sc v (l.kid 1)) l
  | .ctor c v, l => one (.ctor c) (expand joins D fuel sc v (l.kid 0)) l
  | .raise v, l => one .raise (expand joins D fuel sc v (l.kid 0)) l
  | .tryw a k h, l =>
    two (fun a h => .tryw a k h) (expand joins D fuel sc a (l.kid 0))
      (expand joins D fuel (Scope.hide sc k) h (l.kid 1)) l
  | .ctorCase s c x h m, l =>
    three (fun s h m => .ctorCase s c x h m) (expand joins D fuel sc s (l.kid 0))
      (expand joins D fuel (Scope.hide sc x) h (l.kid 1))
      (expand joins D fuel sc m (l.kid 2)) l
  | e@(.int _), l | e@(.bool _), l | e@.unit, l | e@(.var _), l | e@.nil, l => ⟨e, l⟩
where
  one (k : Expr → Expr) (a : LExpr) (l : Loc) : LExpr := ⟨k a.expr, .node l.span [a.loc]⟩
  two (k : Expr → Expr → Expr) (a b : LExpr) (l : Loc) : LExpr :=
    ⟨k a.expr b.expr, .node l.span [a.loc, b.loc]⟩
  three (k : Expr → Expr → Expr → Expr) (a b c : LExpr) (l : Loc) : LExpr :=
    ⟨k a.expr b.expr c.expr, .node l.span [a.loc, b.loc, c.loc]⟩

end Diva.Inline
