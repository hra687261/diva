import Diva.Frontend.Contract

/-!
# Top-level items (trusted)

What the frontends give: the top-level items of a program, with their contracts (`Spec`,
in `Contract`) and the types of their parameters (`Ty`).
-/

namespace Diva

/-- A type of the source language (OCaml or C), as the frontend gives it. `α` is the type of
    the names of the constructors, as in `ExprOf`. -/
inductive TyOf (α : Type) where
  | int
  /-- The integers from `lo` to `hi`: `int` of C, `char`, `Int32.t`, `Int64.t` of OCaml. -/
  | range (lo hi : Int)
  /-- A type of machine integers, such as `int` of C. -/
  | machine (t : IntType)
  | bool | unit | ctor | fn
  | list (t : TyOf α)
  /-- A ref, with the type of its contents. -/
  | ref (t : TyOf α)
  /-- A tuple: the constructor `c` of the tuples of its size, applied to the list of the
      components. -/
  | tuple (c : α) (ts : List (TyOf α))
  /-- A variant type: its constructors, each with the type of its argument, if any. -/
  | variant (cs : List (α × Option (TyOf α)))
  /-- Any value: a type variable, or a type that DIVA doesn't describe. -/
  | any
  deriving Inhabited, Repr, BEq

/-- A type after the frontend: each constructor is a `Var`. -/
abbrev Ty := TyOf Var

/-- `t` with each constructor `c` replaced by `f c`. -/
partial def TyOf.mapM [Monad m] [Inhabited (m (TyOf β))] (f : α → m β) : TyOf α → m (TyOf β)
  | .int => pure .int
  | .range lo hi => pure (.range lo hi)
  | .machine t => pure (.machine t)
  | .bool => pure .bool
  | .unit => pure .unit
  | .ctor => pure .ctor
  | .fn => pure .fn
  | .list t => return .list (← t.mapM f)
  | .ref t => return .ref (← t.mapM f)
  | .tuple c ts => return .tuple (← f c) (← ts.mapM (·.mapM f))
  | .variant cs => return .variant (← cs.mapM fun (c, t) => return (← f c, ← t.mapM (·.mapM f)))
  | .any => pure .any

/-- The kind of the values of the type `t`, if they have one. -/
def TyOf.kind? : TyOf α → Option Kind
  | .int | .range .. | .machine _ => some .int
  | .bool => some .bool
  | .list _ => some .list
  | _ => none

/-- A declaration `let f ... = e` or `let rec f x ... = e`, without what follows
    it. -/
inductive BindingOf (α : Type) where
  /-- `let f = e`. For `let f x y = e`, `e` is `fun x y -> e`. -/
  | val : α → ExprOf α → BindingOf α
  /-- `let rec f x = e`. For `let rec f x y = e`, `e` is `fun y -> e`. -/
  | recFn : α → α → ExprOf α → BindingOf α
  /-- `let rec f x = e and ...`: a function of mutually recursive functions.
      The next items are the other functions of the group. The last one is a `recFn`. -/
  | recAnd : α → α → ExprOf α → BindingOf α
  deriving BEq

/-- A declaration after the frontend. -/
abbrev Binding := BindingOf Var

/-- The name the declaration defines. -/
def BindingOf.name : BindingOf α → α
  | .val f _ | .recFn f _ _ | .recAnd f _ _ => f

/-- The expression that the declaration binds: `e` for `let f = e`, and the body after
    the first parameter for `let rec f x = e`. -/
def BindingOf.expr : BindingOf α → ExprOf α
  | .val _ e | .recFn _ _ e | .recAnd _ _ e => e

/-- The declaration, followed by `e`. -/
def BindingOf.bind : BindingOf α → ExprOf α → ExprOf α
  | .val f a, e => .letin f a e
  | .recFn f x a, e => .letrec f x a e
  | .recAnd f x a, e => .letand f x a e

/-- The invariants of the loops of a top-level item. The C frontend makes each loop a
    function `%loop` defined by `let rec`. The invariants are keyed by its name. -/
abbrev InvariantsOf (α : Type) := List (α × List (TermOf α))

/-- The invariants after the frontend. -/
abbrev Invariants := InvariantsOf Var

/-- What the frontend knows about a top-level item, besides its code. -/
structure ItemInfoOf (α : Type) where
  invariants : InvariantsOf α := []
  /-- The types of the parameters of the function, in order. Empty if they aren't known. -/
  params : List (TyOf α) := []
  /-- The type of the result of the function, of the top-level expression, or of the value
      of a global variable, if known. -/
  result : Option (TyOf α) := none
  /-- The loops of C and Rust in the item: the name of the function `%loop` of each loop,
      with the types of its parameters, in order. -/
  loops : List (α × List (TyOf α)) := []
  /-- The join points of C and Rust in the item: the functions `%join` that end the
      branches of an `if` (`C.join`). -/
  joins : List α := []
  /-- The loops of C and Rust in the item that have no invariant: the byte where `spec`
      puts the invariant of each one. In C, the loop starts there. In Rust, the code of the
      body of the loop starts there. `spec` asks the oracle for their invariants. -/
  bareLoops : List Nat := []
  deriving Inhabited, BEq

/-- What the frontend knows about a top-level item, after the frontend. -/
abbrev ItemInfo := ItemInfoOf Var

/-- A top-level item: a declaration `let f x = e` (without `in`), with the contract
    that follows it if there is one, or an expression. Both come with what the frontend
    knows about them. `α` is the type of the names, and `S` that of the contracts. -/
inductive ItemOf (α : Type) (S : Type) where
  | decl : BindingOf α → Option S → ItemInfoOf α → ItemOf α S
  | expr : ExprOf α → ItemInfoOf α → ItemOf α S
  deriving BEq

/-- A top-level item after the frontend. -/
abbrev Item := ItemOf Var Spec

/-- What the frontend knows about the item `i`. -/
def ItemOf.info : ItemOf α S → ItemInfoOf α
  | .decl _ _ info | .expr _ info => info

/-- The code of the item `i`: the expression that it binds, or the expression itself. -/
def ItemOf.code : ItemOf α S → ExprOf α
  | .decl b _ _ => b.expr
  | .expr e _ => e

/-- The invariants of the loops of the item `i`. -/
def ItemOf.invariants (i : ItemOf α S) : InvariantsOf α := i.info.invariants
/-! ## The names of the frontends

The frontends read the names of the source as strings, and give the items with these
names. `Resolve` then gives each symbol its `Var`. -/

namespace Src

/-- An expression of a frontend: its names are strings. -/
abbrev Expr := ExprOf String

abbrev Binding := BindingOf String

/-- The invariants of a frontend. -/
abbrev Invariants := InvariantsOf String

/-- What a frontend knows about a top-level item. -/
abbrev ItemInfo := ItemInfoOf String

/-- A type of a frontend: its constructors are strings. -/
abbrev Ty := TyOf String

abbrev Item := ItemOf String Spec

end Src

end Diva
