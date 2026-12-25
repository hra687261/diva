import Diva.Frontend.Contract

/-!
# Top-level items (trusted)

What the frontends give: the top-level items of a program, with their contracts (`Spec`,
in `Contract`) and the types of their parameters (`Ty`).
-/

namespace Diva

/-- A type of the source language (OCaml or C), as the frontend gives it. `α` is the type of
    the names of the constructors, as in `Expr`. -/
inductive Ty (α : Type := Var) where
  | int
  /-- The integers from `lo` to `hi`: `int` of C, `char`, `Int32.t`, `Int64.t` of OCaml. -/
  | range (lo hi : Int)
  /-- A type of machine integers, such as `int` of C. -/
  | machine (t : IntType)
  | bool | unit | ctor | fn
  | list (t : Ty α)
  /-- A ref, with the type of its contents. -/
  | ref (t : Ty α)
  /-- An array, with the type of its elements, and its length if the type gives it. -/
  | array (t : Ty α) (len : Option Nat)
  /-- A record, such as a struct of C or a tuple of OCaml: the types of its fields. -/
  | record (ts : List (Ty α))
  /-- A variant type: its constructors, each with the type of its argument, if any. -/
  | variant (cs : List (α × Option (Ty α)))
  /-- Any value: a type variable, or a type that DIVA doesn't describe. -/
  | any
  deriving Inhabited, Repr, BEq

/-- `t` with each constructor `c` replaced by `f c`. -/
partial def Ty.mapM [Monad m] [Inhabited (m (Ty β))] (f : α → m β) : Ty α → m (Ty β)
  | .int => pure .int
  | .range lo hi => pure (.range lo hi)
  | .machine t => pure (.machine t)
  | .bool => pure .bool
  | .unit => pure .unit
  | .ctor => pure .ctor
  | .fn => pure .fn
  | .list t => return .list (← t.mapM f)
  | .ref t => return .ref (← t.mapM f)
  | .array t n => return .array (← t.mapM f) n
  | .record ts => return .record (← ts.mapM (·.mapM f))
  | .variant cs => return .variant (← cs.mapM fun (c, t) => return (← f c, ← t.mapM (·.mapM f)))
  | .any => pure .any

/-- The machine integer type of `t`, if it is one. -/
def Ty.machine? : Ty α → Option IntType
  | .machine t => some t
  | _ => none

/-- The kind of the values of the type `t`, if they have one. A record has one if each
    of its fields has one. -/
def Ty.kind? : Ty α → Option Kind
  | .int | .range .. | .machine _ => some .int
  | .bool => some .bool
  | .list t => some (.list t.kind?)
  | .array t _ => some (.array t.kind? t.machine?)
  | .record ts => (fields ts).map .record
  | _ => none
where
  /-- The kinds of the fields `ts`, with their machine types. -/
  fields : List (Ty α) → Option (List (Kind × Option IntType))
    | [] => some []
    | t :: ts => do return (← t.kind?, t.machine?) :: (← fields ts)

/-- A declaration `let f ... = e` or `let rec f x ... = e`, without what follows
    it. -/
inductive Binding (α : Type := Var) where
  /-- `let f = e`. For `let f x y = e`, `e` is `fun x y -> e`. -/
  | val : α → Expr α → Binding α
  /-- `let rec f x = e`. For `let rec f x y = e`, `e` is `fun y -> e`. -/
  | recFn : α → α → Expr α → Binding α
  /-- `let rec f x = e and ...`: a function of mutually recursive functions.
      The next items are the other functions of the group. The last one is a `recFn`. -/
  | recAnd : α → α → Expr α → Binding α
  deriving BEq

/-- The name the declaration defines. -/
def Binding.name : Binding α → α
  | .val f _ | .recFn f _ _ | .recAnd f _ _ => f

/-- The expression that the declaration binds: `e` for `let f = e`, and the body after
    the first parameter for `let rec f x = e`. -/
def Binding.expr : Binding α → Expr α
  | .val _ e | .recFn _ _ e | .recAnd _ _ e => e

/-- The declaration, followed by `e`. -/
def Binding.bind : Binding α → Expr α → Expr α
  | .val f a, e => .letin f a e
  | .recFn f x a, e => .letrec f x a e
  | .recAnd f x a, e => .letand f x a e

/-- The invariants of the loops of a top-level item. The C frontend makes each loop a
    function `%loop` defined by `let rec`. The invariants are keyed by its name. -/
abbrev Invariants (α : Type := Var) := List (α × List (Term α))

/-- What the frontend knows about a top-level item, besides its code. -/
structure ItemInfo (α : Type := Var) where
  invariants : Invariants α := []
  /-- The types of the parameters of the function, in order. Empty if they aren't known. -/
  params : List (Ty α) := []
  /-- The type of the result of the function, of the top-level expression, or of the value
      of a global variable, if known. -/
  result : Option (Ty α) := none
  /-- The loops of C and Rust in the item: the name of the function `%loop` of each loop,
      with the types of its parameters, in order. -/
  loops : List (α × List (Ty α)) := []
  /-- The join points of C and Rust in the item: the functions `%join` that end the
      branches of an `if` (`C.join`). -/
  joins : List α := []
  /-- The loops of C and Rust in the item that have no invariant: the byte where `spec`
      puts the invariant of each one. In C, the loop starts there. In Rust, the code of the
      body of the loop starts there. `spec` asks the oracle for their invariants. -/
  bareLoops : List Nat := []
  /-- The arrays that the function may write, from its parameters (`Store.frame`). `none`: no
      frame. `some []`: the function writes only what it creates. -/
  writes : Option (List (Term α)) := none
  /-- What the types of the parameters say, such as the bounds of a slice. Unchecked: the
      calls of `--entry` assume them (`withEntries`). -/
  facts : List (Term α) := []
  deriving Inhabited, BEq

/-- A top-level item: a declaration `let f x = e` (without `in`), with the contract
    that follows it if there is one, or an expression. Both come with what the frontend
    knows about them. `α` is the type of the names, and `S` that of the contracts. -/
inductive Item (α : Type := Var) (S : Type := Spec) where
  | decl : Binding α → Option S → ItemInfo α → Item α S
  | expr : Expr α → ItemInfo α → Item α S
  deriving BEq

/-- What the frontend knows about the item `i`. -/
def Item.info : Item α S → ItemInfo α
  | .decl _ _ info | .expr _ info => info

/-- The code of the item `i`: the expression that it binds, or the expression itself. -/
def Item.code : Item α S → Expr α
  | .decl b _ _ => b.expr
  | .expr e _ => e

/-- The invariants of the loops of the item `i`. -/
def Item.invariants (i : Item α S) : Invariants α := i.info.invariants
/-! ## The names of the frontends

The frontends read the names of the source as strings, and give the items with these
names. `Resolve` then gives each symbol its `Var`. -/

namespace Src

/-- An expression of a frontend: its names are strings. -/
abbrev Expr := Diva.Expr String

/-- A declaration of a frontend. -/
abbrev Binding := Diva.Binding String

/-- The invariants of a frontend. -/
abbrev Invariants := Diva.Invariants String

/-- What a frontend knows about a top-level item. -/
abbrev ItemInfo := Diva.ItemInfo String

/-- A type of a frontend: its constructors are strings. -/
abbrev Ty := Diva.Ty String

/-- A top-level item of a frontend. -/
abbrev Item := Diva.Item String Spec

end Src

end Diva
