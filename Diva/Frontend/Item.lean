import Diva.Core.Ast

/-!
# Top-level items (trusted)

What the frontends give: the top-level items of a program, with their contracts (`Spec`),
the types of their parameters (`Ty`), and the positions in the source (`Span`).
-/

namespace Diva

/-- A part of the source: the bytes from `start` to `stop`. -/
structure Span where
  start : Nat
  stop : Nat
  deriving Inhabited, Repr, BEq

/-- A type of machine integers, of `bits` bits (at least 1). A signed type has the
    integers from `-2^(bits-1)` to `2^(bits-1) - 1`, and an unsigned one those from `0`
    to `2^bits - 1`. -/
structure IntType where
  bits : Nat
  signed : Bool := true
  deriving Inhabited, BEq, Repr

namespace IntType

def int63 : IntType := { bits := 63 }
def int32 : IntType := { bits := 32 }
def uint32 : IntType := { bits := 32, signed := false }
def int64 : IntType := { bits := 64 }

/-- The smallest integer of `t`. -/
def min (t : IntType) : Int := if t.signed then -((2 ^ (t.bits - 1) : Nat) : Int) else 0
/-- The largest integer of `t`. -/
def max (t : IntType) : Int :=
  if t.signed then (2 ^ (t.bits - 1) : Nat) - 1 else (2 ^ t.bits : Nat) - 1

/-- The integers of `t`, for messages: `8-bit integers`, or `8-bit unsigned integers`. -/
def describe (t : IntType) : String :=
  s!"{t.bits}-bit {if t.signed then "" else "unsigned "}integers"

end IntType

/-- A term of a contract: integers, booleans, names, `+`, `-`, `*`, comparisons, `&&`,
    `||`, `not`, and `length l` for a list `l`. Contracts use a small part of Gospel, the
    specification language for OCaml: https://ocaml-gospel.github.io/gospel/. `α` is the
    type of the names, as in `ExprOf`. -/
inductive TermOf (α : Type) where
  | int : Int → TermOf α
  | bool : Bool → TermOf α
  | var : α → TermOf α
  | binop : BinOp → TermOf α → TermOf α → TermOf α
  | and : TermOf α → TermOf α → TermOf α
  | or : TermOf α → TermOf α → TermOf α
  | not : TermOf α → TermOf α
  /-- `length l`: the number of elements of the list `l`. -/
  | length : TermOf α → TermOf α
  /-- `inRange t a`: the integer `a` is in the machine integer type `t`, such as `int` of C. -/
  | inRange : IntType → TermOf α → TermOf α
  deriving Inhabited, Repr, BEq

/-- A term after the frontend: each name is a `Var`. -/
abbrev Term := TermOf Var

/-- The names used in `t`. -/
def TermOf.vars : TermOf α → List α
  | .int _ | .bool _ => []
  | .var x => [x]
  | .binop _ a b | .and a b | .or a b => a.vars ++ b.vars
  | .not a | .length a | .inRange _ a => a.vars

/-- `t` with each name `x` replaced by `f x`. -/
def TermOf.mapM [Monad m] (f : α → m β) : TermOf α → m (TermOf β)
  | .int n => pure (.int n)
  | .bool b => pure (.bool b)
  | .var x => return .var (← f x)
  | .binop op a b => return .binop op (← a.mapM f) (← b.mapM f)
  | .and a b => return .and (← a.mapM f) (← b.mapM f)
  | .or a b => return .or (← a.mapM f) (← b.mapM f)
  | .not a => return .not (← a.mapM f)
  | .length a => return .length (← a.mapM f)
  | .inRange t a => return .inRange t (← a.mapM f)

/-- The kind of a name of a contract: an integer, a boolean or a list. -/
inductive Kind where
  | int | bool | list
  deriving Inhabited, Repr, BEq

/-- The kind of the value of `t`, if `t` shows it: a name doesn't. -/
def TermOf.kind? : TermOf α → Option Kind
  | .int _ | .length _ => some .int
  | .bool _ | .and .. | .or .. | .not _ | .inRange .. => some .bool
  | .binop op _ _ => some (if op.isCmp then .bool else .int)
  | .var _ => none

/-- The kinds that `t` gives to its names, if `t` is of the kind `k`: `length x` makes
    `x` a list, `not x` and `x || y` make `x` a boolean, and in `x = t`, `x` has the
    kind of `t`. -/
def TermOf.kindsAt (k : Kind) : TermOf α → List (α × Kind)
  | .int _ | .bool _ => []
  | .var x => [(x, k)]
  | .and a b | .or a b => a.kindsAt .bool ++ b.kindsAt .bool
  | .not a => a.kindsAt .bool
  | .length a => a.kindsAt .list
  | .inRange _ a => a.kindsAt .int
  | .binop op a b =>
    if op == .eq || op == .ne then
      match a.kind? <|> b.kind? with
      | some k => a.kindsAt k ++ b.kindsAt k
      | none => []
    else a.kindsAt .int ++ b.kindsAt .int

/-- The kind of the name `x` in the clauses `ts` (each one is a boolean): a list or a
    boolean if a clause makes it one, else an integer. -/
def kindOf [BEq α] (ts : List (TermOf α)) (x : α) : Kind :=
  let ks := (ts.flatMap (·.kindsAt .bool)).filterMap fun (y, k) => if y == x then some k else none
  if ks.contains .list then .list else if ks.contains .bool then .bool else .int

/-- A type of the source language (OCaml or C), as the frontend gives it. -/
inductive Ty where
  | int
  /-- The integers from `lo` to `hi`: `int` of C, `char`, `Int32.t`, `Int64.t` of OCaml. -/
  | range (lo hi : Int)
  /-- A type of machine integers, such as `int` of C. -/
  | machine (t : IntType)
  | bool | unit | ctor | fn
  | list (t : Ty)
  /-- A ref, with the type of its contents. -/
  | ref (t : Ty)
  | tuple (ts : List Ty)
  /-- A variant type: its constructors, each with the type of its argument, if any. -/
  | variant (cs : List (String × Option Ty))
  /-- Any value: a type variable, or a type that DIVA doesn't describe. -/
  | any
  deriving Inhabited, Repr, BEq

/-- The contract of a function after the frontend: its names are those of the function
    (its parameters), of the global variables, and `result`. -/
structure Spec where
  /-- The name of the result in `ensures`. -/
  result : Var := Var.result
  requires : List Term := []
  ensures : List Term := []
  /-- The spans of the `requires` clauses in the file, in the same order as `requires`.
      Empty if they aren't known, as for a contract that DIVA infers. -/
  requiresSpans : List Span := []
  /-- The spans of the `ensures` clauses in the file, in the same order as `ensures`.
      Empty if they aren't known. -/
  ensuresSpans : List Span := []
  deriving Inhabited, Repr

/-- Two contracts are equal if they have the same result and the same clauses. Where
    the clauses are in the file doesn't count. -/
instance : BEq Spec where
  beq a b := a.result == b.result && a.requires == b.requires && a.ensures == b.ensures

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
  params : List Ty := []
  /-- The type of the result of the function, of the top-level expression, or of the value
      of a global variable, if known. -/
  result : Option Ty := none
  /-- The loops of C and Rust in the item: the name of the function `%loop` of each loop,
      with the types of its parameters, in order. -/
  loops : List (α × List Ty) := []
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

/-- A term of a frontend. -/
abbrev Term := TermOf String

/-- A declaration of a frontend. -/
abbrev Binding := BindingOf String

/-- The invariants of a frontend. -/
abbrev Invariants := InvariantsOf String

/-- What a frontend knows about a top-level item. -/
abbrev ItemInfo := ItemInfoOf String

/-- The contract of a function, as a frontend reads it, written in a Gospel comment after
    it: `(*@ r = f x requires ... ensures ... *)`. -/
structure Spec where
  /-- The name of the result in `ensures`: `r` in the header `r = f x`, `result`
      without a header. -/
  result : String := "result"
  /-- The name of the function in the header, if there is one. -/
  name : Option String := none
  /-- The names of the parameters in the header. -/
  params : List String := []
  requires : List Term := []
  ensures : List Term := []
  /-- The spans of the `requires` clauses in the file, in the same order as `requires`. -/
  requiresSpans : List Span := []
  /-- The spans of the `ensures` clauses in the file, in the same order as `ensures`. -/
  ensuresSpans : List Span := []
  deriving Inhabited, Repr

/-- Two contracts are equal if they have the same header and the same clauses. Where
    the clauses are in the file doesn't count. -/
instance : BEq Spec where
  beq a b := a.result == b.result && a.name == b.name && a.params == b.params &&
    a.requires == b.requires && a.ensures == b.ensures

/-- A top-level item of a frontend. -/
abbrev Item := ItemOf String Spec

end Src

end Diva
