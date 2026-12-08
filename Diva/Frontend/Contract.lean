import Diva.Core.Ast

/-!
# Contracts (trusted)

The contracts of functions (`Spec`): their terms (`TermOf`) and their clauses (`ClauseOf`).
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

/-- A `requires` or `ensures` clause of a contract. -/
structure ClauseOf (α : Type) where
  term : TermOf α
  /-- Where the clause is in the file. `none` for a clause that DIVA adds, such as an
      inferred one. -/
  span : Option Span := none
  deriving Inhabited, Repr

/-- Two clauses are equal if they have the same term. Where they are doesn't count. -/
instance [BEq α] : BEq (ClauseOf α) where
  beq a b := a.term == b.term

/-- A clause after the frontend. -/
abbrev Clause := ClauseOf Var

/-- The terms of the clauses `cs`. -/
def ClauseOf.terms (cs : List (ClauseOf α)) : List (TermOf α) := cs.map (·.term)

/-- The clause `c` with its names changed by `f`. -/
def ClauseOf.mapM [Monad m] (f : α → m β) (c : ClauseOf α) : m (ClauseOf β) := do
  return { term := ← c.term.mapM f, span := c.span }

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

/-- The contract of a function. `α` is the type of the names, as in `ExprOf`. -/
structure SpecOf (α : Type) where
  /-- The name of the result in `ensures`. -/
  result : α
  requires : List (ClauseOf α) := []
  ensures : List (ClauseOf α) := []
  /-- The kinds of the names whose type the frontend knows (`Ty.kind?`). -/
  kinds : List (α × Kind) := []
  deriving Inhabited, Repr, BEq

/-- The contract of a function after the frontend: its names are those of the function
    (its parameters), of the global variables, and `result`. -/
abbrev Spec := SpecOf Var

/-- The empty contract: no `requires` and no `ensures`. -/
def Spec.empty : Spec := { result := Var.result }

/-- The terms of the `requires` of `sp`. -/
def SpecOf.requiresTerms (sp : SpecOf α) : List (TermOf α) := ClauseOf.terms sp.requires

/-- The terms of the `ensures` of `sp`. -/
def SpecOf.ensuresTerms (sp : SpecOf α) : List (TermOf α) := ClauseOf.terms sp.ensures

/-- The kind of the name `x` of `sp`: from its type if known (`kinds`), else from how the
    clauses of `sp` and the terms `extra` use it (`kindOf`). -/
def SpecOf.kindOf [BEq α] (sp : SpecOf α) (extra : List (TermOf α) := []) (x : α) : Kind :=
  (sp.kinds.lookup x).getD (Diva.kindOf (sp.requiresTerms ++ sp.ensuresTerms ++ extra) x)

namespace Src

/-- A term of a frontend. -/
abbrev Term := TermOf String

/-- The contract of a function, as a frontend reads it, such as the Gospel comment
    `(*@ r = f x requires ... ensures ... *)`. Without a header, the result is `result`. -/
structure Spec extends SpecOf String where
  result := "result"
  /-- The name of the function in the header, if there is one. -/
  name : Option String := none
  /-- The names of the parameters in the header. -/
  params : List String := []
  deriving Inhabited, Repr, BEq

end Src

end Diva
