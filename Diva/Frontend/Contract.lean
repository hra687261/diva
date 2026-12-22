import Diva.Core.Ast

/-!
# Contracts (trusted)

The contracts of functions (`Spec`): their terms (`Term`) and their clauses (`Clause`).
-/

namespace Diva

/-- A part of the source: the bytes from `start` to `stop`. -/
structure Span where
  start : Nat
  stop : Nat
  deriving Inhabited, Repr, BEq, Hashable

/-- `s` moved `n` bytes later. -/
def Span.shift (n : Nat) (s : Span) : Span := ⟨s.start + n, s.stop + n⟩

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
    type of the names, as in `Expr`. -/
inductive Term (α : Type := Var) where
  | int : Int → Term α
  | bool : Bool → Term α
  | var : α → Term α
  | binop : BinOp → Term α → Term α → Term α
  | and : Term α → Term α → Term α
  | or : Term α → Term α → Term α
  | not : Term α → Term α
  /-- `length l`: the number of elements of the list `l`. -/
  | length : Term α → Term α
  /-- `inRange t a`: the integer `a` is in the machine integer type `t`, such as `int` of C. -/
  | inRange : IntType → Term α → Term α
  /-- `field t i`: the field `i` of the record `t`, such as `p.x` in C. -/
  | field : Term α → Nat → Term α
  /-- `old t`: the value of `t` in the store before the call. -/
  | old : Term α → Term α
  deriving Inhabited, Repr, BEq

/-- The names used in `t`. -/
def Term.vars : Term α → List α
  | .int _ | .bool _ => []
  | .var x => [x]
  | .binop _ a b | .and a b | .or a b => a.vars ++ b.vars
  | .not a | .length a | .inRange _ a | .field a _ | .old a => a.vars

/-- The names used in `t` inside an `old`. -/
def Term.oldVars : Term α → List α
  | .int _ | .bool _ | .var _ => []
  | .binop _ a b | .and a b | .or a b => a.oldVars ++ b.oldVars
  | .not a | .length a | .inRange _ a | .field a _ => a.oldVars
  | .old a => a.vars

/-- `t` without `old`, where each name `x` inside an `old` is replaced by `f x`. -/
def Term.unOld (f : α → α) : Term α → Term α
  | .old a => rename a
  | .binop op a b => .binop op (a.unOld f) (b.unOld f)
  | .and a b => .and (a.unOld f) (b.unOld f)
  | .or a b => .or (a.unOld f) (b.unOld f)
  | .not a => .not (a.unOld f)
  | .length a => .length (a.unOld f)
  | .inRange t a => .inRange t (a.unOld f)
  | .field a i => .field (a.unOld f) i
  | t => t
where
  /-- `t` with each name `x` replaced by `f x`. An `old` inside does nothing more. -/
  rename : Term α → Term α
  | .var x => .var (f x)
  | .binop op a b => .binop op (rename a) (rename b)
  | .and a b => .and (rename a) (rename b)
  | .or a b => .or (rename a) (rename b)
  | .not a => .not (rename a)
  | .length a => .length (rename a)
  | .inRange t a => .inRange t (rename a)
  | .field a i => .field (rename a) i
  | .old a => rename a
  | t => t

/-- `t` with each name `x` replaced by `f x`. -/
def Term.mapM [Monad m] (f : α → m β) : Term α → m (Term β)
  | .int n => pure (.int n)
  | .bool b => pure (.bool b)
  | .var x => return .var (← f x)
  | .binop op a b => return .binop op (← a.mapM f) (← b.mapM f)
  | .and a b => return .and (← a.mapM f) (← b.mapM f)
  | .or a b => return .or (← a.mapM f) (← b.mapM f)
  | .not a => return .not (← a.mapM f)
  | .length a => return .length (← a.mapM f)
  | .inRange t a => return .inRange t (← a.mapM f)
  | .field a i => return .field (← a.mapM f) i
  | .old a => return .old (← a.mapM f)

/-- A `requires` or `ensures` clause of a contract. -/
structure Clause (α : Type := Var) where
  term : Term α
  /-- Where the clause is in the file. `none` for a clause that DIVA adds, such as an
      inferred one. -/
  span : Option Span := none
  deriving Inhabited, Repr

/-- Two clauses are equal if they have the same term. Where they are doesn't count. -/
instance [BEq α] : BEq (Clause α) where
  beq a b := a.term == b.term

/-- The terms of the clauses `cs`. -/
def Clause.terms (cs : List (Clause α)) : List (Term α) := cs.map (·.term)

/-- The clause `c` with its names changed by `f`. -/
def Clause.mapM [Monad m] (f : α → m β) (c : Clause α) : m (Clause β) := do
  return { term := ← c.term.mapM f, span := c.span }

/-- The kind of a name of a contract: an integer, a boolean, a list or a record. -/
inductive Kind where
  | int | bool
  /-- A list, with the kind of its elements if it is known. -/
  | list (elem : Option Kind)
  /-- A record: the kind of each field, with its machine integer type if it has one, such
      as `int` of C. -/
  | record (fields : List (Kind × Option IntType))
  deriving Inhabited, Repr, BEq

/-- `k` is a list. -/
def Kind.isList : Kind → Bool
  | .list _ => true
  | _ => false

/-- `k` is a record. -/
def Kind.isRecord : Kind → Bool
  | .record _ => true
  | _ => false

/-- The kind of the value of `t`, if `t` shows it: a name doesn't. -/
def Term.kind? : Term α → Option Kind
  | .int _ | .length _ => some .int
  | .bool _ | .and .. | .or .. | .not _ | .inRange .. => some .bool
  | .binop op _ _ => some (if op.isCmp then .bool else .int)
  -- a field: its kind is in the type of the record
  | .var _ | .field .. => none
  | .old a => a.kind?

/-- The kinds that `t` gives to its names, if `t` is of the kind `k`: `length x` makes
    `x` a list, `not x` and `x || y` make `x` a boolean, and in `x = t`, `x` has the
    kind of `t`. -/
def Term.kindsAt (k : Kind) : Term α → List (α × Kind)
  | .int _ | .bool _ => []
  | .var x => [(x, k)]
  | .and a b | .or a b => a.kindsAt .bool ++ b.kindsAt .bool
  | .not a => a.kindsAt .bool
  | .length a => a.kindsAt (.list none)
  | .inRange _ a => a.kindsAt .int
  | .old a => a.kindsAt k
  -- a record: its kind comes from its type (`Spec.kinds`), not from its use
  | .field .. => []
  | .binop op a b =>
    if op == .eq || op == .ne then
      match a.kind? <|> b.kind? with
      | some k => a.kindsAt k ++ b.kindsAt k
      | none => []
    else a.kindsAt .int ++ b.kindsAt .int

/-- The kind of the name `x` in the clauses `ts` (each one is a boolean): a list or a
    boolean if a clause makes it one, else an integer. -/
def kindOf [BEq α] (ts : List (Term α)) (x : α) : Kind :=
  let ks := (ts.flatMap (·.kindsAt .bool)).filterMap fun (y, k) => if y == x then some k else none
  if ks.any (·.isList) then .list none else if ks.contains .bool then .bool else .int

/-- The contract of a function. `α` is the type of the names, as in `Expr`. -/
structure Spec (α : Type := Var) where
  /-- The name of the result in `ensures`. -/
  result : α
  requires : List (Clause α) := []
  ensures : List (Clause α) := []
  /-- The kinds of the names whose type the frontend knows (`Ty.kind?`). -/
  kinds : List (α × Kind) := []
  deriving Inhabited, Repr, BEq

/-- The empty contract: no `requires` and no `ensures`. -/
def Spec.empty : Spec := { result := Var.result }

/-- The terms of the `requires` of `sp`. -/
def Spec.requiresTerms (sp : Spec α) : List (Term α) := Clause.terms sp.requires

/-- The terms of the `ensures` of `sp`. -/
def Spec.ensuresTerms (sp : Spec α) : List (Term α) := Clause.terms sp.ensures

/-- The kind of the name `x` of `sp`: from its type if known (`kinds`), else from how the
    clauses of `sp` and the terms `extra` use it (`kindOf`). -/
def Spec.kindOf [BEq α] (sp : Spec α) (extra : List (Term α) := []) (x : α) : Kind :=
  (sp.kinds.lookup x).getD (Diva.kindOf (sp.requiresTerms ++ sp.ensuresTerms ++ extra) x)

namespace Src

/-- A term of a frontend. -/
abbrev Term := Diva.Term String

/-- The contract of a function, as a frontend reads it, such as the Gospel comment
    `(*@ r = f x requires ... ensures ... *)`. Without a header, the result is `result`. -/
structure Spec extends Diva.Spec String where
  result := "result"
  /-- The name of the function in the header, if there is one. -/
  name : Option String := none
  /-- The names of the parameters in the header. -/
  params : List String := []
  deriving Inhabited, Repr, BEq

/-- `sp` with the spans of its clauses moved `n` bytes later. -/
def Spec.shift (n : Nat) (sp : Spec) : Spec :=
  let clauses (cs : List (Clause String)) := cs.map fun c => { c with span := c.span.map (·.shift n) }
  { sp with requires := clauses sp.requires, ensures := clauses sp.ensures }

end Src

end Diva
