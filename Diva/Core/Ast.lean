namespace Diva

/-- A part of the source: the bytes from `start` to `stop`. -/
structure Span where
  start : Nat
  stop : Nat
  deriving Inhabited, Repr, BEq

/-- A name of the program, after the frontend (`Resolve`). The frontend gives each symbol
    of the program its own `id`: two `Var`s with the same `id` are the same symbol. So the
    passes after the frontend never look at scopes. `name` is the name in the source, for
    the messages and the files that DIVA writes. -/
structure Var where
  id : Nat
  name : String
  deriving DecidableEq, Hashable, Inhabited, Repr

/-- Compares the ids, then the names. The frontend gives one name to each id, so this is
    the same as comparing the ids. -/
instance : BEq Var := ⟨fun a b => a.id == b.id && a.name == b.name⟩

/-- `==` on two `Var`s written out: `simp` then computes it on numbers and strings. -/
@[simp] theorem Var.mk_beq_mk (i j : Nat) (n m : String) :
    (Var.mk i n == Var.mk j m) = (i == j && n == m) := rfl

instance : LawfulBEq Var where
  eq_of_beq {a b} h := by
    cases a
    cases b
    simp only [Var.mk_beq_mk, Bool.and_eq_true, beq_iff_eq] at h
    simp [h]
  rfl {a} := by
    cases a
    simp

instance : ToString Var := ⟨Var.name⟩

/-- The name `x` with its id, such as `x#3`: two names of the program have two texts. -/
def Var.text (x : Var) : String := s!"{x.name}#{x.id}"

namespace Var

/-- `_`: a name that is never read, such as the name of `let _ = e in ...` that a pass
    after the frontend adds. The frontend gives each `_` of the source its own `Var`. -/
def wild : Var := ⟨0, "_"⟩

/-- `x` is a name that is never read: `Var.wild`, or a `_` of the source, such as the
    parameter of `f(void)` in C. Each `_` of the source has its own `Var`, so that the
    analysis gives each one its own hint. -/
def anonymous (x : Var) : Bool := x.name == wild.name

/-- The name of the checks of the `requires` at the start of a function's body:
    `let %requires = assert t in body` (`BindingOf.withRequires`). -/
def requires : Var := ⟨1, "%requires"⟩

/-- The name of the check that the C frontend adds to `a % b` (`Overflow.remMark`). -/
def rem : Var := ⟨2, "%rem"⟩

/-- The name that marks a copy of a function at a call (`Inline.copy`). -/
def call : Var := ⟨3, "%call"⟩

/-- The name of the result in an overflow check (`Overflow.wrap`). -/
def overflow : Var := ⟨4, "%r"⟩

/-- The result of a contract that DIVA makes, such as the empty contract. -/
def result : Var := ⟨5, "result"⟩

/-- The names above. The frontend gives the other names the ids from `firstId` on. -/
def reserved : List Var := [wild, requires, rem, call, overflow, result]

/-- The first id that the frontend gives to a name of the program. -/
def firstId : Nat := 6

end Var

/-- Binary operators. -/
inductive BinOp where
  | add | sub | mul | div | mod
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq, Inhabited

def ppBinOp : BinOp → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .mod => "mod"
  | .eq  => "="
  | .ne  => "<>"
  | .lt  => "<"
  | .le  => "<="
  | .gt  => ">"
  | .ge  => ">="

/-- `op` is a comparison: its result is a boolean. -/
def BinOp.isCmp : BinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

/-- AST for the currently supported language (`doc/grammar.md` has the whole grammar,
    and says which commands support each rule). `α` is the type of the names: `String` in
    the frontends (`Src.Expr`), and `Var` after them (`Expr`).
```
e ::= n                                      -- natural number literal
    | true | false                           -- boolean literals
    | ()                                     -- unit literal
    | x                                      -- variable
    | e e                                    -- application (left-associative)
    | fun x -> e                             -- lambda
    | let x = e in e                         -- let binding
    | let [rec] f x = e in e                 -- [recursive] function
    | let rec f x = e and g y = e in e       -- mutually recursive functions
    | if e then e else e                     -- conditional
    | e op e                                 -- binary operator
    | [] | e :: e                            -- lists
    | match e with [] -> e | x :: xs -> e    -- list case match analysis
    | assert e                               -- runtime check
    | Array.make e e                         -- new array: length, initial value
    | e.(e) | e.(e) <- e                     -- array read and write
    | Array.length e                         -- array length
    | ref e | !e | e := e                    -- refs
    | for x = e to e do e done               -- loops, desugared to recursion
    | while e do e done
    | E | E e | raise e                      -- exceptions
    | try e with E x -> e | F -> e | k -> e  -- catch exceptions
```
-/
inductive ExprOf (α : Type) where
  | int   : Int → ExprOf α
  | bool  : Bool → ExprOf α
  | unit  : ExprOf α
  | var   : α → ExprOf α
  | app   : ExprOf α → ExprOf α → ExprOf α
  | lam   : α → ExprOf α → ExprOf α
  | letin : α → ExprOf α → ExprOf α → ExprOf α
  | letrec : α → α → ExprOf α → ExprOf α → ExprOf α
    -- `let rec f x = e1 in e2`. At the end of a chain of `letand`, the last function of
    -- the group.
  | letand : α → α → ExprOf α → ExprOf α → ExprOf α
    -- `let rec f x = e1 and REST`: the first function of a group of mutually recursive
    -- functions. `ExprOf.group` gives the group and the code after it.
  | ite   : ExprOf α → ExprOf α → ExprOf α → ExprOf α
  | binop : BinOp → ExprOf α → ExprOf α → ExprOf α
  | nil   : ExprOf α
  | cons  : ExprOf α → ExprOf α → ExprOf α
  | matchList : ExprOf α → ExprOf α → α → α → ExprOf α → ExprOf α
    -- `match e1 with [] -> e2 | s1 :: s2 -> e3`
  | assert : ExprOf α → ExprOf α
  | alloc : Nat → ExprOf α → ExprOf α → ExprOf α
    -- `Array.make n v`, the Nat is the id of the allocation site
  | get   : ExprOf α → ExprOf α → ExprOf α          -- `a.(i)`
  | set   : ExprOf α → ExprOf α → ExprOf α → ExprOf α   -- `a.(i) <- v`
  | len   : ExprOf α → ExprOf α                 -- `Array.length a`
  | listLen : ExprOf α → ExprOf α               -- `List.length l`
  | ref   : Nat → ExprOf α → ExprOf α
    -- `ref v`, the Nat is the id of the allocation site
  | deref : ExprOf α → ExprOf α                 -- `!r`
  | assign : ExprOf α → ExprOf α → ExprOf α         -- `r := v`
  | ctor  : String → ExprOf α → ExprOf α        -- `C v`: the constructor `C` applied to `v`
  | raise : ExprOf α → ExprOf α                 -- `raise e`
  | tryw  : ExprOf α → α → ExprOf α → ExprOf α
    -- `try e with k -> h`: catch any exception as `k`
  | ctorCase : ExprOf α → String → α → ExprOf α → ExprOf α → ExprOf α
    -- `match e1 with C x -> e2 | _ -> e3`: test the constructor of `e1`
  deriving Inhabited, BEq, DecidableEq

/-- An expression after the frontend: each name is a `Var`. -/
abbrev Expr := ExprOf Var

/-- A group of mutually recursive functions: the name, the parameter and the body of
    each one. -/
abbrev GroupOf (α : Type) := List (α × α × ExprOf α)

/-- A group after the frontend. -/
abbrev Group := GroupOf Var

/-- The group of functions that `e` starts, and the code after the group.
    - `letand f x b r` is `f`, then the group of `r`. Its code after the group is that
      of `r`.
    - `letrec f x b e` is the group `[(f, x, b)]`, and `e` comes after it.
    - Any other expression `e` is the empty group, and `e` comes after it.

    So `letand f x b e`, where `e` is neither `letand` nor `letrec`, is the group
    `[(f, x, b)]`, and `e` comes after it. -/
def ExprOf.group : ExprOf α → GroupOf α × ExprOf α
  | .letand f x b r =>
    let (gs, e) := r.group
    ((f, x, b) :: gs, e)
  | .letrec f x b e => ([(f, x, b)], e)
  | e => ([], e)

/-- Whether `e` is a `fun`. -/
def ExprOf.isLam : ExprOf α → Bool
  | .lam _ _ => true
  | _ => false

/-- `e` contains no call and doesn't have side effects on the store (no `Array.make`,
    `<-`, `ref` or `:=`). Such expressions can be optimized and replaced by their
    value. As in Lean, a pure expression may still fail (`1 / 0`, `assert`,
    `raise`). `mayFail` checks that separately. -/
def ExprOf.pure : ExprOf α → Bool
  | .int _ | .bool _ | .unit | .var _ | .nil | .lam _ _ => true
  | .app _ _ | .alloc .. | .set .. | .ref .. | .assign .. => false
  -- a group of functions: counted as not pure for now, which keeps the proofs simple
  | .letand .. => false
  | .letin _ a b | .binop _ a b | .cons a b | .get a b | .tryw a _ b => a.pure && b.pure
  | .letrec _ _ _ b | .assert b | .len b | .listLen b | .deref b | .ctor _ b
  | .raise b => b.pure
  | .ite c t e | .matchList c t _ _ e | .ctorCase c _ _ t e => c.pure && t.pure && e.pure

/-- The sub-expressions of `e`, in the order of the positions of `Loc`. -/
def ExprOf.kids : ExprOf α → List (ExprOf α)
  | .int _ | .bool _ | .unit | .var _ | .nil => []
  | .lam _ b | .assert b | .len b | .listLen b | .ref _ b | .deref b | .ctor _ b | .raise b =>
    [b]
  | .app a b | .letin _ a b | .letrec _ _ a b | .letand _ _ a b | .binop _ a b | .cons a b
  | .get a b | .assign a b | .alloc _ a b | .tryw a _ b => [a, b]
  | .ite a b c | .matchList a b _ _ c | .set a b c | .ctorCase a _ _ b c => [a, b, c]

/-- `e` as text. A name is written by `ToString`: a `Var` by its name in the source. -/
def ppExpr [ToString α] : ExprOf α → String
  | .int n         => toString n
  | .bool b        => toString b
  | .unit          => "()"
  | .var x         => toString x
  | .binop op a b  => s!"({ppExpr a} {ppBinOp op} {ppExpr b})"
  | .app f a       => s!"({ppExpr f} {ppExpr a})"
  | .lam x body    => s!"(fun {x} -> {ppExpr body})"
  | .letin x e1 e2 => s!"(let {x} = {ppExpr e1} in {ppExpr e2})"
  | .letrec f x e1 e2 => s!"(let rec {f} {x} = {ppExpr e1} in {ppExpr e2})"
  | .letand f x e1 r => s!"(let rec {f} {x} = {ppExpr e1}{ppAnd r}"
  | .ite c t e     => s!"(if {ppExpr c} then {ppExpr t} else {ppExpr e})"
  | .nil           => "[]"
  | .cons a b      => s!"({ppExpr a} :: {ppExpr b})"
  | .matchList s n x xs c =>
    s!"(match {ppExpr s} with [] -> {ppExpr n} | {x} :: {xs} -> {ppExpr c})"
  | .assert c      => s!"(assert {ppExpr c})"
  | .alloc _ n v   => s!"(Array.make {ppExpr n} {ppExpr v})"
  | .get a i       => s!"{ppExpr a}.({ppExpr i})"
  | .set a i v     => s!"({ppExpr a}.({ppExpr i}) <- {ppExpr v})"
  | .len a         => s!"(Array.length {ppExpr a})"
  | .listLen a     => s!"(List.length {ppExpr a})"
  | .ref _ v       => s!"(ref {ppExpr v})"
  | .deref r       => s!"!{ppExpr r}"
  | .assign r v    => s!"({ppExpr r} := {ppExpr v})"
  | .ctor c .unit   => c
  | .ctor c v       => s!"({c} {ppExpr v})"
  | .raise e       => s!"(raise {ppExpr e})"
  | .tryw e k h     => s!"(try {ppExpr e} with {k} -> {ppExpr h})"
  | .ctorCase s c x h m =>
    s!"(match {ppExpr s} with {c} {x} -> {ppExpr h} | _ -> {ppExpr m})"
where
  /-- The rest `r` of a group `let rec f x = e and r`: ` and g y = e2 ... in e3)`. -/
  ppAnd : ExprOf α → String
    | .letand g y e r => s!" and {g} {y} = {ppExpr e}{ppAnd r}"
    | .letrec g y e e2 => s!" and {g} {y} = {ppExpr e} in {ppExpr e2})"
    | e => s!" in {ppExpr e})"

instance [ToString α] : Repr (ExprOf α) := ⟨fun e _ => Std.Format.text (ppExpr e)⟩

instance [ToString α] : ToString (ExprOf α) := ⟨ppExpr⟩

/-- `fun x₁ -> ... -> fun xₙ -> body`, for the parameters `xs = [x₁, ..., xₙ]`. So
    `fun x y -> e` is `fun x -> fun y -> e`. -/
@[simp] def lams : List α → ExprOf α → ExprOf α
  | [], body => body
  | x :: xs, body => .lam x (lams xs body)

/-- The parameters of a function after its first one, and its body after them:
    `fun y -> fun z -> e` gives `[y, z]` and `e`. -/
def splitLams : ExprOf α → List α × ExprOf α
  | .lam y e =>
    let (ys, e') := splitLams e
    (y :: ys, e')
  | e => ([], e)

/-- Putting the parameters back in front of the body gives `e` again. -/
theorem lams_splitLams (e : ExprOf α) : lams (splitLams e).1 (splitLams e).2 = e := by
  induction e with
  | lam y b ih => simp [splitLams, ih]
  | _ => rfl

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

/-- The free names of `e`: the names that `e` uses, minus the names in `bound` and the
    names that `e` binds. A name is bound by `fun`, `let`, `let rec`,
    `match ... with x :: xs`, `try ... with k` and `E x`. `bound` are the names
    bound by the expressions "above" `e`: in `fun y -> e`, `y` is in `bound`
    for `e`. -/
def freeNames [BEq α] (bound : List α) : ExprOf α → List α
  | .int _ | .bool _ | .unit | .nil => []
  | .var x => if bound.contains x then [] else [x]
  | .lam x b => freeNames (x :: bound) b
  | .letin x a b => freeNames bound a ++ freeNames (x :: bound) b
  | .letrec f x a b => freeNames (f :: x :: bound) a ++ freeNames (f :: bound) b
  -- the body `a` sees all the functions of the group. In `r`, each later function of the
  -- group is bound where it is defined.
  | .letand f x a r =>
    freeNames (x :: ((ExprOf.letand f x a r).group.1.map (·.1)) ++ bound) a ++
      freeNames (f :: bound) r
  | .matchList s n x xs c =>
    freeNames bound s ++ freeNames bound n ++ freeNames (x :: xs :: bound) c
  | .tryw a k h => freeNames bound a ++ freeNames (k :: bound) h
  | .ctorCase s _ x h m =>
    freeNames bound s ++ freeNames (x :: bound) h ++ freeNames bound m
  | .assert b | .len b | .listLen b | .ref _ b | .deref b | .ctor _ b | .raise b =>
    freeNames bound b
  | .app a b | .binop _ a b | .cons a b | .get a b | .assign a b | .alloc _ a b =>
    freeNames bound a ++ freeNames bound b
  | .ite a b c | .set a b c => freeNames bound a ++ freeNames bound b ++ freeNames bound c

/-- A name bound "above" `e` is not free in `e`: removing `x` from `bound` adds only
    `x` to the free names. -/
theorem mem_freeNames_cons [BEq α] [LawfulBEq α] {y x : α} (e : ExprOf α) :
    ∀ bound : List α, y ∈ freeNames (x :: bound) e ↔ y ≠ x ∧ y ∈ freeNames bound e := by
  induction e generalizing x with
  | var z =>
    intro bound
    simp only [freeNames, List.contains_cons]
    grind
  | letand g z a r iha ihr =>
    -- `x` after other names `P`: the names of the group
    have hmid : ∀ P B, y ∈ freeNames (P ++ x :: B) a ↔ y ≠ x ∧ y ∈ freeNames (P ++ B) a := by
      intro P
      induction P with
      | nil => intro B; exact iha B
      | cons p P ihP =>
        intro B
        simp only [List.cons_append, iha, ihP]
        grind
    intro bound
    simp only [freeNames, List.mem_append, hmid, ihr]
    grind
  | _ =>
    intro bound
    simp only [freeNames, List.mem_append]
    -- `simp` already proves the cases with a single sub-expression
    try grind

/-- The names `P` bound above `e` are not free in `e`. -/
theorem mem_freeNames_append [BEq α] [LawfulBEq α] {y : α} (e : ExprOf α) :
    ∀ P B : List α, y ∈ freeNames (P ++ B) e ↔ y ∉ P ∧ y ∈ freeNames B e
  | [], B => by simp
  | p :: P, B => by
    rw [List.cons_append, mem_freeNames_cons, mem_freeNames_append e P B]
    simp only [List.mem_cons, not_or]
    grind

/-- A free name of the body of a function `(g, y, c)` of the group of `e` is its parameter
    `y`, a function of the group, or a free name of `e`. -/
theorem freeNames_group_body [BEq α] [LawfulBEq α] (e : ExprOf α) :
    ∀ m ∈ e.group.1, ∀ z ∈ freeNames [] m.2.2,
      z ∈ m.2.1 :: e.group.1.map (·.1) ∨ z ∈ freeNames [] e := by
  induction e with
  | letand f x a r _ ihr =>
    intro m hm z hz
    simp only [ExprOf.group, List.mem_cons] at hm
    rcases hm with rfl | hm
    · -- the body `a` of `f`
      by_cases hin : z ∈ x :: (ExprOf.letand f x a r).group.1.map (·.1)
      · exact .inl hin
      · right
        simp only [freeNames, List.mem_append]
        left
        rw [← List.append_nil (x :: _), List.cons_append, mem_freeNames_append]
        exact ⟨by simpa using hin, hz⟩
    · -- a body of a later function: free in `r`, or `f`
      rcases ihr m hm z hz with h | h
      · left
        simp only [ExprOf.group, List.map_cons, List.mem_cons] at h ⊢
        grind
      · by_cases hzf : z = f
        · left
          simp [ExprOf.group, hzf]
        · right
          simp only [freeNames, List.mem_append, mem_freeNames_cons]
          exact .inr ⟨hzf, h⟩
  | letrec g y c e2 =>
    intro m hm z hz
    simp only [ExprOf.group, List.mem_singleton] at hm
    subst hm
    by_cases hin : z = y ∨ z = g
    · left
      simp only [ExprOf.group, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil]
      grind
    · right
      simp only [freeNames, List.mem_append, mem_freeNames_cons]
      grind
  | _ =>
    intro m hm
    simp [ExprOf.group] at hm

/-- A free name of the code after the group of `e` is a function of the group, or a free
    name of `e`. -/
theorem freeNames_group_rest [BEq α] [LawfulBEq α] (e : ExprOf α) :
    ∀ z ∈ freeNames [] e.group.2, z ∈ e.group.1.map (·.1) ∨ z ∈ freeNames [] e := by
  induction e with
  | letand f x a r _ ihr =>
    intro z hz
    simp only [ExprOf.group] at hz
    rcases ihr z hz with h | h
    · left
      simp only [ExprOf.group, List.map_cons, List.mem_cons]
      exact .inr h
    · by_cases hzf : z = f
      · left
        simp [ExprOf.group, hzf]
      · right
        simp only [freeNames, List.mem_append, mem_freeNames_cons]
        exact .inr ⟨hzf, h⟩
  | letrec g y c e2 =>
    intro z hz
    simp only [ExprOf.group] at hz
    by_cases hzg : z = g
    · left
      simp [ExprOf.group, hzg]
    · right
      simp only [freeNames, List.mem_append, mem_freeNames_cons]
      exact .inr ⟨hzg, hz⟩
  | _ =>
    intro z hz
    exact .inr hz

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
