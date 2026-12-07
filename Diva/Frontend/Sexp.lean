import Diva.Frontend.Parser
import Diva.Frontend.Resolve

/-!
# Programs as S-expressions (untrusted)

The OCaml and Rust frontends (`frontend/ocaml`, `frontend/rust`) print the program that
they translate as S-expressions. This module reads them into the top-level items of a
program, with their positions, as DIVA's parser does (`Reader`).

```
PROGRAM ::= (program ITEM ...)
ITEM    ::= (let "f" EXPR [SPEC] [INFO])         let f = e
          | (letrec "f" "x" EXPR [SPEC] [INFO])  let rec f x = e
          | (letand "f" "x" EXPR [SPEC] [INFO])  let rec f x = e and ...: the next items
                                                 are the rest of the group, up to a `letrec`
          | (expr EXPR [INFO])                    ;; e
          | (types (START STOP "x" TYPE) ...)  the types of the parameters (`TypeHint`)
SPEC    ::= "(*@ ... *)" [START]           the text of the contract (Gospel)
          | (contract "r" CLAUSE ...)    a contract whose result is named `r`
CLAUSE  ::= (requires START STOP TERM) | (ensures START STOP TERM)
TERM    ::= (int N) | (bool true|false) | (var "x") | (binop OP TERM TERM)
          | (and TERM TERM) | (or TERM TERM) | (not TERM)
INFO    ::= (info FIELD ...)                what the frontend knows about the item
FIELD   ::= (params TYPE ...) | (result TYPE)  the types of the parameters and the result
          | (joins "k" ...)              the join points: functions that end the branches of an `if`
          | (loops ("l" TYPE ...) ...)   the functions of the loops, with the types of their parameters
          | (invariants ("l" TERM ...) ...)  the invariants of the loop `l`
          | (bareLoops START ...)        the loops without invariant: the byte where each one starts
```

A `SPEC` given as terms comes with an `INFO`.

The text of a contract may start with spaces and newlines. The frontend adds them
so that the positions in the contract are those of the file.

Each `EXPR` is one constructor of `Expr`, with the part of the source it comes from:
the bytes `START` to `STOP` of the OCaml file. Names are strings.

```
(int START STOP N)   (bool START STOP true|false)   (unit START STOP)   (nil START STOP)
(var START STOP "x")   (app START STOP F A)   (lam START STOP "x" B)
(letin START STOP "x" E1 E2)   (letrec START STOP "f" "x" B E2)
(letand START STOP "f" "x" B E2)   let rec f x = b and ..., where E2 is the rest of the group
(ite START STOP C T E)   (binop START STOP OP A B)   (cons START STOP A B)
(matchList START STOP S N "x" "xs" C)   (assert START STOP C)
(alloc START STOP N V)   (get START STOP A I)   (set START STOP A I V)   (len START STOP A)
(listlen START STOP L)
(ref START STOP V)   (deref START STOP R)   (assign START STOP R V)
(ctor START STOP "C" V)   (raise START STOP V)   (tryw START STOP A "k" H)
(ctorCase START STOP S "C" "x" H M)
OP ::= add | sub | mul | div | mod | eq | ne | lt | le | gt | ge
```

`alloc` and `ref` have no allocation site: `Resolve` numbers them.

`(overflow START STOP BITS [unsigned] E)` says that `E` computes an integer of `BITS` bits,
signed unless `unsigned` is given. It is `E`, followed by the check that its value fits
(`Overflow.wrap`), if it may not: an operation that can't overflow
(`Overflow.mayOverflow`), such as `mod`, isn't checked.
-/

namespace Diva

/-- An S-expression: a word, a string in quotes, or a list in parentheses. -/
inductive Sexp where
  | atom : String → Sexp
  | str : String → Sexp
  | list : List Sexp → Sexp
  deriving Inhabited, Repr, BEq

namespace Sexp

/-- The text of an S-expression, for error messages. -/
partial def text : Sexp → String
  | .atom a => a
  | .str s => s!"\"{s}\""
  | .list xs => "(" ++ " ".intercalate (xs.map text) ++ ")"

/-- The characters of a word: anything but spaces, parentheses and quotes. -/
def isWordChar (c : Char) : Bool :=
  !c.isWhitespace && c != '(' && c != ')' && c != '"'

/-- The S-expression at the start of `cs`, and the characters after it. -/
partial def parseOne : List Char → Except String (Sexp × List Char)
  | [] => .error "an S-expression ends too early"
  | c :: cs =>
    if c.isWhitespace then parseOne cs
    else if c == '(' then do
      let (xs, rest) ← parseList cs []
      return (.list xs, rest)
    else if c == ')' then .error "unexpected `)`"
    else if c == '"' then do
      let (s, rest) ← parseStr cs ""
      return (.str s, rest)
    else
      let word := (c :: cs).takeWhile isWordChar
      return (.atom (String.ofList word), (c :: cs).dropWhile isWordChar)
where
  /-- The elements of a list until its `)`, after `acc`. -/
  parseList (cs : List Char) (acc : List Sexp) : Except String (List Sexp × List Char) :=
    match cs.dropWhile Char.isWhitespace with
    | ')' :: rest => .ok (acc.reverse, rest)
    | [] => .error "a list has no `)`"
    | cs => do
      let (x, rest) ← parseOne cs
      parseList rest (x :: acc)
  /-- The rest of a string after `acc`, until its closing quote. `\"` and `\\` are a
      quote and a backslash. -/
  parseStr (cs : List Char) (acc : String) : Except String (String × List Char) :=
    match cs with
    | '"' :: rest => .ok (acc, rest)
    | '\\' :: c :: rest => parseStr rest (acc.push c)
    | c :: rest => parseStr rest (acc.push c)
    | [] => .error "a string has no closing quote"

/-- The S-expression of the whole text `s`. -/
def parse (s : String) : Except String Sexp := do
  let (x, rest) ← parseOne s.toList
  if rest.all Char.isWhitespace then return x
  else .error "text after the S-expression"

/-- A natural number. -/
def nat : Sexp → Except String Nat
  | .atom a => match a.toNat? with
    | some n => .ok n
    | none => .error s!"`{a}` is not a natural number"
  | x => .error s!"`{x.text}` is not a natural number"

/-- An integer, maybe negative. -/
def int : Sexp → Except String Int
  | .atom a => match a.toInt? with
    | some n => .ok n
    | none => .error s!"`{a}` is not an integer"
  | x => .error s!"`{x.text}` is not an integer"

/-- A name, in quotes. -/
def name : Sexp → Except String String
  | .str s => .ok s
  | x => .error s!"`{x.text}` is not a name in quotes"

def binOp : Sexp → Except String BinOp
  | .atom "add" => .ok .add | .atom "sub" => .ok .sub | .atom "mul" => .ok .mul
  | .atom "div" => .ok .div | .atom "mod" => .ok .mod | .atom "eq" => .ok .eq
  | .atom "ne" => .ok .ne | .atom "lt" => .ok .lt | .atom "le" => .ok .le
  | .atom "gt" => .ok .gt | .atom "ge" => .ok .ge
  | x => .error s!"`{x.text}` is not an operator"

/-- `e`, followed by the check that its value fits in `t`. An operation whose result always
    fits, such as `mod` or a comparison, isn't checked. -/
def overflow (span : Span) (t : IntType) (e : Src.LExpr) : Src.LExpr :=
  match e.expr with
  | .binop op _ _ => if Overflow.mayOverflow op then Overflow.wrap t e span else e
  | _ => Overflow.wrap t e span

/-- The expression of `x`, with its positions. -/
partial def expr (x : Sexp) : Except String Src.LExpr := do
  let .list (.atom k :: start :: stop :: args) := x
    | .error s!"`{x.text}` is not an expression"
  let span : Span := ⟨← nat start, ← nat stop⟩
  -- the expression `e`, whose sub-expressions have the positions `ls`
  let node (e : Src.Expr) (ls : List Src.LExpr) : Src.LExpr := ⟨e, .node span (ls.map (·.loc))⟩
  match k, args with
  | "int", [n] => return node (.int (← int n)) []
  | "bool", [.atom "true"] => return node (.bool true) []
  | "bool", [.atom "false"] => return node (.bool false) []
  | "unit", [] => return node .unit []
  | "nil", [] => return node .nil []
  | "var", [y] => return node (.var (← name y)) []
  | "app", [f, a] =>
    let f ← expr f
    let a ← expr a
    return node (.app f.expr a.expr) [f, a]
  | "lam", [y, b] =>
    let b ← expr b
    return node (.lam (← name y) b.expr) [b]
  | "letin", [y, e1, e2] =>
    let e1 ← expr e1
    let e2 ← expr e2
    return node (.letin (← name y) e1.expr e2.expr) [e1, e2]
  | "letrec", [f, y, b, e2] =>
    let b ← expr b
    let e2 ← expr e2
    return node (.letrec (← name f) (← name y) b.expr e2.expr) [b, e2]
  | "letand", [f, y, b, e2] =>
    let b ← expr b
    let e2 ← expr e2
    return node (.letand (← name f) (← name y) b.expr e2.expr) [b, e2]
  | "ite", [c, t, e] =>
    let c ← expr c
    let t ← expr t
    let e ← expr e
    return node (.ite c.expr t.expr e.expr) [c, t, e]
  | "binop", [op, a, b] =>
    let a ← expr a
    let b ← expr b
    return node (.binop (← binOp op) a.expr b.expr) [a, b]
  | "cons", [a, b] =>
    let a ← expr a
    let b ← expr b
    return node (.cons a.expr b.expr) [a, b]
  | "matchList", [s, n, y, ys, c] =>
    let s ← expr s
    let n ← expr n
    let c ← expr c
    return node (.matchList s.expr n.expr (← name y) (← name ys) c.expr) [s, n, c]
  | "assert", [c] =>
    let c ← expr c
    return node (.assert c.expr) [c]
  | "alloc", [n, v] =>
    let n ← expr n
    let v ← expr v
    return node (.alloc 0 n.expr v.expr) [n, v]
  | "get", [a, i] =>
    let a ← expr a
    let i ← expr i
    return node (.get a.expr i.expr) [a, i]
  | "set", [a, i, v] =>
    let a ← expr a
    let i ← expr i
    let v ← expr v
    return node (.set a.expr i.expr v.expr) [a, i, v]
  | "len", [a] =>
    let a ← expr a
    return node (.len a.expr) [a]
  | "listlen", [a] =>
    let a ← expr a
    return node (.listLen a.expr) [a]
  | "ref", [v] =>
    let v ← expr v
    return node (.ref 0 v.expr) [v]
  | "deref", [r] =>
    let r ← expr r
    return node (.deref r.expr) [r]
  | "assign", [r, v] =>
    let r ← expr r
    let v ← expr v
    return node (.assign r.expr v.expr) [r, v]
  | "ctor", [c, v] =>
    let v ← expr v
    return node (.ctor (← name c) v.expr) [v]
  | "raise", [v] =>
    let v ← expr v
    return node (.raise v.expr) [v]
  | "tryw", [a, y, h] =>
    let a ← expr a
    let h ← expr h
    return node (.tryw a.expr (← name y) h.expr) [a, h]
  | "ctorCase", [s, c, y, h, m] =>
    let s ← expr s
    let h ← expr h
    let m ← expr m
    return node (.ctorCase s.expr (← name c) (← name y) h.expr m.expr) [s, h, m]
  | "overflow", [bits, e] => return overflow span { bits := ← nat bits } (← expr e)
  | "overflow", [bits, .atom "unsigned", e] =>
    return overflow span { bits := ← nat bits, signed := false } (← expr e)
  | _, _ => .error s!"`{x.text}` is not an expression"

/-- The error of `x`, without a position. -/
def noPos (x : Except String α) : Except SrcError α := x.mapError fun msg => { msg }

/-- The contract of a declaration, if it has one. Its bytes are those of its file, which
    starts at the given byte in a program of several files. -/
def spec : List Sexp → Except SrcError (Option Src.Spec)
  | [] => .ok none
  -- the frontend puts spaces before the contract in `s`, so its bytes are those of its file
  | [.str s] => (parseSpec s).map some
  | [.str s, start] => do
    let start ← noPos (nat start)
    -- the bytes of the contract are in its file, which starts at the byte `start`
    let sp ← (spec [.str s]).mapError fun e => { e with pos := e.pos.map (start + ·) }
    let shift (sp : Span) : Span := ⟨start + sp.start, start + sp.stop⟩
    return sp.map fun sp => { sp with requiresSpans := sp.requiresSpans.map shift,
                                      ensuresSpans := sp.ensuresSpans.map shift }
  | xs => .error { msg := s!"`{(Sexp.list xs).text}` is not a contract" }

/-- A type, as the frontend writes it (`Ty`). -/
partial def ty : Sexp → Except String Ty
  | .atom "int" => .ok .int
  | .atom "bool" => .ok .bool
  | .atom "unit" => .ok .unit
  | .atom "ctor" => .ok .ctor
  | .atom "fun" => .ok .fn
  | .atom "any" => .ok .any
  | .list [.atom "range", lo, hi] => return .range (← int lo) (← int hi)
  | .list [.atom "machine", bits] => return .machine { bits := ← nat bits }
  | .list [.atom "machine", bits, .atom "unsigned"] =>
    return .machine { bits := ← nat bits, signed := false }
  | .list [.atom "list", t] => return .list (← ty t)
  | .list [.atom "ref", t] => return .ref (← ty t)
  | .list (.atom "tuple" :: ts) => return .tuple (← ts.mapM ty)
  | .list (.atom "variant" :: cs) => return .variant (← cs.mapM ctor)
  | x => .error s!"`{x.text}` is not a type"
where
  ctor : Sexp → Except String (String × Option Ty)
    | .list [c] => return (← name c, none)
    | .list [c, t] => return (← name c, some (← ty t))
    | x => .error s!"`{x.text}` is not a constructor with its type"

/-- The item `(types (START STOP "x" TYPE) ...)`: the types of the parameters. -/
def typeItem : Sexp → Except String (List TypeHint)
  | .list (.atom "types" :: ts) => ts.mapM fun
    | .list [a, b, x, t] => return ⟨← nat a, ← nat b, ← name x, ← ty t⟩
    | x => .error s!"`{x.text}` is not the type of a parameter"
  | _ => .ok []

/-- The types of the parameters in the program `s`, from its item `(types ...)`. -/
def types (s : String) : Except String (List TypeHint) := do
  match ← parse s with
  | .list (.atom "program" :: xs) => return (← xs.mapM typeItem).flatten
  | x => .error s!"`{x.text}` is not a program"

/-- A term of a contract, as the Rust frontend writes it (`TERM`). -/
partial def term : Sexp → Except String Src.Term
  | .list [.atom "int", n] => return .int (← int n)
  | .list [.atom "bool", .atom "true"] => return .bool true
  | .list [.atom "bool", .atom "false"] => return .bool false
  | .list [.atom "var", x] => return .var (← name x)
  | .list [.atom "binop", o, a, b] => return .binop (← binOp o) (← term a) (← term b)
  | .list [.atom "and", a, b] => return .and (← term a) (← term b)
  | .list [.atom "or", a, b] => return .or (← term a) (← term b)
  | .list [.atom "not", a] => return .not (← term a)
  | x => .error s!"`{x.text}` is not a term"

/-- The contract `(contract "r" CLAUSE ...)`, whose result is named `r`. -/
def contract (r : Sexp) (clauses : List Sexp) : Except String Src.Spec := do
  clauses.foldlM (init := { result := ← name r }) fun sp c => match c with
    | .list [.atom "requires", a, b, t] => return { sp with
        requires := sp.requires ++ [← term t], requiresSpans := sp.requiresSpans ++ [⟨← nat a, ← nat b⟩] }
    | .list [.atom "ensures", a, b, t] => return { sp with
        ensures := sp.ensures ++ [← term t], ensuresSpans := sp.ensuresSpans ++ [⟨← nat a, ← nat b⟩] }
    | x => .error s!"`{x.text}` is not a clause of a contract"

/-- `("l" TYPE ...)`: the function `l` of a loop, with the types of its parameters. -/
def loop : Sexp → Except String (String × List Ty)
  | .list (l :: ts) => return (← name l, ← ts.mapM ty)
  | x => .error s!"`{x.text}` is not a loop"

/-- `("l" TERM ...)`: the invariants of the loop `l`. -/
def invariants : Sexp → Except String (String × List Src.Term)
  | .list (l :: ts) => return (← name l, ← ts.mapM term)
  | x => .error s!"`{x.text}` is not the invariants of a loop"

/-- `(info FIELD ...)`: what the frontend knows about an item (`INFO`). -/
def info : Sexp → Except String Src.ItemInfo
  | .list (.atom "info" :: fields) => fields.foldlM (init := {}) fun i f => match f with
    | .list (.atom "params" :: ts) => return { i with params := ← ts.mapM ty }
    | .list [.atom "result", r] => return { i with result := some (← ty r) }
    | .list (.atom "joins" :: ks) => return { i with joins := ← ks.mapM name }
    | .list (.atom "loops" :: ls) => return { i with loops := ← ls.mapM loop }
    | .list (.atom "invariants" :: ls) => return { i with invariants := ← ls.mapM invariants }
    | .list (.atom "bareLoops" :: ns) => return { i with bareLoops := ← ns.mapM nat }
    | x => .error s!"`{x.text}` is not a field of `info`"
  | x => .error s!"`{x.text}` is not the information about an item"

/-- The contract and the information that follow the expression of a declaration. -/
def extras : List Sexp → Except SrcError (Option Src.Spec × Src.ItemInfo)
  | [] => return (none, {})
  | [i@(.list (.atom "info" :: _))] => return (none, ← noPos (info i))
  | [.list (.atom "contract" :: r :: cs), i] => return (some (← noPos (contract r cs)), ← noPos (info i))
  | sp => return (← spec sp, {})

/-- A top-level item, with the positions of its expression. -/
def item (x : Sexp) : Except SrcError (Src.Item × Loc) := do
  match x with
  | .list (.atom "let" :: f :: e :: more) =>
    let e ← noPos (expr e)
    let (sp, i) ← extras more
    return (.decl (.val (← noPos (name f)) e.expr) sp i, e.loc)
  | .list (.atom "letrec" :: f :: y :: e :: more) =>
    let e ← noPos (expr e)
    let (sp, i) ← extras more
    return (.decl (.recFn (← noPos (name f)) (← noPos (name y)) e.expr) sp i, e.loc)
  | .list (.atom "letand" :: f :: y :: e :: more) =>
    let e ← noPos (expr e)
    let (sp, i) ← extras more
    return (.decl (.recAnd (← noPos (name f)) (← noPos (name y)) e.expr) sp i, e.loc)
  | .list (.atom "expr" :: e :: more) =>
    let e ← noPos (expr e)
    let i ← match more with
      | [] => pure {}
      | [i] => noPos (info i)
      | _ => .error { msg := s!"`{x.text}` is not a top-level item" }
    return (.expr e.expr i, e.loc)
  | _ => .error { msg := s!"`{x.text}` is not a top-level item" }

/-- The top-level items of the program `s`. The item `(types ...)` isn't one. Only a parse
    error in a contract has a position (`spec`). -/
def items (s : String) : Except SrcError (List (Src.Item × Loc)) := do
  match ← noPos (parse s) with
  | .list (.atom "program" :: xs) =>
    (xs.filter fun | .list (.atom "types" :: _) => false | _ => true).mapM item
  | x => .error { msg := s!"`{x.text}` is not a program" }

end Sexp

end Diva
