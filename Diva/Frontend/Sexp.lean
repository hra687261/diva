import Diva.Frontend.Parser
import Diva.Frontend.Resolve

/-!
# Programs as S-expressions (trusted)

Reads the S-expressions that the OCaml and Rust frontends print into top-level items with
their positions, as DIVA's parser does (`Reader`). The format is in `doc/sexp.md`.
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
  | .atom "band" => .ok .band | .atom "bor" => .ok .bor | .atom "bxor" => .ok .bxor
  | .atom "shl" => .ok .shl | .atom "shr" => .ok .shr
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
  -- `(record E ...)`: one expression per field
  | "record", es =>
    let es ← es.mapM expr
    return node (.record (es.map (·.expr))) es
  | "field", [i, e] =>
    let e ← expr e
    return node (.field e.expr (← nat i)) [e]
  | "setField", [i, e, v] =>
    let e ← expr e
    let v ← expr v
    return node (.setField e.expr (← nat i) v.expr) [e, v]
  | "overflow", [bits, e] => return overflow span { bits := ← nat bits } (← expr e)
  | "overflow", [bits, .atom "unsigned", e] =>
    return overflow span { bits := ← nat bits, signed := false } (← expr e)
  | _, _ => .error s!"`{x.text}` is not an expression"

/-- The error of `x`, without a position. -/
def noPos (x : Except String α) : Except SrcError α := x.mapError fun msg => { msg }

/-- The contract of a declaration, if it has one. Its bytes are those of its file, which
    starts at the given byte in a program of several files. `params` and `result` are the
    types of the parameters and of the result, to read the fields of records (`r.x`). -/
def spec (params : List SpecTy) (result : SpecTy) : List Sexp → Except SrcError (Option Src.Spec)
  | [] => .ok none
  -- the frontend puts spaces before the contract in `s`, so its bytes are those of its file
  | [.str s] => (parseSpec s params result).map some
  | [.str s, start] => do
    let start ← noPos (nat start)
    -- the bytes of the contract are in its file, which starts at the byte `start`
    let sp ← (spec params result [.str s]).mapError fun e => { e with pos := e.pos.map (start + ·) }
    let shift (sp : Span) : Span := ⟨start + sp.start, start + sp.stop⟩
    let shiftAll (cs : List (Clause String)) := cs.map fun c => { c with span := c.span.map shift }
    return sp.map fun sp =>
      { sp with requires := shiftAll sp.requires, ensures := shiftAll sp.ensures }
  | xs => .error { msg := s!"`{(Sexp.list xs).text}` is not a contract" }

/-- A type, as the frontend writes it (`Ty`). -/
partial def ty : Sexp → Except String Src.Ty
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
  -- `%n` is the constructor of the tuples of `n` components, as in the code (`tuple_ctor`)
  -- a record type with its name and its named fields: `(record "point" ("x" T) ("y" T))`
  | .list (.atom "record" :: .str _ :: fs) => return .record (← fs.mapM fieldTy)
  | .list (.atom "record" :: ts) => return .record (← ts.mapM ty)
  | .list (.atom "variant" :: cs) => return .variant (← cs.mapM ctor)
  | x => .error s!"`{x.text}` is not a type"
where
  fieldTy : Sexp → Except String Src.Ty
    | .list [.str _, t] => ty t
    | x => .error s!"`{x.text}` is not a field with its type"
  ctor : Sexp → Except String (String × Option Src.Ty)
    | .list [c] => return (← name c, none)
    | .list [c, t] => return (← name c, some (← ty t))
    | x => .error s!"`{x.text}` is not a constructor with its type"

/-- The type `x` (`TYPE`), as a contract needs it to read fields (`SpecTy`): a record type
    with its name and its named fields, or another type. -/
partial def specTy : Sexp → SpecTy
  | .list (.atom "record" :: .str n :: fs) => .record n (fs.filterMap fun
    | .list [.str a, t] => some (a, specTy t)
    | _ => none)
  | _ => .other

/-- The types of the parameters and of the result in the information `i` (`INFO`), as a
    contract needs them (`specTy`). -/
def specTypes : Option Sexp → List SpecTy × SpecTy
  | some (.list (.atom "info" :: fields)) => fields.foldl (init := ([], .other)) fun (ps, r) f =>
    match f with
    | .list (.atom "params" :: ts) => (ts.map specTy, r)
    | .list [.atom "result", t] => (ps, specTy t)
    | _ => (ps, r)
  | _ => ([], .other)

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

/-- A term of a contract, as the Rust and Go frontends write it (`TERM`). -/
partial def term : Sexp → Except String Src.Term
  | .list [.atom "int", n] => return .int (← int n)
  | .list [.atom "bool", .atom "true"] => return .bool true
  | .list [.atom "bool", .atom "false"] => return .bool false
  | .list [.atom "var", x] => return .var (← name x)
  | .list [.atom "binop", o, a, b] => return .binop (← binOp o) (← term a) (← term b)
  | .list [.atom "and", a, b] => return .and (← term a) (← term b)
  | .list [.atom "or", a, b] => return .or (← term a) (← term b)
  | .list [.atom "not", a] => return .not (← term a)
  | .list [.atom "field", i, t] => return .field (← term t) (← nat i)
  | x => .error s!"`{x.text}` is not a term"

/-- The contract `(contract "r" CLAUSE ...)`, whose result is named `r`. -/
def contract (r : Sexp) (clauses : List Sexp) : Except String Src.Spec := do
  clauses.foldlM (init := { result := ← name r }) fun sp c => match c with
    | .list [.atom "requires", a, b, t] => return { sp with
        requires := sp.requires ++ [{ term := ← term t, span := some ⟨← nat a, ← nat b⟩ }] }
    | .list [.atom "ensures", a, b, t] => return { sp with
        ensures := sp.ensures ++ [{ term := ← term t, span := some ⟨← nat a, ← nat b⟩ }] }
    | x => .error s!"`{x.text}` is not a clause of a contract"

/-- `("l" TYPE ...)`: the function `l` of a loop, with the types of its parameters. -/
def loop : Sexp → Except String (String × List Src.Ty)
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

/-- The contract and the information that follow the expression of a declaration. The
    information (`INFO`) is last, if there is one. -/
def extras (xs : List Sexp) : Except SrcError (Option Src.Spec × Src.ItemInfo) := do
  let (sp, raw) := match xs.getLast? with
    | some i@(.list (.atom "info" :: _)) => (xs.dropLast, some i)
    | _ => (xs, none)
  let i ← match raw with
    | some r => noPos (info r)
    | none => pure {}
  match sp with
  | [.list (.atom "contract" :: r :: cs)] => return (some (← noPos (contract r cs)), i)
  | sp =>
    let (params, result) := specTypes raw
    return (← spec params result sp, i)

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
