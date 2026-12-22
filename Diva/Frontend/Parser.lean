import ParseIt
import Diva.Frontend.Desugar
import Diva.Frontend.Overflow

open Std
open ParseIt ParseIt.Char

/-!
# The parser of DIVA programs (trusted)

Reads the source text into its top-level items (`Src.Item`), with their positions. An
item is a declaration (`let f = e`, `let rec f x = e`, with its contract) or a top-level
expression (`;; e`).
-/

namespace Diva

abbrev P (α : Type) := Parser (Error.Basic CharIterator) CharIterator Char α

instance : Inhabited (P α) := ⟨throwUnexpected⟩

/-! ### Lexical building blocks -/

/-- A character that may appear at the start of an identifier. -/
def idStart : P Char := tokenFilter (fun c => c.isAlpha || c == '_')

/-- A character that may appear after the first character of an identifier. -/
def idCont : P Char := tokenFilter (fun c =>
  c.isAlphanum || c == '_' || c == '\'')

/-- A comment `(* ... *)`. Unlike OCaml, comments don't nest. A comment that starts
    with `(*@` is a contract (Gospel), so it isn't skipped: see `specComment`. -/
def comment : P Unit :=
  ParseIt.Char.string "(*" *> notFollowedBy (ParseIt.Char.string "@") *> dropUntil (ParseIt.Char.string "*)") anyToken *> pure ()

/-- Skip zero or more whitespace characters and comments. -/
def whitespace : P Unit := dropMany ((ASCII.whitespace *> pure ()) <|> comment) *> pure ()

/-- Run `p`, then skip trailing whitespace. -/
def lexeme (p : P α) : P α := p <* whitespace

/-- A raw identifier `[A-Za-z_][A-Za-z0-9_']*` (keyword or not). -/
def rawIdent : P String := do
  let c ← idStart
  let cs ← takeMany idCont
  return String.ofList (c :: cs.toList)

/-- Reserved words that may not be used as identifiers. -/
def keywords : List String :=
  ["let", "in", "fun", "if", "then", "else", "true", "false", "rec", "and",
   "match", "with", "mod", "land", "lor", "lxor", "lsl", "asr", "not", "assert", "_",
   "for", "to", "do", "done", "while", "raise", "try"]

/-- A symbolic token such as `"+"` or `"->"`. -/
def symbol (s : String) : P Unit := lexeme (ParseIt.Char.string s *> pure ())

/-- A reserved keyword, matched as a whole identifier
    (can't be a prefix of another identifier). -/
def keyword (s : String) : P Unit := lexeme do
  let id ← rawIdent
  if id == s then pure () else throwUnexpected

/-- Read the next operator and return its node builder and its left and right
    binding powers. -/
def opbp: P ((Src.Expr → Src.Expr → Src.Expr) × Nat × Nat) :=
  (symbol "::"   *> pure (.cons, (0, 0)))       <|>
  (symbol "+"    *> pure (.binop .add, (1, 2))) <|>
  (symbol "-"    *> pure (.binop .sub, (1, 2))) <|>
  (symbol "*"    *> pure (.binop .mul, (3, 4))) <|>
  (symbol "/"    *> pure (.binop .div, (3, 4))) <|>
  (keyword "mod" *> pure (.binop .mod, (3, 4))) <|>
  (keyword "land" *> pure (.binop .band, (3, 4))) <|>
  (keyword "lor" *> pure (.binop .bor, (3, 4))) <|>
  (keyword "lxor" *> pure (.binop .bxor, (3, 4))) <|>
  -- as in OCaml, shifts bind tighter, to the right
  (keyword "lsl" *> pure (.binop .shl, (6, 5))) <|>
  (keyword "asr" *> pure (.binop .shr, (6, 5)))

/-- A variable: a non-keyword identifier that is not capitalised. -/
def identTok : P String := lexeme do
  let id ← rawIdent
  if keywords.contains id || id.front.isUpper then throwUnexpected else pure id

/-- An exception constructor: a capitalised identifier, such as `Not_found`. -/
def ctorTok : P String := lexeme do
  let id ← rawIdent
  if id.front.isUpper then pure id else throwUnexpected

/-- bound variable names: an identifier or the wildcard `_`. -/
def binderTok : P String := identTok <|> (keyword "_" *> pure "_")

/-- A natural number literal, such as the index of a field. -/
def natTok : P Nat := lexeme ASCII.parseNat

/-- A natural number literal, as an integer. -/
def intTok : P Int := Int.ofNat <$> natTok

/-- The pattern of a `try` handler: `E x` / `E` (an exception constructor), or `k` / `_`
    (any exception). -/
inductive Handler where
  | ctor : String → String → Handler
  | any : String → Handler

/-- `try e with p1 -> h1 | ... | pn -> hn` catches the exception as `%exn` (a name
    users cannot write), then tries the handlers in order.
    An exception no handler matches is raised again. -/
def tryWith (e : Src.Expr) (arms : List (Handler × Src.Expr)) : Src.Expr :=
  .tryw e "%exn" (go arms)
where
  go : List (Handler × Src.Expr) → Src.Expr
    | [] => .raise (.var "%exn")
    | (.ctor c x, h) :: rest => .ctorCase (.var "%exn") c x h (go rest)
    | (.any k, h) :: _ => .letin k (.var "%exn") h

/-- The positions of `try e with ...` (`tryWith`), whose span is `sp`. `el` and the
    `Loc`s of `arms` are the positions of `e` and of the handlers. -/
def tryWithLoc (sp : Span) (el : Loc) (arms : List (Handler × Loc)) : Loc :=
  .node sp [el, go arms]
where
  go : List (Handler × Loc) → Loc
    | [] => .node sp [.leaf sp]
    | (.ctor _ _, h) :: rest => .node sp [.leaf sp, h, go rest]
    | (.any _, h) :: _ => .node sp [.leaf sp, h]

/-- The positions of `lams xs b` (`fun x1 -> ... -> b`): one node per `fun`, with the
    span `sp`, around the positions `bl` of `b`. -/
def lamsLoc (sp : Span) : List String → Loc → Loc
  | [], bl => bl
  | _ :: xs, bl => .node sp [lamsLoc sp xs bl]

/-- `let rec ... and ... in e2` as a chain: `letand` for each function, `letrec` for the
    last one. `sp` is the span of the whole expression. -/
def groupChain (sp : Span) (e2 : Src.LExpr) :
    List (String × String × Src.Expr × Loc) → Src.LExpr
  | [] => e2
  | [(g, y, c, cl)] => ⟨.letrec g y c e2.expr, .node sp [cl, e2.loc]⟩
  | (g, y, c, cl) :: rest =>
    let r := groupChain sp e2 rest
    ⟨.letand g y c r.expr, .node sp [cl, r.loc]⟩

/-- The current position, in bytes from the start of the source. -/
def pos : P Nat := do return (← getPos).byteIdx

/-- The span from the byte `s` to the current position. -/
def spanFrom (s : Nat) : P Span := do return ⟨s, ← pos⟩

/-! ### Expression grammar

Each rule gives the expression and its positions (`Src.LExpr`). The children of a `Loc`
node follow the fields of the constructor (see `Loc.lean`). -/

mutual

/-- `e1; e2` is `let _ = e1 in e2`. -/
partial def seqExpr : P Src.LExpr := do
  let s ← pos
  let e ← expr
  (do
    symbol ";"
    let r ← seqExpr
    return ⟨.letin "_" e.expr r.expr, .node (← spanFrom s) [e.loc, r.loc]⟩) <|> pure e

/-- A full expression, try to parse all constructors one after the other. -/
partial def expr : P Src.LExpr :=
  letinxpr <|> funExpr <|> itexpr <|> matchExpr <|> forExpr <|> whileExpr <|> tryExpr
    <|> assignExpr

/-- `let [rec] f x y = e`, shared by `let ... in` and top-level declarations. With the
    positions of the expression bound to `f` (`fun x y -> e` for `let f x y = e`). -/
partial def binding : P (Src.Binding × Loc) := do
  let s ← pos
  keyword "let"
  let isRec := (← option? (keyword "rec")).isSome
  let f ← binderTok
  let ps := (← takeMany binderTok).toList
  symbol "="
  let rhs ← seqExpr
  let sp ← spanFrom s
  match isRec, ps, rhs.expr with
  | false, _, _ => return (.val f (lams ps rhs.expr), lamsLoc sp ps rhs.loc)
  | true, x :: ps, _ => return (.recFn f x (lams ps rhs.expr), lamsLoc sp ps rhs.loc)
  | true, [], .lam x rhs' => return (.recFn f x rhs', rhs.loc.kid 0)
  | true, [], _ => throwUnexpected -- `let rec` must define a function

/-- `and g y z = e`, a function after the first one in `let rec ... and ...`: its name, its
    first parameter, and its body after that parameter, with the positions of the body. -/
partial def andFn : P (String × String × Src.Expr × Loc) := do
  let s ← pos
  keyword "and"
  let f ← binderTok
  let ps := (← takeMany binderTok).toList
  symbol "="
  let rhs ← seqExpr
  let sp ← spanFrom s
  match ps, rhs.expr with
  | x :: ps, _ => return (f, x, lams ps rhs.expr, lamsLoc sp ps rhs.loc)
  | [], .lam x rhs' => return (f, x, rhs', rhs.loc.kid 0)
  | [], _ => throwUnexpected -- the function must have a parameter

/-- `let x = e1 in e2`, or `let rec f x = e1 and g y = e2 ... in e3`. The functions of a
    `let rec ... and ...` are mutually recursive: they make a chain of `letand` that ends with a
    `letrec` (`Expr.group`). -/
partial def letinxpr : P Src.LExpr := do
  let s ← pos
  let (b, bl) ← binding
  let more ← if b matches .recFn .. then do pure (← takeMany andFn).toList else pure []
  keyword "in"
  let e2 ← seqExpr
  let sp ← spanFrom s
  match b with
  | .recFn f x a =>
    return groupChain sp e2 ((f, x, a, bl) :: more)
  | _ => return ⟨b.bind e2.expr, .node sp [bl, e2.loc]⟩

/-- `fun x y -> e` -/
partial def funExpr : P Src.LExpr := do
  let s ← pos
  keyword "fun"
  let xs ← takeMany1 binderTok
  symbol "->"
  let body ← seqExpr
  return ⟨lams xs.toList body.expr, lamsLoc (← spanFrom s) xs.toList body.loc⟩

/-- `if c then t else e`. Without `else`, `e` is `()`. -/
partial def itexpr : P Src.LExpr := do
  let s ← pos
  keyword "if"
  let c ← expr
  keyword "then"
  let t ← expr
  let e ← (keyword "else" *> expr) <|> (do return ⟨.unit, .leaf (← spanFrom s)⟩)
  return ⟨.ite c.expr t.expr e.expr, .node (← spanFrom s) [c.loc, t.loc, e.loc]⟩

/-- `match s with [] -> n | x :: xs -> c` -/
partial def matchExpr : P Src.LExpr := do
  let p ← pos
  keyword "match"
  let s ← seqExpr
  keyword "with"
  symbol "["; symbol "]"; symbol "->"
  let n ← seqExpr
  symbol "|"
  let x ← binderTok
  symbol "::"
  let xs ← binderTok
  symbol "->"
  let c ← seqExpr
  return ⟨.matchList s.expr n.expr x xs c.expr, .node (← spanFrom p) [s.loc, n.loc, c.loc]⟩

/-- `try e with p -> h | ...`, see `tryWith`. -/
partial def tryExpr : P Src.LExpr := do
  let s ← pos
  keyword "try"
  let e ← seqExpr
  keyword "with"
  let _ ← option? (symbol "|")
  let arms := (← sepBy1 (symbol "|") handler).toList
  return ⟨tryWith e.expr (arms.map fun (p, h) => (p, h.expr)),
    tryWithLoc (← spanFrom s) e.loc (arms.map fun (p, h) => (p, h.loc))⟩

/-- One handler `p -> h` of a `try`. -/
partial def handler : P (Handler × Src.LExpr) := do
  let p ← (do let c ← ctorTok; let x ← binderTok <|> pure "_"; return Handler.ctor c x)
    <|> (Handler.any <$> binderTok)
  symbol "->"
  let h ← seqExpr
  return (p, h)

-- The loops below desugar to a recursive function named `%for` / `%while`. Names
-- starting with `%` can't be written in a program, so they capture nothing.
/-- `for i = a to b do e done` is
    `let %lo = a in let %hi = b in
     let rec %for i = if i <= %hi then (e; %for (i + 1)) else () in %for %lo`.
    The bounds are evaluated once, before the loop, as in OCaml. The code that this
    adds has the span of the whole loop. -/
partial def forExpr : P Src.LExpr := do
  let s ← pos
  keyword "for"
  let i ← binderTok
  symbol "="
  let a ← expr
  keyword "to"
  let b ← expr
  keyword "do"
  let e ← seqExpr
  keyword "done"
  let next := Expr.app (.var "%for") (.binop .add (.var i) (.int 1))
  let loop := Expr.letrec "%for" i
    (.ite (.binop .le (.var i) (.var "%hi")) (.letin "_" e.expr next) .unit)
    (.app (.var "%for") (.var "%lo"))
  let sp ← spanFrom s
  let g := Loc.leaf sp
  let loopLoc := Loc.node sp [.node sp [g, .node sp [e.loc, g], g], g]
  return ⟨.letin "%lo" a.expr (.letin "%hi" b.expr loop),
    .node sp [a.loc, .node sp [b.loc, loopLoc]]⟩

/-- `while c do e done` is
    `let rec %while _ = if c then (e; %while ()) else () in %while ()`. -/
partial def whileExpr : P Src.LExpr := do
  let s ← pos
  keyword "while"
  let c ← expr
  keyword "do"
  let e ← seqExpr
  keyword "done"
  let next := Expr.app (.var "%while") .unit
  let sp ← spanFrom s
  let g := Loc.leaf sp
  return ⟨.letrec "%while" "_" (.ite c.expr (.letin "_" e.expr next) .unit) next,
    .node sp [.node sp [c.loc, .node sp [e.loc, g], g], g]⟩

/-- `a.(i) <- v`, `r := v`, or any other `orExpr`. -/
partial def assignExpr : P Src.LExpr := do
  let s ← pos
  let lhs ← orExpr
  let assignRef := do
    symbol ":="
    let v ← expr
    return ⟨Expr.assign lhs.expr v.expr, .node (← spanFrom s) [lhs.loc, v.loc]⟩
  match lhs.expr with
  | .get a i =>
    (do
      symbol "<-"
      let v ← expr
      return ⟨.set a i v.expr, .node (← spanFrom s) [lhs.loc.kid 0, lhs.loc.kid 1, v.loc]⟩)
    <|> assignRef <|> pure lhs
  | _ => assignRef <|> pure lhs

/-- `a || b` is `if a then true else b`. -/
partial def orExpr : P Src.LExpr := do
  let s ← pos
  let a ← andExpr
  (do
    symbol "||"
    let b ← orExpr
    let sp ← spanFrom s
    return ⟨.ite a.expr (.bool true) b.expr, .node sp [a.loc, .leaf sp, b.loc]⟩) <|> pure a

/-- `a && b` is `if a then b else false`. -/
partial def andExpr : P Src.LExpr := do
  let s ← pos
  let a ← cmpExpr
  (do
    symbol "&&"
    let b ← andExpr
    let sp ← spanFrom s
    return ⟨.ite a.expr b.expr (.bool false), .node sp [a.loc, b.loc, .leaf sp]⟩) <|> pure a

/-- `e sym r`, for the comparison `op`. `e` starts at the byte `s`. -/
partial def cmpOp (s : Nat) (sym: String) (op: BinOp) (e: Src.LExpr) : P Src.LExpr := do
  symbol sym
  let r ← pratt 0
  return ⟨.binop op e.expr r.expr, .node (← spanFrom s) [e.loc, r.loc]⟩

/-- Comparisons (non-associative). -/
partial def cmpExpr : P Src.LExpr := do
  let s ← pos
  let e ← pratt 0
  (cmpOp s "=" .eq e) <|>
  (cmpOp s "<>" .ne e) <|>
  (cmpOp s "<=" .le e) <|>
  (notFollowedBy (symbol "<-") *> cmpOp s "<" .lt e) <|>
  (cmpOp s ">=" .ge e) <|>
  (cmpOp s ">" .gt e) <|>
  pure e

partial def pratt (lastBp: Nat) : P Src.LExpr := do
  let s ← pos
  let lhs ← unary
  prattLoop s lhs lastBp

/-- The operators after `lhs`, which starts at the byte `s`. -/
partial def prattLoop (s : Nat) (lhs: Src.LExpr) (lastBp: Nat) : P Src.LExpr := (
    do
      let (builder, lbp, rbp) ← opbp
      -- compare with the binding power of the last op (default 0) only bind
      -- to current one if its >= lastBp
      if lbp < lastBp then
        throwUnexpected
      else
        let rhs ← pratt rbp
        let e : Src.LExpr := ⟨builder lhs.expr rhs.expr, .node (← spanFrom s) [lhs.loc, rhs.loc]⟩
        prattLoop s e lastBp
  ) <|> pure lhs

/-- `-e` (`0 - e`), `not e`, `assert e`, `Array.make n v`, `Array.length a`, and
    `ref v`, `incr r` / `decr r` (`r := !r ± 1`), `E v` and `raise e`. -/
partial def unary : P Src.LExpr := do
  let s ← pos
  -- `e` with the positions `.node span ks`, where `span` ends here
  let mk (e : Src.Expr) (ks : Span → List Loc) : P Src.LExpr := do
    let sp ← spanFrom s
    return ⟨e, .node sp (ks sp)⟩
  (do
    let c ← ctorTok
    let v ← postfixExpr
    mk (.ctor c v.expr) fun _ => [v.loc]) <|>
  (do
    keyword "raise"
    let e ← unary
    mk (.raise e.expr) fun _ => [e.loc]) <|>
  (do
    keyword "ref"
    let v ← postfixExpr
    mk (.ref 0 v.expr) fun _ => [v.loc]) <|>
  (do
    keyword "incr"
    let r ← postfixExpr
    mk (.assign r.expr (.binop .add (.deref r.expr) (.int 1)))
      fun sp => [r.loc, .node sp [.node sp [r.loc], .leaf sp]]) <|>
  (do
    keyword "decr"
    let r ← postfixExpr
    mk (.assign r.expr (.binop .sub (.deref r.expr) (.int 1)))
      fun sp => [r.loc, .node sp [.node sp [r.loc], .leaf sp]]) <|>
  (do
    keyword "Array"; symbol "."; keyword "make"
    let n ← postfixExpr
    let v ← postfixExpr
    mk (.alloc 0 n.expr v.expr) fun _ => [n.loc, v.loc]) <|>
  (do
    keyword "Array"; symbol "."; keyword "length"
    let a ← postfixExpr
    mk (.len a.expr) fun _ => [a.loc]) <|>
  (do
    keyword "List"; symbol "."; keyword "length"
    let a ← postfixExpr
    mk (.listLen a.expr) fun _ => [a.loc]) <|>
  (do
    symbol "-"
    let e ← unary
    mk (.binop .sub (.int 0) e.expr) fun sp => [.leaf sp, e.loc]) <|>
  (do
    keyword "not"
    let e ← unary
    mk (.ite e.expr (.bool false) (.bool true)) fun sp => [e.loc, .leaf sp, .leaf sp]) <|>
  (do
    keyword "assert"
    let e ← unary
    mk (.assert e.expr) fun _ => [e.loc]) <|>
  appExpr

/-- Left-associative application `e e e ...`. -/
partial def appExpr : P Src.LExpr := do
  let s ← pos
  let f ← postfixExpr
  appRest s f

/-- The arguments after `f`, which starts at the byte `s`. -/
partial def appRest (s : Nat) (f : Src.LExpr) : P Src.LExpr :=
  (do
    let a ← postfixExpr
    appRest s ⟨.app f.expr a.expr, .node (← spanFrom s) [f.loc, a.loc]⟩) <|>
  pure f

/-- An atom followed by array reads `a.(i).(j)` and field reads `r.0.1`. -/
partial def postfixExpr : P Src.LExpr := do
  let s ← pos
  let a ← atom
  getRest s a

/-- The array reads after `a` and the field reads, which starts at the byte `s`. -/
partial def getRest (s : Nat) (a : Src.LExpr) : P Src.LExpr :=
  (do
    symbol "."; symbol "("
    let i ← seqExpr
    symbol ")"
    getRest s ⟨.get a.expr i.expr, .node (← spanFrom s) [a.loc, i.loc]⟩) <|>
  (do
    symbol "."
    let i ← natTok
    getRest s ⟨.field a.expr i, .node (← spanFrom s) [a.loc]⟩) <|>
  pure a

/-- Atoms: parenthesised expr, `()`, list literal, record literal, `{r with i = v}`,
    integer, boolean literal, variable, `!r`, or an exception without argument `E`
    (carrying `()`). -/
partial def atom : P Src.LExpr := do
  let s ← pos
  let leaf (e : Src.Expr) : P Src.LExpr := do return ⟨e, .leaf (← spanFrom s)⟩
  parenExpr
    <|> (do symbol "!"; let r ← atom; return ⟨.deref r.expr, .node (← spanFrom s) [r.loc]⟩)
    <|> (do symbol "("; symbol ")"; leaf .unit)
    <|> listLit
    <|> recordLit
    <|> setFieldExpr
    <|> (do leaf (.int (← intTok)))
    <|> boolLit
    <|> (do leaf (.var (← identTok)))
    <|> (do let c ← ctorTok; leaf (.ctor c .unit))

/-- `[a; b; c]` is `a :: b :: c :: []`. Each `::` has the span of the whole list. -/
partial def listLit : P Src.LExpr := do
  let s ← pos
  symbol "["
  let es ← sepEndBy (symbol ";") expr
  symbol "]"
  let sp ← spanFrom s
  return es.foldr (fun a r => ⟨.cons a.expr r.expr, .node sp [a.loc, r.loc]⟩)
    ⟨.nil, .leaf sp⟩

/-- `{a; b}`: the record with the fields `a` and `b`. -/
partial def recordLit : P Src.LExpr := do
  let s ← pos
  symbol "{"
  let es ← sepEndBy (symbol ";") expr
  symbol "}"
  let sp ← spanFrom s
  return ⟨.record (es.map (·.expr)).toList, .node sp (es.map (·.loc)).toList⟩

/-- `{r with i = v}`: the record `r`, with the field `i` replaced by `v`. -/
partial def setFieldExpr : P Src.LExpr := do
  let s ← pos
  symbol "{"
  let r ← expr
  keyword "with"
  let i ← natTok
  symbol "="
  let v ← expr
  symbol "}"
  return ⟨.setField r.expr i v.expr, .node (← spanFrom s) [r.loc, v.loc]⟩

/-- `( e )` -/
partial def parenExpr : P Src.LExpr := do
  symbol "("
  let e ← seqExpr
  symbol ")"
  return e

/-- `true` / `false` -/
partial def boolLit : P Src.LExpr := do
  let s ← pos
  let b ← (keyword "true" *> pure true) <|> (keyword "false" *> pure false)
  return ⟨.bool b, .leaf (← spanFrom s)⟩

end

/-! ### Contracts (Gospel)

A contract follows a top-level function, in a comment that starts with `(*@`:
```
let rec sum n = if n <= 0 then 0 else n + sum (n - 1)
(*@ r = sum n
    requires n >= 0
    ensures r >= 0 *)
```
-/

/-- A term of a contract as it is written, before the names of fields become their
    indices (`SpecTerm.resolve`). `t.x` has the byte of its `.`, for the error if `t` has
    no field `x`. -/
inductive SpecTerm where
  | int (n : Int)
  | bool (b : Bool)
  | var (x : String)
  | binop (op : BinOp) (a b : SpecTerm)
  | and (a b : SpecTerm)
  | or (a b : SpecTerm)
  | not (a : SpecTerm)
  | length (a : SpecTerm)
  | field (t : SpecTerm) (x : String) (pos : Nat)
  | old (a : SpecTerm)
  deriving Inhabited, Repr, BEq
-- TODO: this AST and others should be reworked with a proper generic
-- application case with arity and types (potentially type variables)

/-- A name in a contract. `requires` and `ensures` start a clause, so they aren't
    names. -/
def specIdent : P String := do
  let x ← identTok
  if x == "requires" || x == "ensures" then throwUnexpected else pure x

mutual

/-- `a || b` (also written `a \/ b`), or `a && b`. -/
partial def term : P SpecTerm := do
  let a ← andTerm
  (do (symbol "||" <|> symbol "\\/"); let b ← term; return .or a b) <|> pure a

/-- `a && b` (also written `a /\ b`), or a comparison. -/
partial def andTerm : P SpecTerm := do
  let a ← cmpTerm
  (do (symbol "&&" <|> symbol "/\\"); let b ← andTerm; return .and a b) <|> pure a

/-- `a op b` for a comparison `op`, or `a`. -/
partial def cmpTerm : P SpecTerm := do
  let a ← sumTerm
  let op ← option? ((symbol "=" *> pure BinOp.eq) <|> (symbol "<>" *> pure .ne) <|>
    (symbol "<=" *> pure .le) <|> (symbol "<" *> pure .lt) <|>
    (symbol ">=" *> pure .ge) <|> (symbol ">" *> pure .gt))
  match op with
  | some op => return .binop op a (← sumTerm)
  | none => return a

/-- `a + b - c ...`, left-associative. -/
partial def sumTerm : P SpecTerm := do
  sumRest (← mulTerm)

partial def sumRest (a : SpecTerm) : P SpecTerm :=
  (do symbol "+"; let b ← mulTerm; sumRest (.binop .add a b)) <|>
  (do symbol "-"; let b ← mulTerm; sumRest (.binop .sub a b)) <|>
  pure a

/-- `a * b * c ...`, left-associative. -/
partial def mulTerm : P SpecTerm := do
  mulRest (← atomTerm)

/-- The `*` of the `*)` that ends the contract isn't a product. -/
partial def mulRest (a : SpecTerm) : P SpecTerm :=
  (do notFollowedBy (symbol "*)"); symbol "*"; let b ← atomTerm; mulRest (.binop .mul a b))
  <|> pure a

/-- An integer, `true`, `false`, `not t`, `length t` (also written `List.length t`),
    `old t`, a name with its fields (`r.x.y`), `( t )`, or `-t` (`0 - t`). -/
partial def atomTerm : P SpecTerm :=
  (SpecTerm.int <$> intTok) <|>
  (keyword "true" *> pure (SpecTerm.bool true)) <|>
  (keyword "false" *> pure (SpecTerm.bool false)) <|>
  (do keyword "not"; return .not (← atomTerm)) <|>
  (do (symbol "List.length" <|> keyword "length"); return .length (← atomTerm)) <|>
  (do keyword "old"; return .old (← atomTerm)) <|>
  (do fieldsOf (.var (← specIdent))) <|>
  (do symbol "("; let t ← term; symbol ")"; return t) <|>
  (do symbol "-"; let t ← atomTerm; return .binop .sub (.int 0) t)

/-- `t`, then its fields `.x.y`. -/
partial def fieldsOf (t : SpecTerm) : P SpecTerm :=
  (do let p ← pos
      symbol "."
      let x ← specIdent
      fieldsOf (.field t x p)) <|>
  pure t

end

/-- A type, as a contract needs it to read fields: a record type, with its name and its
    fields in order, each with its name and its type, or another type. -/
inductive SpecTy where
  | other
  | record (name : String) (fields : List (String × SpecTy))
  deriving Inhabited

/-- `t` as it is written, for messages. Only a name and its fields (`r.x.y`) have
    fields, so only they are printed in full. -/
def SpecTerm.text : SpecTerm → String
  | .var x => x
  | .field t x _ => s!"{t.text}.{x}"
  | _ => "this term"

/-- `t`, with each field name replaced by its index in its record, and the type of `t`.
    `types x` is the type of the name `x`. `r.z` is an error if `r` has no field `z`: the
    error gives the byte of the `.`. -/
def SpecTerm.resolveTy (types : String → SpecTy) : SpecTerm → Except (Nat × SrcError.Kind) (Src.Term × SpecTy)
  | .int n => pure (.int n, .other)
  | .bool b => pure (.bool b, .other)
  | .var x => pure (.var x, types x)
  | .binop op a b => return (.binop op (← a.resolveTy types).1 (← b.resolveTy types).1, .other)
  | .and a b => return (.and (← a.resolveTy types).1 (← b.resolveTy types).1, .other)
  | .or a b => return (.or (← a.resolveTy types).1 (← b.resolveTy types).1, .other)
  | .not a => return (.not (← a.resolveTy types).1, .other)
  | .length a => return (.length (← a.resolveTy types).1, .other)
  | .old a => return (.old (← a.resolveTy types).1, (← a.resolveTy types).2)
  | .field t x p => do
    let (t', ty) ← t.resolveTy types
    let .record n fs := ty | throw (p, .notRecord t.text x)
    let some i := fs.findIdx? (·.1 == x) | throw (p, .noField n x)
    return (.field t' i, ((fs[i]?).map (·.2)).getD .other)

/-- `t`, with each field name replaced by its index in its record (`resolveTy`). -/
def SpecTerm.resolve (types : String → SpecTy) (t : SpecTerm) : Except (Nat × SrcError.Kind) Src.Term :=
  (·.1) <$> t.resolveTy types

/-- The header `r = f x` of a contract: the names of the result, the function and the
    parameters. -/
def specHeader : P (String × String × List String) := do
  let r ← specIdent
  symbol "="
  let f ← specIdent
  let xs ← takeMany specIdent
  return (r, f, xs.toList)

/-- A clause `requires t` or `ensures t`, as it is written, with the span of the clause. -/
structure RawClause where
  requires : Bool
  term : SpecTerm
  span : Span

/-- A clause `requires t` or `ensures t`, with the span of the clause. -/
def clause : P RawClause := do
  let s ← pos
  (do keyword "requires"; let term ← term; return { requires := true, term, span := ← spanFrom s }) <|>
  (do keyword "ensures"; let term ← term; return { requires := false, term, span := ← spanFrom s })

/-- The clauses of a contract, up to its `*)`. A clause that fails is an error where it
    fails, not at its start. -/
partial def clauses : P (List RawClause) :=
  (do symbol "*)"; return []) <|> (do let c ← clause; return c :: (← clauses))

/-- A contract as it is written, before its fields are resolved (`RawSpec.resolve`). -/
structure RawSpec where
  result : String
  name : Option String
  params : List String
  clauses : List RawClause

/-- A contract `(*@ r = f x requires ... ensures ... *)`. The header is optional. -/
def specComment : P RawSpec := do
  symbol "(*@"
  let header ← option? specHeader
  let clauses ← clauses
  let (result, name, params) := match header with
    | some (r, f, xs) => (r, some f, xs)
    | none => ("result", none, [])
  return { result, name, params, clauses }

/-- The contract `sp`, with its fields resolved (`SpecTerm.resolve`). `params` are the
    types of the parameters, in order, and `result` the type of the result. Without types,
    a field is an error. -/
def RawSpec.resolve (sp : RawSpec) (params : List SpecTy := []) (result : SpecTy := .other) :
    Except (Nat × SrcError.Kind) Src.Spec := do
  let types (x : String) : SpecTy :=
    if x == sp.result then result
    else ((sp.params.zip params).lookup x).getD .other
  let clause (c : RawClause) : Except (Nat × SrcError.Kind) (Clause String) := do
    return { term := ← c.term.resolve types, span := c.span }
  return { result := sp.result, name := sp.name, params := sp.params,
           requires := ← (sp.clauses.filter (·.requires)).mapM clause,
           ensures := ← (sp.clauses.filter (!·.requires)).mapM clause }

/-- A contract in DIVA's language, where values have no types: a field (`r.x`) is a parse
    error. -/
def specNoTypes : P Src.Spec := do
  match (← specComment).resolve with
  | .ok sp => pure sp
  | .error _ => throwUnexpected

/-- A declaration, with the contract after it, and the positions of the expression
    that it binds. `let rec f x = e and g y = e ...` gives one item per function, each with
    its own contract. All of them but the last are `recAnd`. -/
def declItems : P (List (Src.Item × Loc)) := do
  let (b, l) ← binding
  let s ← option? specNoTypes
  let more ← if b matches .recFn .. then do pure (← takeMany andItem).toList else pure []
  match more.getLast? with
  | none => return [(.decl b s {}, l)]
  | some last =>
    let first := match b with
      | .recFn f x e => ((Item.decl (.recAnd f x e) s {} : Src.Item), l)
      | _ => (.decl b s {}, l)
    let mid := more.dropLast.map fun (f, x, e, l, s) => ((Item.decl (.recAnd f x e) s {} : Src.Item), l)
    let (f, x, e, l, s) := last
    return first :: mid ++ [(.decl (.recFn f x e) s {}, l)]
where
  /-- `and g y = e`, with the contract after it. -/
  andItem : P (String × String × Src.Expr × Loc × Option Src.Spec) := do
    let (f, x, e, l) ← andFn
    return (f, x, e, l, ← option? specNoTypes)

/-- A top-level item, with its positions. A group `let rec ... and ...` gives several. -/
def item : P (List (Src.Item × Loc)) :=
  (do let e ← letinxpr; return [(Item.expr e.expr {}, e.loc)]) <|>
  declItems <|>
  (do let e ← seqExpr; return [(Item.expr e.expr {}, e.loc)])

/-- The top-level items of a program.
    As in OCaml, `;;` is optional between declarations but required before an
    expression that isn't first. -/
def itemsLoc : P (List (Src.Item × Loc)) := do
  let _ ← dropMany (symbol ";;")
  let first ← option? item
  let rest ← takeMany (declItems <|> (takeMany1 (symbol ";;") *> item))
  let _ ← dropMany (symbol ";;")
  return first.getD [] ++ rest.toList.flatten

/-- The top-level items of a program, without their positions. -/
def items : P (List Src.Item) := (·.map (·.1)) <$> itemsLoc


/-- How a command gets the program from its text: its top-level items with their
    positions, or an error, at a byte of the text if it is known. The names are those of the source: `Resolve` then gives
    each symbol its `Var` (`Reader.program`). DIVA's parser is one reader
    (`parseItemsLoc`). The OCaml frontend is another (`Sexp.items`). -/
abbrev Reader := String → Except SrcError (List (Src.Item × Loc))

/-- Parse a complete program into its top-level items, with their positions. -/
def parseItemsLoc : Reader := fun s =>
  match (whitespace *> itemsLoc <* endOfInput).parseString s with
  | .ok is => .ok is
  | .error err => .error { pos := some err.pos.byteIdx, kind := .parse }

/-- The reader `r`, where each operation that may overflow the integer type `intTy` is
    checked (`Overflow.items`). Without `intTy`, `r` itself. An integer literal that
    doesn't fit in `intTy` is an error. -/
def Reader.withIntTy (intTy : Option IntType) (r : Reader) : Reader := fun s =>
  (r s).bind (Overflow.items intTy)

/-- The reader `r` for a text that starts at the byte `n` of a longer one
    (`SourceMap.append`): its positions and those of its errors are moved `n` bytes later. -/
def Reader.shifted (n : Nat) (r : Reader) : Reader := fun s =>
  match r s with
  | .ok is => .ok (is.map fun (i, l) => (i.shift n, l.shift n))
  | .error e => .error { e with pos := e.pos.map (· + n), stop := e.stop.map (· + n) }

/-- The top-level items read by `r`, with their contracts, and with the names of the
    source. -/
def Reader.srcItems (r : Reader) (s : String) : Except SrcError (List Src.Item) :=
  (r s).map (·.map (·.1))

/-- Parse a formula of the contract language, such as `0 <= v && v < 10`. Its names have no
    types, so it can't read fields. -/
def parseTerm (s : String) : Except SrcError Src.Term :=
  match (whitespace *> term <* endOfInput).parseString s with
  | .ok t => (t.resolve fun _ => .other).mapError fun (p, kind) => { pos := some p, kind }
  | .error err => .error { pos := some err.pos.byteIdx, kind := .parse }

/-- Parse a contract `(*@ ... *)`, and resolve its fields with the types `params` of the
    parameters and `result` of the result (`RawSpec.resolve`). An error is at a byte of
    `s`. -/
def parseSpec (s : String) (params : List SpecTy := []) (result : SpecTy := .other) :
    Except SrcError Src.Spec :=
  match (whitespace *> specComment <* endOfInput).parseString s with
  | .ok sp => (sp.resolve params result).mapError fun (p, kind) => { pos := some p, kind }
  | .error err => .error { pos := some err.pos.byteIdx, kind := .parse }

end Diva
