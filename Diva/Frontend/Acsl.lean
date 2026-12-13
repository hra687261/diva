import Diva.Frontend.Parser

/-!
# Contracts of C functions (ACSL, trusted)

A contract is a comment `/*@ requires ...; ensures ...; */` just before the function, in
a small part of ACSL (the specification language of Frama-C). Clang drops comments, so
the C frontend reads it from the text (`contractBefore` in `C.lean`), unpreprocessed.

- Terms: integers, `\true`, `\false`, the parameters, `\result`, the fields of structs
  (`p.x`), `+ - * / %`, comparisons
  (chained, as in `0 <= x < n`), `&&`, `||`, `!`, `==>`, `<==>`.
- Clauses: `requires`, `ensures`, and `assigns \nothing`, which always holds: DIVA's C
  functions change only their locals.
- `/*@ loop invariant t; */` just before a loop gives its invariants (`parseInvariants`).
  They may name the locals in scope at the loop.
-/

namespace Diva.Acsl

open ParseIt ParseIt.Char

/-- The name of `\result` in the terms. No name of C has a `\`, so a parameter named
    `result` is another name. -/
def result : String := "\\result"

/-- `t`, with the name `a` renamed `b`. The C frontend uses it for the names of the locals
    in a loop invariant (`C.invariantsOf`). -/
def rename (a b : String) : Src.Term → Src.Term
  | .var x => .var (if x == a then b else x)
  | .binop op x y => .binop op (rename a b x) (rename a b y)
  | .and x y => .and (rename a b x) (rename a b y)
  | .or x y => .or (rename a b x) (rename a b y)
  | .not x => .not (rename a b x)
  | .length x => .length (rename a b x)
  | .inRange t x => .inRange t (rename a b x)
  | .field x i => .field (rename a b x) i
  | t => t

/-- A name of C in a contract. `requires`, `ensures` and `assigns` start a clause, so they
    aren't names. -/
def ident : P String := lexeme do
  let x ← rawIdent
  if x == "requires" || x == "ensures" || x == "assigns" then throwUnexpected else pure x

/-- A term as it is written, before its fields are resolved: `p.y` is the field named `y`
    of `p`. The parser gives it without knowing any type. -/
inductive Term where
  | int (n : Int)
  | bool (b : Bool)
  | var (x : String)
  | binop (op : BinOp) (a b : Term)
  | and (a b : Term)
  | or (a b : Term)
  | not (a : Term)
  /-- `t.a`, with the byte of its `.` in the text, for the error if `t` has no field `a`. -/
  | field (t : Term) (a : String) (pos : Nat)
  deriving BEq, Repr, Inhabited

/-- A clause `requires t;` (`true`) or `ensures t;` (`false`), with its span in the text. -/
structure RawClause where
  requires : Bool
  term : Term
  span : Span

mutual

/-- `a <==> b`, or `a ==> b`: `(a && b) || (!a && !b)`. -/
partial def term : P Term := do
  let a ← implTerm
  (do symbol "<==>"; let b ← term; return .or (.and a b) (.and (.not a) (.not b))) <|> pure a

/-- `a ==> b`, or `a || b`: `!a || b`. `==>` groups to the right. -/
partial def implTerm : P Term := do
  let a ← orTerm
  (do symbol "==>"; let b ← implTerm; return .or (.not a) b) <|> pure a

/-- `a || b`, or `a && b`. -/
partial def orTerm : P Term := do
  let a ← andTerm
  (do symbol "||"; let b ← orTerm; return .or a b) <|> pure a

/-- `a && b`, or a comparison. -/
partial def andTerm : P Term := do
  let a ← cmpTerm
  (do symbol "&&"; let b ← andTerm; return .and a b) <|> pure a

/-- A comparison, which isn't the start of `==>` or `<==>`. -/
partial def cmpOp : P BinOp := do
  notFollowedBy (symbol "==>")
  notFollowedBy (symbol "<==>")
  (symbol "==" *> pure BinOp.eq) <|> (symbol "!=" *> pure .ne) <|>
    (symbol "<=" *> pure .le) <|> (symbol "<" *> pure .lt) <|>
    (symbol ">=" *> pure .ge) <|> (symbol ">" *> pure .gt)

/-- `a op b` for a comparison `op`, or `a`. Comparisons may be chained, as in ACSL:
    `a < b <= c` is `a < b && b <= c`. -/
partial def cmpTerm : P Term := do
  let a ← sumTerm
  let rest := (← takeMany (do let op ← cmpOp; return (op, ← sumTerm))).toList
  -- each comparison, from the previous term
  let (_, cs) := rest.foldl (init := (a, ([] : List Term))) fun (l, cs) (op, r) =>
    (r, cs ++ [.binop op l r])
  match cs with
  | [] => return a
  | c :: cs => return cs.foldl .and c

/-- `a + b - c ...`, left-associative. -/
partial def sumTerm : P Term := do
  sumRest (← mulTerm)

partial def sumRest (a : Term) : P Term :=
  (do symbol "+"; let b ← mulTerm; sumRest (.binop .add a b)) <|>
  (do symbol "-"; let b ← mulTerm; sumRest (.binop .sub a b)) <|>
  pure a

/-- `a * b / c ...`, left-associative. -/
partial def mulTerm : P Term := do
  mulRest (← atomTerm)

/-- The `*` of the `*/` that ends the contract isn't a product. -/
partial def mulRest (a : Term) : P Term :=
  (do notFollowedBy (symbol "*/"); symbol "*"; let b ← atomTerm; mulRest (.binop .mul a b))
  <|> (do symbol "/"; let b ← atomTerm; mulRest (.binop .div a b))
  <|> (do symbol "%"; let b ← atomTerm; mulRest (.binop .mod a b))
  <|> pure a

/-- An integer, `\true`, `\false`, `!t`, a name or `\result` with its fields (`p.x.y`),
    `( t )`, or `-t`. -/
partial def atomTerm : P Term :=
  (Term.int <$> intTok) <|>
  (symbol "\\true" *> pure (Term.bool true)) <|> (symbol "\\false" *> pure (Term.bool false)) <|>
  (do symbol "!"; return .not (← atomTerm)) <|>
  (do let x ← (symbol "\\result" *> pure result) <|> ident
      fieldsOf (.var x)) <|>
  (do symbol "("; let t ← term; symbol ")"; return t) <|>
  (do symbol "-"; let t ← atomTerm; return .binop .sub (.int 0) t)

/-- `t`, then its fields `.x.y`. -/
partial def fieldsOf (t : Term) : P Term :=
  (do let p ← pos
      symbol "."
      let a ← ident
      fieldsOf (.field t a p)) <|>
  pure t

end

/-- A clause `requires t;` or `ensures t;`, with the span of the clause in the text of the
    contract. `assigns \nothing;` gives `none`: it always holds. -/
def clause : P (Option RawClause) := do
  let s ← pos
  let clause (requires : Bool) : P RawClause := do
    let term ← term
    let span ← spanFrom s
    symbol ";"
    return { requires, term, span }
  (do keyword "requires"; some <$> clause true) <|>
  (do keyword "ensures"; some <$> clause false) <|>
  (do keyword "assigns"; symbol "\\nothing"; symbol ";"; return none)

/-- The clauses of a contract, up to its `*/`. A clause that fails is an error where it
    fails, not at its start. -/
partial def clauses : P (List (Option RawClause)) :=
  (do symbol "*/"; return []) <|> (do let c ← clause; return c :: (← clauses))

/-- The clauses of a contract `/*@ ... */`. Their spans are in the text of the contract. -/
def contract : P (List RawClause) := do
  symbol "/*@"
  return (← clauses).filterMap id

/-- What resolving fields needs to know of the C types `τ`. -/
structure Types (τ : Type) where
  /-- The type of a name: a parameter, `\result`, or a local. -/
  name? : String → Option τ
  /-- `field? ty a`: the position of the field `a` of `ty`, if `ty` is a struct that has it,
      and its type if it is known. If `p` is a `struct point { int x; int y; }`, `p.y` is
      the field 1 of `p`. -/
  field? : τ → String → Option (Nat × Option τ)

/-- `t`, with each field name replaced by its position, and its type if it is known. `p.x`
    is an error if `p` has no field `x`: the error gives the byte of the `.`. -/
def resolve {τ : Type} (T : Types τ) : Term → Except (Nat × String) (Src.Term × Option τ)
  | .int n => pure (.int n, none)
  | .bool b => pure (.bool b, none)
  | .var x => pure (.var x, T.name? x)
  | .binop op a b => return (.binop op (← resolve T a).1 (← resolve T b).1, none)
  | .and a b => return (.and (← resolve T a).1 (← resolve T b).1, none)
  | .or a b => return (.or (← resolve T a).1 (← resolve T b).1, none)
  | .not a => return (.not (← resolve T a).1, none)
  | .field t a p => do
    let (t', ty) ← resolve T t
    match ty.bind (T.field? · a) with
    | some (i, fty) => pure (.field t' i, fty)
    | none => .error (p, s!"no field `{a}` here")

/-- `op` compares two values: its result is a condition. -/
def isCmp : BinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

/-- `t` is a condition: a comparison, `&&`, `||`, `!`, `\true` or `\false`. -/
def isCond : Src.Term → Bool
  | .binop op _ _ => isCmp op
  | .and .. | .or .. | .not _ | .bool _ => true
  | _ => false

mutual

/-- The term `t`, used as a condition, as DIVA reads conditions: an integer `t` is `t != 0`,
    as in C. So `!x` on an integer `x` is `x == 0`. -/
partial def asCond : Src.Term → Except String Src.Term
  | .and a b => return .and (← asCond a) (← asCond b)
  | .or a b => return .or (← asCond a) (← asCond b)
  | .not a => return .not (← asCond a)
  | t@(.bool _) => pure t
  | .binop op a b =>
    if isCmp op then compare op a b else return .binop .ne (← asInt (.binop op a b)) (.int 0)
  | t => return .binop .ne (← asInt t) (.int 0)

/-- The term `t`, used as a number. A condition can't be one, as in ACSL. -/
partial def asInt : Src.Term → Except String Src.Term
  | .binop op a b =>
    if isCmp op then .error "a comparison can't be used as a number"
    else return .binop op (← asInt a) (← asInt b)
  | .and .. | .or .. | .not _ | .bool _ => .error "a condition can't be used as a number"
  | t => pure t

/-- The comparison `a op b`. `==` and `!=` may compare two conditions. -/
partial def compare (op : BinOp) (a b : Src.Term) : Except String Src.Term :=
  if (op == .eq || op == .ne) && isCond a && isCond b then
    return .binop op (← asCond a) (← asCond b)
  else return .binop op (← asInt a) (← asInt b)

end

/-- Parse the contract `s` of the function `f` of parameters `params`, with the types `T`
    of the names. `s` starts at the byte `start` of the file, so `start` is added to the
    spans of the clauses. The clauses are conditions, read as in C (`asCond`). An error
    gives its byte in the file, and why. The names are checked after the frontend
    (`Resolve`). -/
def parse {τ : Type} (T : Types τ) (f : String) (params : List String) (s : String)
    (start : Nat := 0) : Except (Nat × String) Src.Spec :=
  match (whitespace *> contract <* endOfInput).parseString s with
  | .ok cs => do
    let clause (c : RawClause) : Except (Nat × String) (Clause String) := do
      let (t, _) ← (resolve T c.term).mapError fun (p, msg) => (start + p, msg)
      -- an error about the kinds of the terms is at the start of the contract
      let term ← (asCond t).mapError (start, ·)
      return { term, span := some ⟨c.span.start + start, c.span.stop + start⟩ }
    let requires ← (cs.filter (·.requires)).mapM clause
    let ensures ← (cs.filter (!·.requires)).mapM clause
    .ok { result, name := some f, params, requires, ensures }
  | .error err => .error (start + err.pos.byteIdx, "parse error")

/-- The clauses `loop invariant t;` of an annotation before a loop, up to its `*/`. -/
partial def invariantClauses : P (List Term) :=
  (do symbol "*/"; return []) <|>
  (do keyword "loop"; keyword "invariant"; let t ← term; symbol ";"
      return t :: (← invariantClauses))

/-- Parse the annotation `s` before a loop: `/*@ loop invariant t; ... */`. `s` starts at
    the byte `start` of the file. The invariants are conditions, read as in C (`asCond`).
    Their names aren't checked here: they are the locals around the loop. Their types
    aren't known yet, so they can't read fields. -/
def parseInvariants (s : String) (start : Nat := 0) : Except (Nat × String) (List Src.Term) :=
  match (whitespace *> symbol "/*@" *> invariantClauses <* endOfInput).parseString s with
  | .ok ts => do
    let noTypes : Types Unit := { name? := fun _ => none, field? := fun _ _ => none }
    let ts ← ts.mapM fun t => (resolve noTypes t).mapError fun (p, msg) => (start + p, msg)
    (ts.mapM (asCond ·.1)).mapError (start, ·)
  | .error err => .error (start + err.pos.byteIdx, "parse error")

end Diva.Acsl
