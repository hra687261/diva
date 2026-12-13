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

/-! ## The checker

The checker turns a term as it is written (`Term`) into a term of DIVA (`Src.Term`). It
replaces each field name by its position in its struct, and it checks the kinds of the
terms. -/

/-- What the checker needs to know of the C types `τ`. -/
structure Types (τ : Type) where
  /-- The type of a name: a parameter, `\result`, or a local. -/
  name? : String → Option τ
  /-- The fields of `ty`, in order, if `ty` is a struct: each name with its type, if DIVA
      supports that type. If `p` is a `struct point { int x; int y; }`, `p.y` is the
      field 1 of `p`. -/
  fields? : (ty : τ) → Option (List (String × Option τ))
  /-- `ty` as C writes it, for messages: `int`, `struct point`. -/
  text : (ty : τ) → String

/-- `t` as it is written, for messages. Only a name and its fields (`p.x.y`) have
    fields, so only they are printed in full. -/
def Term.text : Term → String
  | .var x => x
  | .field t a _ => s!"{t.text}.{a}"
  | _ => "this term"

/-- `op` compares two values: its result is a condition. -/
def isCmp : BinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

/-- `t` is a condition: a comparison, `&&`, `||`, `!`, `\true` or `\false`. -/
def Term.isCond : Term → Bool
  | .binop op _ _ => isCmp op
  | .and .. | .or .. | .not _ | .bool _ => true
  | _ => false

section

variable {τ : Type} (T : Types τ)

/-- The name or the field `t` (`p.x.y`), and its type if it is known. Each field name
    becomes its position in its struct. An error gives the byte of the `.` of the field
    that is wrong. -/
def checkPath : Term → Except (Nat × String) (Src.Term × Option τ)
  | .var x => pure (.var x, T.name? x)
  | .field t a p => do
    let (t', ty) ← checkPath t
    let some ty := ty | throw (p, s!"the type of `{t.text}` isn't known")
    let some fs := T.fields? ty
      | throw (p, s!"`{t.text}` isn't a struct: its type is `{T.text ty}`")
    let some i := fs.findIdx? (·.1 == a)
      | throw (p, s!"`{T.text ty}` has no field `{a}`")
    return (.field t' i, (fs[i]?).bind (·.2))
  | _ => throw (0, "only a name has fields")

mutual

/-- The term `t`, used as a condition, as DIVA reads conditions: an integer `t` is `t != 0`,
    as in C. So `!x` on an integer `x` is `x == 0`. -/
partial def checkCond : Term → Except (Nat × String) Src.Term
  | .and a b => return .and (← checkCond a) (← checkCond b)
  | .or a b => return .or (← checkCond a) (← checkCond b)
  | .not a => return .not (← checkCond a)
  | .bool b => pure (.bool b)
  | .binop op a b =>
    if isCmp op then compare op a b else return .binop .ne (← checkInt (.binop op a b)) (.int 0)
  | t => return .binop .ne (← checkInt t) (.int 0)

/-- The term `t`, used as a number. A condition can't be one, as in ACSL. An error about
    the kind of a term gives the byte 0: the start of the contract. -/
partial def checkInt : Term → Except (Nat × String) Src.Term
  | .binop op a b =>
    if isCmp op then throw (0, "a comparison can't be used as a number")
    else return .binop op (← checkInt a) (← checkInt b)
  | .and .. | .or .. | .not _ | .bool _ => throw (0, "a condition can't be used as a number")
  | .int n => pure (.int n)
  | t => return (← checkPath T t).1

/-- The comparison `a op b`. `==` and `!=` may compare two conditions. -/
partial def compare (op : BinOp) (a b : Term) : Except (Nat × String) Src.Term :=
  if (op == .eq || op == .ne) && a.isCond && b.isCond then
    return .binop op (← checkCond a) (← checkCond b)
  else return .binop op (← checkInt a) (← checkInt b)

end

/-- The clause `t`, as a condition (`checkCond`). The bytes of its errors are moved by
    `start`, the byte of the text in the file. -/
def check (start : Nat) (t : Term) : Except (Nat × String) Src.Term :=
  (checkCond T t).mapError fun (p, msg) => (start + p, msg)

end

/-- Parse the contract `s` of the function `f` of parameters `params`, with the types `T`
    of the names. `s` starts at the byte `start` of the file, so `start` is added to the
    spans of the clauses. The clauses are conditions, read as in C (`checkCond`). An error
    gives its byte in the file, and why. The names are checked after the frontend
    (`Resolve`). -/
def parse {τ : Type} (T : Types τ) (f : String) (params : List String) (s : String)
    (start : Nat := 0) : Except (Nat × String) Src.Spec :=
  match (whitespace *> contract <* endOfInput).parseString s with
  | .ok cs => do
    let clause (c : RawClause) : Except (Nat × String) (Clause String) := do
      let term ← check T start c.term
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
    the byte `start` of the file. The invariants are conditions, read as in C (`checkCond`).
    Their names aren't checked here: they are the locals around the loop. Their types
    aren't known yet, so they can't read fields. -/
def parseInvariants (s : String) (start : Nat := 0) : Except (Nat × String) (List Src.Term) :=
  match (whitespace *> symbol "/*@" *> invariantClauses <* endOfInput).parseString s with
  | .ok ts => do
    let noTypes : Types Unit :=
      { name? := fun _ => none, fields? := fun _ => none, text := fun _ => "" }
    ts.mapM (check noTypes start)
  | .error err => .error (start + err.pos.byteIdx, "parse error")

end Diva.Acsl
