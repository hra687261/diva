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

/-- A C type, as the contract reader needs it: a struct, with its fields in order, or
    another type. -/
inductive CTy where
  | other
  | struct (fields : List (String × CTy))
  deriving Inhabited

/-- The position and the type of the field `a` of `ty`, if `ty` is a struct that has it. -/
def CTy.field? (ty : CTy) (a : String) : Option (Nat × CTy) := do
  let .struct fs := ty | none
  let i ← fs.findIdx? (·.1 == a)
  let (_, fty) ← fs[i]?
  return (i, fty)

/-- The C types, to turn field names into positions: if `p` is a
    `struct point { int x; int y; }`, `p.y` is the field 1 of `p`. -/
structure Types where
  /-- The type of each name: the parameters and `\result`. -/
  names : List (String × CTy) := []

section

variable (T : Types)

mutual

/-- `a <==> b`, or `a ==> b`: `(a && b) || (!a && !b)`. -/
partial def term : P Src.Term := do
  let a ← implTerm
  (do symbol "<==>"; let b ← term; return .or (.and a b) (.and (.not a) (.not b))) <|> pure a

/-- `a ==> b`, or `a || b`: `!a || b`. `==>` groups to the right. -/
partial def implTerm : P Src.Term := do
  let a ← orTerm
  (do symbol "==>"; let b ← implTerm; return .or (.not a) b) <|> pure a

/-- `a || b`, or `a && b`. -/
partial def orTerm : P Src.Term := do
  let a ← andTerm
  (do symbol "||"; let b ← orTerm; return .or a b) <|> pure a

/-- `a && b`, or a comparison. -/
partial def andTerm : P Src.Term := do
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
partial def cmpTerm : P Src.Term := do
  let a ← sumTerm
  let rest := (← takeMany (do let op ← cmpOp; return (op, ← sumTerm))).toList
  -- each comparison, from the previous term
  let (_, cs) := rest.foldl (init := (a, ([] : List Src.Term))) fun (l, cs) (op, r) =>
    (r, cs ++ [.binop op l r])
  match cs with
  | [] => return a
  | c :: cs => return cs.foldl .and c

/-- `a + b - c ...`, left-associative. -/
partial def sumTerm : P Src.Term := do
  sumRest (← mulTerm)

partial def sumRest (a : Src.Term) : P Src.Term :=
  (do symbol "+"; let b ← mulTerm; sumRest (.binop .add a b)) <|>
  (do symbol "-"; let b ← mulTerm; sumRest (.binop .sub a b)) <|>
  pure a

/-- `a * b / c ...`, left-associative. -/
partial def mulTerm : P Src.Term := do
  mulRest (← atomTerm)

/-- The `*` of the `*/` that ends the contract isn't a product. -/
partial def mulRest (a : Src.Term) : P Src.Term :=
  (do notFollowedBy (symbol "*/"); symbol "*"; let b ← atomTerm; mulRest (.binop .mul a b))
  <|> (do symbol "/"; let b ← atomTerm; mulRest (.binop .div a b))
  <|> (do symbol "%"; let b ← atomTerm; mulRest (.binop .mod a b))
  <|> pure a

/-- An integer, `\true`, `\false`, `!t`, a name or `\result` with its fields (`p.x.y`),
    `( t )`, or `-t`. -/
partial def atomTerm : P Src.Term :=
  (Term.int <$> intTok) <|>
  (symbol "\\true" *> pure (Term.bool true)) <|> (symbol "\\false" *> pure (Term.bool false)) <|>
  (do symbol "!"; return .not (← atomTerm)) <|>
  (do let x ← (symbol "\\result" *> pure result) <|> ident
      fieldsOf (.var x) ((T.names.lookup x).getD .other)) <|>
  (do symbol "("; let t ← term; symbol ")"; return t) <|>
  (do symbol "-"; let t ← atomTerm; return .binop .sub (.int 0) t)

/-- `t`, of the C type `ty`, then its fields `.x.y`: each one is the field of its name in
    the struct type before it. -/
partial def fieldsOf (t : Src.Term) (ty : CTy) : P Src.Term :=
  (do symbol "."
      let a ← ident
      let some (i, fty) := ty.field? a | throwUnexpected
      fieldsOf (.field t i) fty) <|>
  pure t

end

/-- A clause `requires t;` (`true`) or `ensures t;` (`false`), with the span of the clause
    in the text of the contract. `assigns \nothing;` gives `none`: it always holds. -/
def clause : P (Option (Bool × Clause String)) := do
  let s ← pos
  let clause (r : Bool) : P (Bool × Clause String) := do
    let term ← term T
    let sp ← spanFrom s
    symbol ";"
    return (r, { term, span := sp })
  (do keyword "requires"; some <$> clause true) <|>
  (do keyword "ensures"; some <$> clause false) <|>
  (do keyword "assigns"; symbol "\\nothing"; symbol ";"; return none)

/-- The clauses of a contract, up to its `*/`. A clause that fails is an error where it
    fails, not at its start. -/
partial def clauses : P (List (Option (Bool × Clause String))) :=
  (do symbol "*/"; return []) <|> (do let c ← clause T; return c :: (← clauses))

/-- The contract `/*@ ... */` of the function `f` of parameters `params`. The spans of its
    clauses are in the text of the contract. -/
def contract (f : String) (params : List String) : P Src.Spec := do
  symbol "/*@"
  let clauses := (← clauses T).filterMap id
  return { result, name := some f, params,
           requires := clauses.filterMap fun (r, c) => if r then some c else none,
           ensures := clauses.filterMap fun (r, c) => if r then none else some c }

end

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

/-- Parse the contract `s` of the function `f` of parameters `params`. `s` starts at the
    byte `start` of the file, so `start` is added to the spans of the clauses. The clauses are
    conditions, read as in C (`asCond`). An error gives its byte in the file, and why. The
    names are checked after the frontend (`Resolve`). -/
def parse (T : Types) (f : String) (params : List String) (s : String) (start : Nat := 0) :
    Except (Nat × String) Src.Spec :=
  match (whitespace *> contract T f params <* endOfInput).parseString s with
  | .ok sp => do
    -- an error about the kinds of the terms is at the start of the contract
    let atStart {α} : Except String α → Except (Nat × String) α := (·.mapError (start, ·))
    let clause (c : Clause String) : Except String (Clause String) := do
      return { term := ← asCond c.term, span := c.span.map fun r => ⟨r.start + start, r.stop + start⟩ }
    let requires ← atStart (sp.requires.mapM clause)
    let ensures ← atStart (sp.ensures.mapM clause)
    .ok { sp with requires, ensures }
  | .error err => .error (start + err.pos.byteIdx, "parse error")

/-- The clauses `loop invariant t;` of an annotation before a loop, up to its `*/`. -/
partial def invariantClauses : P (List Src.Term) :=
  (do symbol "*/"; return []) <|>
  (do keyword "loop"; keyword "invariant"; let t ← term {}; symbol ";"
      return t :: (← invariantClauses))

/-- Parse the annotation `s` before a loop: `/*@ loop invariant t; ... */`. `s` starts at
    the byte `start` of the file. The invariants are conditions, read as in C (`asCond`).
    Their names aren't checked here: they are the locals around the loop. -/
def parseInvariants (s : String) (start : Nat := 0) : Except (Nat × String) (List Src.Term) :=
  match (whitespace *> symbol "/*@" *> invariantClauses <* endOfInput).parseString s with
  | .ok ts => (ts.mapM asCond).mapError (start, ·)
  | .error err => .error (start + err.pos.byteIdx, "parse error")

end Diva.Acsl
