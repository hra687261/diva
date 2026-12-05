import Diva.Frontend.Parser

/-!
# Contracts of C functions (ACSL, untrusted)

A contract of a C function is written in a comment `/*@ ... */` just before the function,
in a small part of ACSL, the specification language of Frama-C:
```
/*@ requires x > 0;
    ensures \result >= 1; */
int f(int x) { ... }
```
The C frontend finds the comment in the text of the file (`contractBefore` in
`Diva/Frontend/C.lean`): clang doesn't keep comments in its tree. So a contract isn't preprocessed.

The terms: integers, `\true`, `\false`, the parameters, `\result`, `+`, `-`, `*`, `/`, `%`,
the comparisons `==`, `!=`, `<`, `<=`, `>`, `>=`, chained as in `0 <= x < n`, and `&&`, `||`,
`!`, `==>`, `<==>`. The clauses are `requires`, `ensures`, and `assigns \nothing`, which
always holds: the functions that DIVA reads change only their locals.

Just before a loop, an annotation `/*@ loop invariant t; ... */` gives the invariants of
the loop (`parseInvariants`). They may name the locals in scope at the loop.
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
  | t => t

/-- A name of C in a contract. `requires`, `ensures` and `assigns` start a clause, so they
    aren't names. -/
def ident : P String := lexeme do
  let x ← rawIdent
  if x == "requires" || x == "ensures" || x == "assigns" then throwUnexpected else pure x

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

/-- An integer, `\true`, `\false`, `\result`, `!t`, a name, `( t )`, or `-t`. -/
partial def atomTerm : P Src.Term :=
  (TermOf.int <$> intTok) <|>
  (symbol "\\true" *> pure (TermOf.bool true)) <|> (symbol "\\false" *> pure (TermOf.bool false)) <|>
  (symbol "\\result" *> pure (TermOf.var result)) <|>
  (do symbol "!"; return .not (← atomTerm)) <|>
  (TermOf.var <$> ident) <|>
  (do symbol "("; let t ← term; symbol ")"; return t) <|>
  (do symbol "-"; let t ← atomTerm; return .binop .sub (.int 0) t)

end

/-- A clause `requires t;` (`true`) or `ensures t;` (`false`), with the span of the clause
    in the text of the contract. `assigns \nothing;` gives `none`: it always holds. -/
def clause : P (Option (Bool × Src.Term × Span)) := do
  let s ← pos
  (do keyword "requires"; let t ← term; let sp ← spanFrom s; symbol ";"; return (true, t, sp)) <|>
  (do keyword "ensures"; let t ← term; let sp ← spanFrom s; symbol ";"; return (false, t, sp)) <|>
  (do keyword "assigns"; symbol "\\nothing"; symbol ";"; return none)

/-- The clauses of a contract, up to its `*/`. A clause that fails is an error where it
    fails, not at its start. -/
partial def clauses : P (List (Option (Bool × Src.Term × Span))) :=
  (do symbol "*/"; return []) <|> (do let c ← clause; return c :: (← clauses))

/-- The contract `/*@ ... */` of the function `f` of parameters `params`. The spans of its
    clauses are in the text of the contract. -/
def contract (f : String) (params : List String) : P Src.Spec := do
  symbol "/*@"
  let clauses := (← clauses).filterMap id
  return { result, name := some f, params,
           requires := clauses.filterMap fun (r, t, _) => if r then some t else none,
           ensures := clauses.filterMap fun (r, t, _) => if r then none else some t,
           requiresSpans := clauses.filterMap fun (r, _, sp) => if r then some sp else none,
           ensuresSpans := clauses.filterMap fun (r, _, sp) => if r then none else some sp }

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
def parse (f : String) (params : List String) (s : String) (start : Nat := 0) :
    Except (Nat × String) Src.Spec :=
  match (whitespace *> contract f params <* endOfInput).parseString s with
  | .ok sp => do
    -- an error about the kinds of the terms is at the start of the contract
    let atStart {α} : Except String α → Except (Nat × String) α := (·.mapError (start, ·))
    let requires ← atStart (sp.requires.mapM asCond)
    let ensures ← atStart (sp.ensures.mapM asCond)
    let requiresSpans := sp.requiresSpans.map fun r => ⟨r.start + start, r.stop + start⟩
    let ensuresSpans := sp.ensuresSpans.map fun r => ⟨r.start + start, r.stop + start⟩
    .ok { sp with requires, ensures, requiresSpans, ensuresSpans }
  | .error err => .error (start + err.pos.byteIdx, "parse error")

/-- The clauses `loop invariant t;` of an annotation before a loop, up to its `*/`. -/
partial def invariantClauses : P (List Src.Term) :=
  (do symbol "*/"; return []) <|>
  (do keyword "loop"; keyword "invariant"; let t ← term; symbol ";"
      return t :: (← invariantClauses))

/-- Parse the annotation `s` before a loop: `/*@ loop invariant t; ... */`. `s` starts at
    the byte `start` of the file. The invariants are conditions, read as in C (`asCond`).
    Their names aren't checked here: they are the locals around the loop. -/
def parseInvariants (s : String) (start : Nat := 0) : Except (Nat × String) (List Src.Term) :=
  match (whitespace *> symbol "/*@" *> invariantClauses <* endOfInput).parseString s with
  | .ok ts => (ts.mapM asCond).mapError (start, ·)
  | .error err => .error (start + err.pos.byteIdx, "parse error")

end Diva.Acsl
