import Diva.Parser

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
`Diva/C.lean`): clang doesn't keep comments in its tree. So a contract isn't preprocessed.

The terms: integers, `\true`, `\false`, the parameters, `\result`, `+`, `-`, `*`, `/`, `%`,
the comparisons `==`, `!=`, `<`, `<=`, `>`, `>=`, and `&&`, `||`, `!`. `\result` is the name
`result` of DIVA's contracts.
-/

namespace Diva.Acsl

open ParseIt ParseIt.Char

/-- The name of the result in the contracts of C functions: `\result`. A parameter can't
    have this name. -/
def result : String := "result"

/-- A name of C in a contract. `requires` and `ensures` start a clause, so they aren't
    names. -/
def ident : P String := lexeme do
  let x ← rawIdent
  if x == "requires" || x == "ensures" then throwUnexpected else pure x

mutual

/-- `a || b`, or `a && b`. -/
partial def term : P Term := do
  let a ← andTerm
  (do symbol "||"; let b ← term; return .or a b) <|> pure a

/-- `a && b`, or a comparison. -/
partial def andTerm : P Term := do
  let a ← cmpTerm
  (do symbol "&&"; let b ← andTerm; return .and a b) <|> pure a

/-- `a op b` for a comparison `op`, or `a`. -/
partial def cmpTerm : P Term := do
  let a ← sumTerm
  let op ← option? ((symbol "==" *> pure BinOp.eq) <|> (symbol "!=" *> pure .ne) <|>
    (symbol "<=" *> pure .le) <|> (symbol "<" *> pure .lt) <|>
    (symbol ">=" *> pure .ge) <|> (symbol ">" *> pure .gt))
  match op with
  | some op => return .binop op a (← sumTerm)
  | none => return a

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

/-- An integer, `\true`, `\false`, `\result`, `!t`, a name, `( t )`, or `-t`. -/
partial def atomTerm : P Term :=
  (Term.int <$> intTok) <|>
  (symbol "\\true" *> pure (Term.bool true)) <|> (symbol "\\false" *> pure (Term.bool false)) <|>
  (symbol "\\result" *> pure (Term.var result)) <|>
  (do symbol "!"; return .not (← atomTerm)) <|>
  (Term.var <$> ident) <|>
  (do symbol "("; let t ← term; symbol ")"; return t) <|>
  (do symbol "-"; let t ← atomTerm; return .binop .sub (.int 0) t)

end

/-- A clause `requires t;` (`true`) or `ensures t;` (`false`), with the span of the clause
    in the text of the contract. -/
def clause : P (Bool × Term × Span) := do
  let s ← pos
  (do keyword "requires"; let t ← term; let sp ← spanFrom s; symbol ";"; return (true, t, sp)) <|>
  (do keyword "ensures"; let t ← term; let sp ← spanFrom s; symbol ";"; return (false, t, sp))

/-- The contract `/*@ ... */` of the function `f` of parameters `params`. The spans of its
    clauses are in the text of the contract. -/
def contract (f : String) (params : List String) : P Spec := do
  symbol "/*@"
  let clauses := (← takeMany clause).toList
  symbol "*/"
  return { result, name := some f, params,
           requires := clauses.filterMap fun (r, t, _) => if r then some t else none,
           ensures := clauses.filterMap fun (r, t, _) => if r then none else some t,
           requiresSpans := clauses.filterMap fun (r, _, sp) => if r then some sp else none }

/-- Why the names of the contract `sp` are wrong, if they are: a `requires` may name only
    the parameters, and an `ensures` also `\result`. -/
def badName (sp : Spec) : Option String :=
  let wrong (ok : List String) (ts : List Term) := (ts.flatMap Term.vars).find? (!ok.contains ·)
  match wrong sp.params sp.requires, wrong (sp.result :: sp.params) sp.ensures with
  | some x, _ =>
    if x == sp.result then some "`\\result` can't be in a `requires`: the function hasn't run yet"
    else some s!"`{x}` isn't a parameter of `{sp.name.getD ""}`"
  | none, some x => some s!"`{x}` isn't a parameter of `{sp.name.getD ""}`, or `\\result`"
  | none, none => none

/-- Parse the contract `s` of the function `f` of parameters `params`. `s` starts at the
    byte `start` of the file, so `start` is added to the spans of the clauses. Names that
    the function doesn't have are errors (`badName`). -/
def parse (f : String) (params : List String) (s : String) (start : Nat := 0) :
    Except String Spec :=
  match (whitespace *> contract f params <* endOfInput).parseString s with
  | .ok sp =>
    match badName sp with
    | some why => .error why
    | none =>
      .ok { sp with requiresSpans := sp.requiresSpans.map fun r => ⟨r.start + start, r.stop + start⟩ }
  | .error err => .error (errorAt s err.pos.byteIdx)

end Diva.Acsl
