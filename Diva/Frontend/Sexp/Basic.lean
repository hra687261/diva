/-!
# S-expressions (trusted)

The tree of an S-expression, its text and its parser, and why a text isn't an S-expression of
the format (`Sexp.Error`).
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

/-- What an S-expression of the format can be, for the errors. -/
inductive Shape where
  | nat | int | name | operator | expr | contract | type | field | ctor | paramType | program
  | term | clause | loop | invariants | infoField | info | item
  deriving BEq

/-- The text of `s`, after "is not". -/
def Shape.text : Shape → String
  | .nat => "a natural number"
  | .int => "an integer"
  | .name => "a name in quotes"
  | .operator => "an operator"
  | .expr => "an expression"
  | .contract => "a contract"
  | .type => "a type"
  | .field => "a field with its type"
  | .ctor => "a constructor with its type"
  | .paramType => "the type of a parameter"
  | .program => "a program"
  | .term => "a term"
  | .clause => "a clause of a contract"
  | .loop => "a loop"
  | .invariants => "the invariants of a loop"
  | .infoField => "a field of `info`"
  | .info => "the information about an item"
  | .item => "a top-level item"

/-- Why a text isn't an S-expression of the format. -/
inductive Error where
  | endsEarly
  | unexpectedClose
  | noClose
  | noQuote
  | trailing
  /-- `x` isn't of the shape `s`. -/
  | notA (x : Sexp) (s : Shape)
  deriving BEq

/-- The text of `e`. -/
def Error.msg : Error → String
  | .endsEarly => "an S-expression ends too early"
  | .unexpectedClose => "unexpected `)`"
  | .noClose => "a list has no `)`"
  | .noQuote => "a string has no closing quote"
  | .trailing => "text after the S-expression"
  | .notA x s => s!"`{x.text}` is not {s.text}"

/-- The characters of a word: anything but spaces, parentheses and quotes. -/
def isWordChar (c : Char) : Bool :=
  !c.isWhitespace && c != '(' && c != ')' && c != '"'

/-- The S-expression at the start of `cs`, and the characters after it. -/
partial def parseOne : List Char → Except Error (Sexp × List Char)
  | [] => .error .endsEarly
  | c :: cs =>
    if c.isWhitespace then parseOne cs
    else if c == '(' then do
      let (xs, rest) ← parseList cs []
      return (.list xs, rest)
    else if c == ')' then .error .unexpectedClose
    else if c == '"' then do
      let (s, rest) ← parseStr cs ""
      return (.str s, rest)
    else
      let word := (c :: cs).takeWhile isWordChar
      return (.atom (String.ofList word), (c :: cs).dropWhile isWordChar)
where
  /-- The elements of a list until its `)`, after `acc`. -/
  parseList (cs : List Char) (acc : List Sexp) : Except Error (List Sexp × List Char) :=
    match cs.dropWhile Char.isWhitespace with
    | ')' :: rest => .ok (acc.reverse, rest)
    | [] => .error .noClose
    | cs => do
      let (x, rest) ← parseOne cs
      parseList rest (x :: acc)
  /-- The rest of a string after `acc`, until its closing quote. `\"` and `\\` are a
      quote and a backslash. -/
  parseStr (cs : List Char) (acc : String) : Except Error (String × List Char) :=
    match cs with
    | '"' :: rest => .ok (acc, rest)
    | '\\' :: c :: rest => parseStr rest (acc.push c)
    | c :: rest => parseStr rest (acc.push c)
    | [] => .error .noQuote

/-- The S-expression of the whole text `s`. -/
def parse (s : String) : Except Error Sexp := do
  let (x, rest) ← parseOne s.toList
  if rest.all Char.isWhitespace then return x
  else .error .trailing

end Sexp

end Diva
