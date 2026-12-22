/-!
# Errors of the C frontend (trusted)

Why the C frontend (`C.translate`) or its reader of ACSL contracts (`Acsl.parse`) stops,
and their text. A type is clang's text of it.
-/

namespace Diva

/-- Why ACSL text can't be read. -/
inductive Acsl.Error where
  | parse
  /-- The type of `t` isn't known. -/
  | unknownType (t : String)
  /-- `t` isn't a struct: its type is `ty`. -/
  | notStruct (t ty : String)
  /-- The struct `ty` has no field `a`. -/
  | noField (ty a : String)
  | fieldOfNonName
  | comparisonAsNumber
  | conditionAsNumber
  deriving BEq

/-- The text of `e`. -/
def Acsl.Error.msg : Acsl.Error → String
  | .parse => "parse error"
  | .unknownType t => s!"the type of `{t}` isn't known"
  | .notStruct t ty => s!"`{t}` isn't a struct: its type is `{ty}`"
  | .noField ty a => s!"`{ty}` has no field `{a}`"
  | .fieldOfNonName => "only a name has fields"
  | .comparisonAsNumber => "a comparison can't be used as a number"
  | .conditionAsNumber => "a condition can't be used as a number"

/-- C that DIVA doesn't support. -/
inductive C.Unsupported where
  | arrow
  | field
  | struct
  | structNotLocal
  /-- The type of the field `f`. -/
  | fieldType (f : String)
  | valueType
  | type (t : String)
  /-- The type `t` of the result of a function. -/
  | resultType (t : String)
  /-- The type `t` of a global variable. -/
  | globalType (t : String)
  | constant
  | character
  | name
  /-- The conversion from `a` to `b`. -/
  | conversion (a b : String)
  | operator (op : String)
  | array
  /-- An expression of clang's kind `k`. -/
  | expression (k : String)
  /-- A statement of clang's kind `k`. -/
  | statement (k : String)
  | call
  | callOfNonFunction
  /-- A call of `f`, which no file defines. -/
  | undefinedCall (f : String)
  | assignment
  | otherElements
  | arrayValue
  | declaration
  | declNoId
  | declNoName
  | unions
  | topDeclaration
  | paramNoId
  | paramNoName
  | fnNoName
  | fnNoBody
  | mainParams
  | mainContract
  | beforeCase
  | breakOutside
  | continueOutside
  deriving BEq

/-- The text of `u`, after "DIVA doesn't support". -/
def C.Unsupported.text : C.Unsupported → String
  | .arrow => "`->` (no pointers yet)"
  | .field => "this field"
  | .struct => "this struct"
  | .structNotLocal => "this struct (only a local or a parameter)"
  | .fieldType f => s!"the type of the field `{f}`"
  | .valueType => "a value of this type (only integers and structs)"
  | .type t => s!"the type `{t}`"
  | .resultType t => s!"the type `{t}` (only functions that return `void`, an integer or a struct)"
  | .globalType t => s!"the type `{t}` (only integers and arrays of `int`s)"
  | .constant => "this constant"
  | .character => "this character"
  | .name => "this name"
  | .conversion a b => s!"the conversion from `{a}` to `{b}`"
  | .operator op => s!"the operator `{op}`"
  | .array => "this array (only a local or global array)"
  | .expression k => s!"this expression ({k})"
  | .statement k => s!"this statement ({k})"
  | .call => "this call"
  | .callOfNonFunction => "a call of this (only of a function)"
  | .undefinedCall f => s!"a call of `{f}`, which isn't defined in the file"
  | .assignment => "an assignment to this"
  | .otherElements => "this value of the other elements"
  | .arrayValue => "this value of an array"
  | .declaration => "this declaration"
  | .declNoId => "a declaration without an id"
  | .declNoName => "a declaration without a name"
  | .unions => "unions"
  | .topDeclaration => "this declaration (only functions, global variables, structs and typedefs)"
  | .paramNoId => "a parameter without an id"
  | .paramNoName => "a parameter without a name"
  | .fnNoName => "a function without a name"
  | .fnNoBody => "a function without a body"
  | .mainParams => "`main` with parameters (the program is the body of `main`, which nothing calls)"
  | .mainContract => "a contract of `main`"
  | .beforeCase => "a statement before the first `case` of a `switch`"
  | .breakOutside => "`break` outside a loop"
  | .continueOutside => "`continue` outside a loop"

/-- Why the C frontend stops. -/
inductive C.Error where
  | unsupported (u : C.Unsupported)
  | invariant (e : Acsl.Error)
  /-- A loop invariant uses `x`, which isn't a local. -/
  | invariantName (x : String)
  | contractNotBefore
  | twoContracts
  | annotNotInvariant
  /-- `f` is `void`, but its contract uses `\result`. -/
  | voidResult (f : String)
  | contract (e : Acsl.Error)
  | noGroup
  | definedTwice (f : String)
  /-- `x` is `extern`, but no file defines it. -/
  | externUndefined (x : String)
  deriving BEq

/-- The text of `e`. -/
def C.Error.msg : C.Error → String
  | .unsupported u => s!"DIVA doesn't support {u.text}"
  | .invariant e => s!"the loop invariant can't be read: {e.msg}"
  | .invariantName x => s!"the loop invariant uses `{x}`, which isn't a local here"
  | .contractNotBefore => "a contract must come just before its function"
  | .twoContracts => "a function has only one contract"
  | .annotNotInvariant => "an annotation in a function must be a `loop invariant`, just before its loop"
  | .voidResult f => s!"`{f}` is `void`: its contract can't use `\\result`"
  | .contract e => s!"the contract can't be read: {e.msg}"
  | .noGroup => "internal error: no group of functions to order"
  | .definedTwice f => s!"`{f}` is defined twice"
  | .externUndefined x => s!"`{x}` is declared `extern`, but no file of the program defines it"

end Diva
