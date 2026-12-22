import Lean.Data.Json

/-!
# Answers of an LLM (untrusted)

Every answer of an LLM to DIVA is in JSON, in a format that the question gives.
DIVA reads the answer and checks it before using it. Any other answer is rejected.
-/

namespace Diva.Answer

open Lean

/-- What a JSON value of an answer must be. -/
inductive Shape where
  | object
  | string
  | strings
  deriving BEq

/-- The text of `s`. -/
def Shape.text : Shape → String
  | .object => "an object"
  | .string => "a string"
  | .strings => "a list of strings"

/-- Why an answer isn't in the format. -/
inductive Error where
  | notJson
  /-- The answer isn't a JSON object. -/
  | notTopObject
  | noKey (key : String)
  /-- The value of `key` isn't of the shape `s`. -/
  | notA (key : String) (s : Shape)
  deriving BEq

/-- The text of `e`. -/
def Error.msg : Error → String
  | .notJson => "the answer is not only JSON"
  | .notTopObject => "object expected"
  | .noKey key => s!"property not found: {key}"
  | .notA key s => s!"the value of `{key}` isn't {s.text}"

/-- The JSON value of `answer`. An answer with anything else around the JSON, such as
    text, is an error. -/
def json (answer : String) : Except Error Json :=
  (Json.parse answer.trimAscii.toString).mapError fun _ => .notJson

/-- The value of `key` in the JSON object `j`. -/
def field (j : Json) (key : String) : Except Error Json :=
  match j.getObj? with
  | .error _ => throw .notTopObject
  | .ok _ => (j.getObjVal? key).mapError fun _ => .noKey key

/-- The texts of an answer `{key: {"f": "text", "g": "text", ...}}`, by function name.
    Any other answer is an error. -/
def texts (key answer : String) : Except Error (List (String × String)) := do
  let .obj kvs ← field (← json answer) key | throw (.notA key .object)
  kvs.toList.mapM fun (f, v) => match v with
    | .str s => pure (f, s)
    | _ => throw (.notA f .string)

/-- The texts of an answer under `key`, as in `texts`. An answer without `key` gives none. -/
def textsIfAny (key answer : String) : Except Error (List (String × String)) := do
  match (← json answer).getObjVal? key with
  | .error _ => return []
  | .ok _ => texts key answer

/-- The lists of texts of an answer `{key: {"f": ["text", ...], ...}}`, by function name.
    An answer without `key` gives none. Any other answer is an error. -/
def lists (key answer : String) : Except Error (List (String × List String)) := do
  let .ok v := (← json answer).getObjVal? key | return []
  let .obj kvs := v | throw (.notA key .object)
  kvs.toList.mapM fun (f, v) => do
    let .arr ts := v | throw (.notA f .strings)
    let strs ← ts.toList.mapM fun
      | .str s => pure s
      | _ => throw (.notA f .strings)
    return (f, strs)

end Diva.Answer
