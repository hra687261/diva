import Lean.Data.Json

/-!
# Answers of an LLM (untrusted)

Every answer of an LLM to DIVA is in JSON, in a format that the question gives.
DIVA reads the answer and checks it before using it. Any other answer is rejected.
-/

namespace Diva.Answer

open Lean

/-- The JSON value of `answer`. An answer with anything else around the JSON, such as
    text, is an error. -/
def json (answer : String) : Except String Json :=
  (Json.parse answer.trimAscii.toString).mapError fun _ => "the answer is not only JSON"

/-- The texts of an answer `{key: {"f": "text", "g": "text", ...}}`, by function name.
    Any other answer is an error. -/
def texts (key answer : String) : Except String (List (String × String)) := do
  let .obj kvs ← (← json answer).getObjVal? key | throw s!"`{key}` isn't an object"
  kvs.toList.mapM fun (f, v) => match v with
    | .str s => pure (f, s)
    | _ => throw s!"the value of `{f}` isn't a string"

/-- The texts of an answer under `key`, as in `texts`. An answer without `key` gives none. -/
def textsIfAny (key answer : String) : Except String (List (String × String)) := do
  match (← json answer).getObjVal? key with
  | .error _ => return []
  | .ok _ => texts key answer

/-- The lists of texts of an answer `{key: {"f": ["text", ...], ...}}`, by function name.
    An answer without `key` gives none. Any other answer is an error. -/
def lists (key answer : String) : Except String (List (String × List String)) := do
  let .ok v := (← json answer).getObjVal? key | return []
  let .obj kvs := v | throw s!"`{key}` isn't an object"
  kvs.toList.mapM fun (f, v) => do
    let .arr ts := v | throw s!"the value of `{f}` isn't a list"
    let strs ← ts.toList.mapM fun
      | .str s => pure s
      | _ => throw s!"a value in the list of `{f}` isn't a string"
    return (f, strs)

end Diva.Answer
