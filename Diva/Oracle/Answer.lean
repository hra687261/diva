import Lean.Data.Json

/-!
# Answers of an LLM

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

end Diva.Answer
