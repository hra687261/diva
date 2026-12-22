import Diva.Cli.Report
import Diva.AbsInt.Fact
import Diva.Frontend.Parser
import Diva.Oracle.Answer

/-!
# LLM oracle (untrusted)

The inferred hints can be too wide: if `f` always returns `-5` but the inference finds
`[-5, +∞]`, then `10 / f 0` may divide by zero. When the analysis finds a possible
failure, an LLM proposes better hints, in any domain `A`.

- `prompt`: the question. The program, where it may fail, the current hints, and why the
  previous answer was rejected.
- `parseFacts`: reads the JSON answer `{"facts": [{"about": "$f#0", "holds": "v <= -4"}]}`.
  `about` is a parameter `x` or the result `$f` of `f`. `holds` is a fact about `v`.
- `consult`: asks at most `rounds` times, until the program is safe.

Untrusted: the checker checks these hints like the inferred ones.
-/

namespace Diva.Oracle

open AbsInt Lean

variable {A : Type} [NumDomain A] [ToString A]

/-- Why an answer isn't in the format. -/
inductive Error where
  | answer (e : Answer.Error)
  | noFacts
  /-- A fact has no string `field`. -/
  | noField (field : String)
  | notKey (k : String)
  | notFormula (h : String)
  | fact (h : String) (e : Fact.Error)
  | sameName
  deriving BEq

/-- The text of `e`. -/
def Error.msg : Error → String
  | .answer e => e.msg
  | .noFacts => "the answer has no list `facts`"
  | .noField field => s!"a fact has no string `{field}`"
  | .notKey k => s!"`{k}` is not a parameter or a function result (`$f`) of the program"
  | .notFormula h => s!"`{h}` is not a formula"
  | .fact h e => s!"`{h}`: {e.msg}"
  | .sameName => "two facts are about the same name"

/-- One fact `{"about": key, "holds": formula}`, as a hint. `keys` are the hint keys of
    the program. `about` names one of them by its text (`HintKey.text`), such as `x#3`. -/
def parseFact (keys : List HintKey) (j : Json) : Except Error (HintKey × Flat A) := do
  let k ← (j.getObjValAs? String "about").mapError fun _ => .noField "about"
  let h ← (j.getObjValAs? String "holds").mapError fun _ => .noField "holds"
  let some key := keys.find? (·.text == k)
    | throw (.notKey k)
  let t ← (parseTerm h).mapError fun _ => .notFormula h
  let a ← (ofFact t).mapError (.fact h)
  return (key, a)

/-- The hints in an answer `{"facts": [...]}`. Any other answer is an error. `keys`
    are the hint keys of the program. -/
def parseFacts (keys : List HintKey) (answer : String) : Except Error (Hints A) := do
  let j ← (Answer.json answer).mapError .answer
  let fs ← (j.getObjValAs? (Array Json) "facts").mapError fun _ => .noFacts
  let H ← fs.toList.mapM (parseFact keys)
  if (H.map (·.1)).eraseDups.length != H.length then
    throw .sameName
  return H

/-- The hints `H`, one per line, as `diva hints` prints them. -/
def render (H : Hints A) : String :=
  "\n".intercalate (H.map fun (x, a) => s!"  {x} : {a}")

/-- Why an answer is rejected. -/
inductive Reject (A : Type) where
  | format (e : Error)
  /-- The checker rejects the facts `hints`. -/
  | checker (hints : Hints A)

/-- The text of `r`. -/
def Reject.msg : Reject A → String
  | .format e => s!"it isn't in the format: {e.msg}"
  | .checker hints => s!"the checker rejected these facts:\n{render hints}"

/-- `s` with two spaces at the start of each line. -/
private def indent (s : String) : String :=
  "\n".intercalate ((s.trimAsciiEnd.toString.splitOn "\n").map ("  " ++ ·))

/-- The question to the oracle about the program `e`. `fixed` are the hints of the
    previous answer, and `rejected` says why it was rejected (`none` in the first
    round). With `src`, the question also shows the source, and the places where the
    program may fail have their positions in it. `fuel` and `joins` are those of
    `Report.report`. `H`: the hints inferred with `fixed`. -/
def prompt (σ : AEnv A) (e : Expr) (fixed : Hints A) (rejected : Option (Reject A))
    (src : Option Source := none) (fuel : Option Nat := none)
    (joins : List Var := []) (H : Hints A := inferHints σ e fixed) : String :=
  let rejected := match rejected with
    | none => ""
    | some why => s!"\nYour previous answer was rejected: {why.msg}\n"
  let source := match src with
    | none => ""
    | some s => s!"The source, in `{s.sm.names}`:\n\n{indent s.sm.text}\n\n"
  let place (sp : Span) : String := match src with
    | none => ""
    | some s => s.sm.format sp
  let code (sp : Span) : String := match src with
    | none => ""
    | some s => s.sm.code sp
  let loc := (src.map (·.loc)).getD default
  let positions := if src.isSome then " (`file:line:col-col`, lines and columns from 1)" else ""
  s!"DIVA, a verifier for a small ML-like language, can't prove that this program never
fails (division by zero, failed `assert`, type error).

{source}The program as DIVA reads it (each name is followed by `#` and a number that makes it
unique):

  {@ppExpr Var ⟨Var.text⟩ e}

Where it may fail{positions}:

{"\n".intercalate (((Report.report σ e fixed loc (fuel := fuel) (joins := joins) (H := H)).lines place code (fun _ => [])).map ("  " ++ ·))}

What DIVA knows about the values (`x` is the parameter `x`, `$f` is the result of the
function `f`):

{render H}
{rejected}
Give facts about these values that rule out these failures. Each fact is checked: a
wrong one is rejected. If the program can really fail, give no fact.

Answer with JSON only, in this format:

  \{\"facts\": [\{\"about\": \"x#3\", \"holds\": \"0 <= v && v < 10\"}, \{\"about\": \"$g#2\", \"holds\": \"v = 7\"}]}

`about` is one of the names above. `holds` is a formula about the value, named `v`:
comparisons of `v` with an integer (`=`, `<>`, `<`, `<=`, `>`, `>=`), joined by `&&`."

/-- One round: the hints proposed by the oracle, why its answer can't be read (if it
    can't), and whether the program is safe with the hints. -/
structure Round (A : Type) where
  hints : Hints A
  error : Option Error := none
  accepted : Bool

/-- Ask `oracle` for hints, at most `rounds` times, until the program `e` is safe with
    them. `σ` describes the free variables of `e`. `src` is the source of `e`, for the
    positions in the questions. `fuel` and `joins` are those of
    `Report.report`. Returns the rounds, and the hints inferred with the facts of the last
    one. If `e` is safe without hints, the oracle isn't asked. -/
def consult [Monad m] (oracle : String → m String) (σ : AEnv A) (e : Expr)
    (rounds : Nat := 3) (src : Option Source := none)
    (fuel : Option Nat := none) (joins : List Var := []) : m (List (Round A) × Hints A) :=
  let H₀ := inferHints σ e []
  if !mayFail H₀ σ e then return ([], H₀) else go H₀ rounds [] H₀ none
where
  /-- `H₀` and `H`: the hints inferred without facts, and with `fixed`. -/
  go (H₀ : Hints A) : Nat → (fixed H : Hints A) → Option (Reject A) → m (List (Round A) × Hints A)
    | 0, _, H, _ => return ([], H)
    | k + 1, fixed, H, rejected => do
      let answer ← oracle (prompt σ e fixed rejected src fuel joins H)
      match parseFacts (hintKeys e).eraseDups answer with
      | .error err =>
        let (rs, H') ← go H₀ k [] H₀ (some (.format err))
        return ({ hints := [], error := some err, accepted := false } :: rs, H')
      | .ok hints =>
        let H' := inferHints σ e hints
        if !mayFail H' σ e then return ([{ hints, accepted := true }], H')
        if hints.isEmpty then return ([{ hints, accepted := false }], H')
        let (rs, H'') ← go H₀ k hints H' (some (.checker hints))
        return ({ hints, accepted := false } :: rs, H'')

end Diva.Oracle
