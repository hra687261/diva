import Diva.Oracle.ContractOracle

/-!
# Rust ports of C functions for `diva port` (untrusted)

An LLM writes the Rust version of a function. `equiv` proves with Lean that the Rust
function gives the same results as the original. If Lean rejects the proof, the LLM is
asked again, with Lean's errors.

Untrusted: Lean checks each answer (`Equiv`).
-/

namespace Diva.PortOracle

/-- The question: port the function `fn` of `src`, in the language `l`, to Rust.
    `previous`: the previous answer, and why it was rejected. -/
def prompt (l : Lang) (src : SourceMap) (fn : String) (previous : Option (String × String)) :
    String :=
  s!"{ContractOracle.intro l}

{ContractOracle.intro .rust}

Port the function `{fn}` of this program to Rust. Write a Rust file with the function
`{fn}`, its parameters in the same order, the functions that it calls, and `fn main() \{}`.
Give `{fn}` the same `requires` as the original. DIVA proves with Lean that, on the
arguments that satisfy the `requires`, neither function fails (an overflow is a failure)
and both give the same result.

{src.markdown}
{ContractOracle.prompt.rejected previous}
Answer with JSON only, in this format, with the whole Rust file:

  {(Lean.Json.mkObj [("rust", Lean.Json.str "fn f(x: i32) -> i32 { x }\n\nfn main() {}\n")]).compress}"

/-- The Rust file of an answer `{"rust": "..."}`. Any other answer is an error. -/
def rust (answer : String) : Except String String := do
  match (← Answer.json answer).getObjValAs? String "rust" with
  | .ok text => return text
  | .error _ => throw "the answer has no string `rust`"

/-- What `consult` gives: the rounds, the accepted Rust file if there is one, and why the
    last answer was rejected otherwise. -/
structure Outcome where
  log : List String
  rust : Option String
  errors : String := ""

/-- Ask `oracle` (with the question `ask previous`) for a Rust file until `check` accepts
    it, at most `rounds` times. `check text` gives `none` if Lean proves the port right.
    Otherwise it gives why: short lines for the log, then Lean's errors. -/
def consult [Monad m] (oracle : String → m String)
    (check : String → m (Option (List String × String)))
    (ask : Option (String × String) → String) (rounds : Nat) : m Outcome :=
  go rounds 1 none []
where
  go : Nat → Nat → Option (String × String) → List String → m Outcome
    | 0, _, previous, log => return { log, rust := none, errors := (previous.map (·.2)).getD "" }
    | k + 1, i, previous, log => do
      let answer ← oracle (ask previous)
      match rust answer with
      | .error msg =>
        go k (i + 1) (some (answer, msg))
          (log ++ [s!"round {i}: the answer of the oracle is wrong: {msg}"])
      | .ok text =>
        match ← check text with
        | none => return { log := log ++ [s!"round {i}: accepted"], rust := some text }
        | some (notes, errors) =>
          let lean := if errors.isEmpty then [] else ["Lean's errors:", errors]
          let why := "\n".intercalate (notes ++ lean)
          go k (i + 1) (some (answer, why))
            (log ++ [s!"round {i}: rejected"] ++ notes.map ("  " ++ ·))

end Diva.PortOracle
