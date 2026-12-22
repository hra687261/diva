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

/-- Why an answer isn't in the format. -/
inductive Error where
  | answer (e : Answer.Error)
  | noRust

/-- The text of `e`. -/
def Error.msg : Error → String
  | .answer e => e.msg
  | .noRust => "the answer has no string `rust`"

/-- The Rust file of an answer `{"rust": "..."}`. Any other answer is an error. -/
def rust (answer : String) : Except Error String := do
  match (← (Answer.json answer).mapError .answer).getObjValAs? String "rust" with
  | .ok text => return text
  | .error _ => throw .noRust

/-- Why an answer is rejected: it isn't in the format, or Lean doesn't prove the port,
    with the notes `notes` and Lean's `errors`. -/
inductive Reject (N : Type) where
  | format (e : Error)
  | check (notes : List N) (errors : String)

/-- The text of `r`. `lines` gives the lines of a note. -/
def Reject.msg (lines : N → List String) : Reject N → String
  | .format e => e.msg
  | .check notes errors =>
    let lean := if errors.isEmpty then [] else ["Lean's errors:", errors]
    "\n".intercalate (notes.flatMap lines ++ lean)

/-- A round of `consult`. -/
inductive Round (N : Type) where
  /-- The answer of round `i` isn't in the format. -/
  | wrong (i : Nat) (e : Error)
  | accepted (i : Nat)
  /-- The answer of round `i` is rejected, with the notes `notes`. -/
  | rejected (i : Nat) (notes : List N)

/-- The lines of `r`. `lines` gives the lines of a note. -/
def Round.lines (lines : N → List String) : Round N → List String
  | .wrong i e => [s!"round {i}: the answer of the oracle is wrong: {e.msg}"]
  | .accepted i => [s!"round {i}: accepted"]
  | .rejected i notes => s!"round {i}: rejected" :: (notes.flatMap lines).map ("  " ++ ·)

/-- What `consult` gives: the rounds, the accepted Rust file if there is one, and why the
    last answer was rejected otherwise. -/
structure Outcome (N : Type) where
  log : List (Round N)
  rust : Option String
  errors : Option (Reject N) := none

/-- Ask `oracle` (with the question `ask previous`) for a Rust file until `check` accepts
    it, at most `rounds` times. `check text` gives `none` if Lean proves the port right.
    Otherwise it gives why: notes for the log, then Lean's errors. `lines` gives the lines
    of a note, for the question. -/
def consult [Monad m] (lines : N → List String) (oracle : String → m String)
    (check : String → m (Option (List N × String)))
    (ask : Option (String × String) → String) (rounds : Nat) : m (Outcome N) :=
  go rounds 1 none []
where
  go : Nat → Nat → Option (String × Reject N) → List (Round N) → m (Outcome N)
    | 0, _, previous, log => return { log, rust := none, errors := previous.map (·.2) }
    | k + 1, i, previous, log => do
      let answer ← oracle (ask (previous.map fun (answer, why) => (answer, why.msg lines)))
      match rust answer with
      | .error e => go k (i + 1) (some (answer, .format e)) (log ++ [.wrong i e])
      | .ok text =>
        match ← check text with
        | none => return { log := log ++ [.accepted i], rust := some text }
        | some (notes, errors) =>
          go k (i + 1) (some (answer, .check notes errors)) (log ++ [.rejected i notes])

end Diva.PortOracle
