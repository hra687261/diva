import Diva.Verify.Prove
import Diva.Oracle.Answer
import Diva.Oracle.ParseProof

/-!
# LLM proofs for `diva prove` (untrusted)

When Lean rejects the proof of `f_body`, an LLM writes another one.

- `failing`: the proof obligations that Lean rejects, from its errors.
- `prompt`: the file, the proof obligation, and Lean's errors.
- `parseProof`: reads the JSON answer `{"proof": ["simp", "omega"]}`, one tactic per line.
- `check` (`ParseProof.check`): rejects a proof that isn't only tactics, or uses a keyword
  such as `sorry`, `native_decide`, `set_option`, `run_tac`.
- `lean` (`CheckFile.run`): checks the file and the axioms of its theorems, which catches
  what `check` misses, such as `exact sorryAx _ false`.
- `consult`: asks at most `rounds` times, until Lean accepts the file.

Untrusted: `diva prove` writes the statements, so the LLM's proofs can't change what is
proved.
-/

namespace Diva.ProveOracle

/-- The line numbers of Lean's errors: the lines `file:line:col: error...`. -/
def errorLines (errors : String) : List Nat :=
  (errors.splitOn "\n").filterMap fun l =>
    if (l.splitOn ": error").length < 2 then none
    else match l.splitOn ":" with
      | _ :: n :: _ => n.toNat?
      | _ => none

/-- The line of the file where the message of Lean that starts with the line `l` is, if
    `l` starts a message: `file:line:col: ...`. -/
def messageLine (l : String) : Option Nat :=
  match l.splitOn ":" with
  | _ :: n :: c :: _ => if c.toNat?.isSome then n.toNat? else none
  | _ => none

/-- The messages of `errors` at the lines of the file up to `last`. A message is its first
    line `file:line:col: ...`, and the lines after it, up to the next message. -/
def errorsUpTo (errors : String) (last : Nat) : String :=
  let step (acc : Bool × List String) (l : String) : Bool × List String :=
    let (keep, kept) := acc
    match messageLine l with
    | some n => if n ≤ last then (true, kept ++ [l]) else (false, kept)
    | none => if keep then (true, kept ++ [l]) else (false, kept)
  "\n".intercalate ((errors.splitOn "\n").foldl step (true, [])).2

/-- The names of the theorems of the text `file` that contain an error of `errors`. An error
    belongs to the last line `theorem ...` before it. -/
def namesWithErrors (file errors : String) : List String :=
  let lines := (file.splitOn "\n").zipIdx
  let names := (errorLines errors).filterMap fun n =>
    let before := lines.filter fun (l, i) => i + 1 ≤ n && l.startsWith "theorem "
    before.getLast?.map fun (l, _) => ((l.drop 8).toString.splitOn " ").headD ""
  names.eraseDups

/-- The theorems of the file `o` of `diva prove` that contain an error of `errors`. -/
def withErrors (o : Prove.Output) (errors : String) : List Prove.Thm :=
  o.named (namesWithErrors o.text errors)

/-- The functions of the file `o` whose proof obligation (`f_body`) contains an error of
    `errors`. -/
def failing (o : Prove.Output) (errors : String) : List Var :=
  (withErrors o errors).filterMap fun | .body f => some f | _ => none

/-- Why an answer isn't in the format. -/
inductive Error where
  | answer (e : Answer.Error)
  | noProof
  | emptyProof
  deriving BEq

/-- The text of `e`. -/
def Error.msg : Error → String
  | .answer e => e.msg
  | .noProof => "the answer has no list of lines `proof`"
  | .emptyProof => "the proof is empty"

/-- The proof in an answer `{"proof": [line, ...]}`: the lines, one tactic per line.
    Any other answer is an error. -/
def parseProof (answer : String) : Except Error String := do
  let j ← (Answer.json answer).mapError .answer
  let lines ← (j.getObjValAs? (Array String) "proof").mapError fun _ => .noProof
  if lines.all (·.trimAscii.isEmpty) then throw .emptyProof
  return "\n".intercalate lines.toList

/-- Why an answer is rejected before Lean checks it. -/
inductive Reject where
  | format (e : Error)
  | check (r : ParseProof.Reject)

/-- The text of `r`. -/
def Reject.msg : Reject → String
  | .format e => s!"it isn't in the format: {e.msg}"
  | .check r => r.msg

/-- The question to the oracle: write a proof of the theorem `name` of `file`, which
    Lean rejects with `errors`. `rejected` says why the previous answer was rejected,
    if it was rejected before Lean checked it. -/
def prompt (file name errors : String) (rejected : Option Reject) : String :=
  let rejected := match rejected with
    | none => ""
    | some why => s!"\nYour previous answer was rejected: {why.msg}\n"
  s!"DIVA wrote this Lean 4 file to prove that functions in a small ML-like language
meet their contracts.
Lean rejects the proof of `{name}`.

The file:

```lean
{file}
```

Lean's errors:

{errors}
{rejected}
Write a new proof of `{name}`: the tactics after `:= by`. Only Lean's core library
is available (no Mathlib). The proof can't use `sorry`, `stop`, `native_decide`,
`set_option`, `run_tac`, `by_elab` or `unsafe`. It must be tactics only.

Answer with JSON only, in this format, with one tactic per line:

  \{\"proof\": [\"intro x hx\", \"simp [f_fn]\", \"omega\"]}

Keep the indentation of nested tactics in the lines, such as `  omega` after `·`."

/-- A round of `consult`. -/
inductive Round where
  /-- The answer of round `i` isn't in the format. -/
  | badFormat (i : Nat) (e : Error)
  /-- In round `i`, the oracle proposes `proof` for the theorem `name`. `rejected` says
      why it is rejected before Lean checks it, if it is. -/
  | proposes (i : Nat) (name proof : String) (rejected : Option ParseProof.Reject)
  deriving BEq

/-- The lines of `r`. -/
def Round.lines : Round → List String
  | .badFormat i e => [s!"round {i}: the answer of the oracle isn't in the format: {e.msg}"]
  | .proposes i name proof rejected =>
    s!"round {i}: the oracle proposes a proof of `{name}`" :: (proof.splitOn "\n").map ("  " ++ ·) ++
      (rejected.map fun r => s!"rejected: {r.msg}").toList

/-- What `consult` gives: the rounds, and Lean's errors on the last file, or `none` if
    Lean accepts it. -/
structure Outcome where
  log : List Round
  errors : Option String

/-- Write the file of `diva prove` for the program `items`, and check it with `lean`
    (`none`: accepted, or Lean's errors). If Lean rejects the proof of a proof obligation,
    ask `oracle` for another one, at most `rounds` times. `check` says why a proof from
    `oracle` can't be used, or gives `none` if it can. -/
def consult [Monad m] (l : Lang) (oracle : String → m String) (lean : String → m (Option String))
    (check : String → Option ParseProof.Reject) (items : List Item) (rounds : Nat) :
    ExceptT Prove.Error m Outcome :=
  go rounds 1 [] [] none
where
  go : Nat → Nat → List (Var × String) → List Round → Option Reject →
      ExceptT Prove.Error m Outcome
    | k, i, proofs, log, rejected => do
      let out ← liftExcept (Prove.file items proofs (l := l))
      let some errors ← (lean out.text : m _) | return ⟨log, none⟩
      match failing out errors, k with
      | f :: _, k + 1 => do
        let name := (Prove.Thm.body f).text
        let answer ← (oracle (prompt out.text name errors rejected) : m _)
        match parseProof answer with
        | .error e => go k (i + 1) proofs (log ++ [.badFormat i e]) (some (.format e))
        | .ok proof =>
          let why := check proof
          let log := log ++ [.proposes i name proof why]
          match why with
          | none =>
            let proof := "\n".intercalate ((proof.splitOn "\n").map ("  " ++ ·))
            go k (i + 1) ((f, proof) :: proofs) log none
          | some why => go k (i + 1) proofs log (some (.check why))
      | _, _ => return ⟨log, some errors⟩
  liftExcept {α} : Except Prove.Error α → ExceptT Prove.Error m α
    | .ok a => pure a
    | .error e => throw e

end Diva.ProveOracle
