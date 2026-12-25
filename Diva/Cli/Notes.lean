import Diva.Cli.Report
import Diva.Core.Interp
import Diva.AbsInt.ItvUnion
import Diva.Verify.Prove
import Diva.Oracle.SynthOracle
import Diva.Oracle.ProveOracle
import Diva.Oracle.Oracle
import Diva.Transform.Entries
import Diva.Transform.Equiv

/-!
# Notes (untrusted)

The messages of the commands, other than the diagnostics of `analyze` (`Reason`), and their
text (`Note.lines`). A note that shows code holds the program (`SourceMap`) to print it.
-/

namespace Diva

open AbsInt

/-- A step of `diva verify`, for its summary. -/
inductive Step where
  /-- The oracle wrote the code of the stubs `fs`. -/
  | stubsWritten (fs : List String)
  /-- The oracle wrote the contracts of `fs`. -/
  | contractsWritten (fs : List String)
  | invariantsWritten
  /-- What `analyze` finds, or `none` if it can't analyze the program. -/
  | analyzed (o : Option (Report.Outcome ItvUnion))
  | contractsProved
  | contractsNotProved
  deriving BEq

/-- The names `fs`, as `` `f`, `g` ``. -/
private def names (fs : List String) : String := ", ".intercalate (fs.map fun f => s!"`{f}`")

/-- The line of `s` in the summary. -/
def Step.text : Step → String
  | .stubsWritten fs => s!"the oracle wrote the code of {names fs}, and Lean proved it"
  | .contractsWritten fs => s!"the oracle wrote the contracts of {names fs}, and Lean proved them"
  | .invariantsWritten => "the oracle wrote the loop invariants that Lean needed, and Lean proved them"
  | .analyzed (some .safe) => "no runtime error is possible"
  | .analyzed (some .unprovedSafe) => "no runtime error found, but not proved: see the message of `analyze` above"
  | .analyzed _ => "the program may fail: see the messages of `analyze` above"
  | .contractsProved => "Lean proved that the functions meet their contracts"
  | .contractsNotProved => "Lean can't prove some contracts: see Lean's errors above"

/-- A message of a command. -/
inductive Note where
  /-- What `analyze` finds (`Report.report`), with the entry points `entries`. -/
  | analysis (sm : SourceMap) (o : Report.Outcome ItvUnion) (entries : List String := [])
  /-- The messages of `analyze` about calls that may break a `requires`. -/
  | brokenRequires (sm : SourceMap) (ms : List (Report.Msg ItvUnion))
  | parseError (sm : SourceMap) (e : SrcError)
  | runtimeError (k : Err)
  | outOfFuel
  | nothingToRun (l : Lang)
  /-- The function `f` (or the program, if `none`) has a loop without an invariant. -/
  | loopWithoutInvariant (f : Option Var)
  /-- The round `i` of `analyze --oracle`, with the hints proposed, or why the answer can't
      be read, and whether the hints are accepted. -/
  | oracleRound (i : Nat) (hints : Hints ItvUnion) (error : Option Oracle.Error) (accepted : Bool)
  /-- No certificate: the program may fail, or only the unproved analysis shows it can't. -/
  | noCertificate (fails : Bool)
  | proveError (e : Prove.Error)
  | entries (e : Entries.Error)
  | equiv (e : Equiv.Error)

  | proveRound (r : ProveOracle.Round)
  /-- A step of `spec`. -/
  | specEvent (e : ContractOracle.Event ContractOracle.Error ContractOracle.Change)
  /-- Why `spec` doesn't end with a proved program. -/
  | specFailure (f : ContractOracle.Failure ContractOracle.Error ContractOracle.Change)
  /-- A step of `synth`. -/
  | synthEvent (e : ContractOracle.Event SynthOracle.Error SynthOracle.Change)
  /-- Why `synth` doesn't end with a proved program. -/
  | synthFailure (f : ContractOracle.Failure SynthOracle.Error SynthOracle.Change)
  | equivMayDiffer (fn : String)
  | requiresDiffer
  /-- Lean can't prove the rule `r` of the loops of `equiv`. -/
  | equivRule (r : Equiv.Rule)
  | mayFailOrBreak (f : Var)
  /-- `f` may not meet the clause at `sp`. -/
  | mayNotMeet (sm : SourceMap) (f : Var) (sp : Span)
  | mayNotMeetEnsures (f : Var) (c : Expr)
  /-- An index that the clause of `f` at `sp` reads may be out of bounds. -/
  | indexMayBeOut (sm : SourceMap) (f : Var) (sp : Option Span)
  | proved
  | noFunction
  | nothingToSpec
  | oracleWroteAll
  | noStub (l : Lang)
  | stubNoContract (f : String)
  /-- The file `path` is written. -/
  | wrote (path : String)
  | certChecked
  | optChecked
  | equivChecked (fn : String)
  | equivNeedsFn
  | portNeedsFn
  | needsOracle (cmd : String)
  | oracleTimeout (cmd : String) (seconds : Nat)
  | oracleExit (cmd : String) (code : UInt32)
  /-- A log line: the oracle `cmd` gets its question `n`. -/
  | askingOracle (cmd : String) (n : Nat)
  /-- A log line: Lean checks the file `path`. -/
  | runningLean (path : String)
  /-- A log line: Lean rejects the proof, and each clause is checked. -/
  | checkingClauses
  | cantReadRust (msg : String)
  | severalFiles
  | verifyNeedsFile
  | summary (steps : List Step)
  deriving BEq

/-- The lines of `n`. This is the only place where a note becomes text. -/
def Note.lines : Note → List String
  | .analysis sm o es => o.lines sm.format sm.code sm.excerpt es
  | .brokenRequires sm ms => Report.lines sm.format sm.code sm.excerpt ms
  | .parseError sm e => sm.errorLines e
  | .runtimeError k => [s!"runtime error: {ppErr k}"]
  | .outOfFuel => ["out of fuel"]
  | .nothingToRun l => [l.nothingToRun]
  | .loopWithoutInvariant f =>
    let what := match f with
      | some f => s!"`{f}`"
      | none => "the program"
    [s!"{what} has a loop without an invariant: `prove` uses the invariant `True`"]
  | .oracleRound i hints error accepted =>
    [s!"round {i + 1}: the oracle proposes"] ++
      (match error with
       | some e => [s!"  an answer that isn't in the format: {e.msg}"]
       | none => if hints.isEmpty then ["  nothing"] else hints.map fun (x, a) => s!"  {x} : {a}") ++
      [if accepted then "accepted" else "rejected"]
  | .noCertificate fails =>
    let why := if fails then "the program may fail" else Report.unprovedParts
    [s!"{why}, so there is no certificate (see `diva analyze`)"]
  | .proveError e => [e.msg]
  | .entries e => [e.msg]
  | .equiv e => [e.msg]

  | .equivRule r => [r.msg]
  | .proveRound r => r.lines
  | .specEvent e => e.lines
  | .specFailure f => [f.msg]
  | .synthEvent e => e.lines
  | .synthFailure f => [f.msg]
  | .equivMayDiffer fn => [s!"`{fn}` may fail or give different results in the two programs"]
  | .requiresDiffer => ["the `requires` of the two programs differ"]
  | .mayFailOrBreak f => [s!"`{f}` may fail, or break a `requires` or a loop invariant"]
  | .mayNotMeet sm f sp => s!"{sm.format sp}: `{f}` may not meet `{sm.code sp}`" :: sm.excerpt sp
  | .mayNotMeetEnsures f c => [s!"`{f}` may not meet `ensures {condText c}`"]
  | .indexMayBeOut sm f (some sp) =>
    s!"{sm.format sp}: an index of `{sm.code sp}` may be out of bounds, in `{f}`" :: sm.excerpt sp
  | .indexMayBeOut _ f none => [s!"an index of an `ensures` of `{f}` may be out of bounds"]
  | .proved =>
    ["checked by Lean: the functions meet their contracts, and the top-level expressions don't fail"]
  | .noFunction => ["the program has no function"]
  | .nothingToSpec => ["no function needs a contract, and no loop needs an invariant: use `diva prove`"]
  | .oracleWroteAll => ["", "warning: the oracle wrote all the contracts. Read them to know what is proved."]
  | .noStub l =>
    [s!"no function to write: write a function whose body is `{SynthOracle.stubBody l}`, with a contract"]
  | .stubNoContract f => [s!"the stub `{f}` has no contract"]
  | .wrote path => [s!"wrote {path}"]
  | .certChecked => ["certificate checked by Lean: the program never fails"]
  | .optChecked => ["certificate checked by Lean: the optimised program is equivalent to the program"]
  | .equivChecked fn => [s!"checked by Lean: `{fn}` gives the same results in both programs"]
  | .equivNeedsFn => ["`equiv` needs the function to compare: `--fn f`"]
  | .portNeedsFn => ["`port` needs the function to port: `--fn f`"]
  | .needsOracle cmd => [s!"`{cmd}` needs `--oracle CMD`"]
  | .oracleTimeout cmd seconds => [s!"the oracle `{cmd}` didn't answer within {seconds} seconds"]
  | .oracleExit cmd code => [s!"the oracle `{cmd}` exited with code {code}"]
  | .askingOracle cmd n => [s!"asking the oracle `{cmd}` (question {n})"]
  | .runningLean path => [s!"running Lean on {path}"]
  | .checkingClauses => ["the proof failed: checking each clause"]
  | .cantReadRust msg => [s!"DIVA can't read the Rust file: {msg}"]
  | .severalFiles => ["a program of several files is written over its files: `-o` only takes `-`"]
  | .verifyNeedsFile => ["`diva verify --oracle` writes the program: give a file, or `-o FILE`"]
  | .summary steps => ["", "summary:"] ++ steps.map fun s => s!"  {s.text}"

/-- The text of `n`, on one string. -/
def Note.text (n : Note) : String := "\n".intercalate n.lines

/-- A line of what a command prints: a note, or data (a program, a Lean file, a hint, a
    value), which is already text. -/
inductive Line where
  | note (n : Note)
  | data (s : String)
  deriving BEq

/-- The text of `l`. -/
def Line.lines : Line → List String
  | .note n => n.lines
  | .data s => [s]

instance : Coe Note Line := ⟨.note⟩

end Diva
