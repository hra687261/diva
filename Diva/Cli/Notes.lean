import Diva.Cli.Report
import Diva.Core.Interp
import Diva.AbsInt.ItvUnion
import Diva.Verify.Prove
import Diva.Oracle.SynthOracle

/-!
# Notes (untrusted)

The messages of the commands, other than the diagnostics of `analyze` (`Reason`), and their
text (`Note.lines`). A note that shows code holds the program (`SourceMap`) to print it.
-/

namespace Diva

open AbsInt

/-- A message of a command. -/
inductive Note where
  /-- What `analyze` finds (`Report.report`). -/
  | analysis (sm : SourceMap) (o : Report.Outcome ItvUnion)
  | parseError (sm : SourceMap) (e : SrcError)
  | runtimeError (k : Err)
  | outOfFuel
  | nothingToRun (l : Lang)
  /-- The function `f` (or the program, if `none`) has a loop without an invariant. -/
  | loopWithoutInvariant (f : Option Var)
  /-- The round `i` of `analyze --oracle`, with the hints proposed, or why the answer can't
      be read, and whether the hints are accepted. -/
  | oracleRound (i : Nat) (hints : Hints ItvUnion) (error : Option String) (accepted : Bool)
  /-- No certificate: the program may fail, or only the unproved analysis shows it can't. -/
  | noCertificate (fails : Bool)
  | proveError (e : Prove.Error)
  /-- An error of `--entry`. -/
  | entries (msg : String)
  /-- An error of `equiv`. -/
  | equiv (msg : String)
  /-- An error of an oracle. -/
  | oracle (msg : String)
  | equivMayDiffer (fn : String)
  | requiresDiffer
  /-- What a function of the file of `equiv` that Lean rejects means. -/
  | equivNote (s : String)
  | mayFailOrBreak (f : Var)
  /-- `f` may not meet the clause at `sp`. -/
  | mayNotMeet (sm : SourceMap) (f : Var) (sp : Span)
  | mayNotMeetEnsures (f : Var) (c : Expr)
  | proved
  | noFunction
  | nothingToSpec
  | oracleWroteAll
  | noStub (l : Lang)
  | stubNoContract (f : String)

/-- The lines of `n`. This is the only place where a note becomes text. -/
def Note.lines : Note → List String
  | .analysis sm o => o.lines sm.format sm.code sm.excerpt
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
       | some msg => [s!"  an answer that isn't in the format: {msg}"]
       | none => if hints.isEmpty then ["  nothing"] else hints.map fun (x, a) => s!"  {x} : {a}") ++
      [if accepted then "accepted" else "rejected"]
  | .noCertificate fails =>
    let why := if fails then "the program may fail" else Report.unprovedParts
    [s!"{why}, so there is no certificate (see `diva analyze`)"]
  | .proveError e => [e.msg]
  | .entries msg | .equiv msg | .oracle msg | .equivNote msg => [msg]
  | .equivMayDiffer fn => [s!"`{fn}` may fail or give different results in the two programs"]
  | .requiresDiffer => ["the `requires` of the two programs differ"]
  | .mayFailOrBreak f => [s!"`{f}` may fail, or break a `requires` or a loop invariant"]
  | .mayNotMeet sm f sp => s!"{sm.format sp}: `{f}` may not meet `{sm.code sp}`" :: sm.excerpt sp
  | .mayNotMeetEnsures f c => [s!"`{f}` may not meet `ensures {condText c}`"]
  | .proved =>
    ["checked by Lean: the functions meet their contracts, and the top-level expressions don't fail"]
  | .noFunction => ["the program has no function"]
  | .nothingToSpec => ["no function needs a contract, and no loop needs an invariant: use `diva prove`"]
  | .oracleWroteAll => ["", "warning: the oracle wrote all the contracts. Read them to know what is proved."]
  | .noStub l =>
    [s!"no function to write: write a function whose body is `{SynthOracle.stubBody l}`, with a contract"]
  | .stubNoContract f => [s!"the stub `{f}` has no contract"]

/-- A line of what a command prints: a note, or data (a program, a Lean file, a hint, a
    value), which is already text. -/
inductive Line where
  | note (n : Note)
  | data (s : String)

/-- The text of `l`. -/
def Line.lines : Line → List String
  | .note n => n.lines
  | .data s => [s]

instance : Coe String Line := ⟨.data⟩
instance : Coe Note Line := ⟨.note⟩

/-- Two lines are the same if they print the same. -/
instance : BEq Line := ⟨fun a b => a.lines == b.lines⟩

end Diva
