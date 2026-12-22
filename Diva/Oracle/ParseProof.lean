import Lean

/-!
# Checking a proof from an LLM with Lean's parser (untrusted)

`diva prove` writes a proof from an LLM after `:= by`. Before that, `check` parses
the proof with Lean's parser, in the environment of the file (`Diva.Wp` and the
tactics it has). The proof must be only tactics, so it can't end the `by` block and
add commands to the file, such as a `def` that changes what a theorem states. Then
`check` looks for the keywords of `forbidden` in the parsed proof.

TODO: this might be too strict, have better rejection criteria.
-/

namespace Diva.ParseProof

open Lean

/-- The keywords and names that a proof from the oracle can't contain. Each one could
    make Lean accept a false theorem, or run code.

    TODO: investigate if it would not be better to have a list of allowed tacticts
    Ideally we'd like to be as expressive as possible without making mistakes.
    -/
def forbidden : Std.HashSet String := Std.HashSet.ofList
  ["sorry", "admit", "stop", "native_decide",
    -- prove any goal, or trust compiled code instead of the kernel. These words are
    -- redundant: the axiom check (`CheckFile.run`) catches them too, but only after
    -- Lean checks the file. Here they are rejected before that, with a clear error
    -- message.
   "set_option",
    -- could turn off checks, such as `debug.skipKernelTC`
   "run_tac", "by_elab", "unsafe"]
    -- run code while Lean checks the file

/-- The keywords and the parts of the names in `stx`. `Lean.Elab.foo` gives `Lean`,
    `Elab` and `foo`. Comments and strings are not in `stx`, so they are not checked. -/
partial def words : Syntax → List String
  | .atom _ s => [s]
  | .ident _ _ n _ => n.components.map toString
  | .node _ _ args => args.toList.flatMap words
  | .missing => []

/-- Why a proof can't be used. -/
inductive Reject where
  /-- It isn't only tactics, with the error of Lean's parser. -/
  | notTactics (msg : String)
  /-- It uses the forbidden word `w`. -/
  | uses (w : String)
  deriving BEq

/-- The text of `r`. -/
def Reject.msg : Reject → String
  | .notTactics msg => s!"it isn't only tactics: {msg}"
  | .uses w => s!"it uses `{w}`"

/-- Why the proof `proof` (tactics, one per line) can't be used, or `none` if it can.
    It is parsed as it is written in the file: after `by`, with each line indented
    by 2 spaces. `env` gives the tactics that the parser knows. -/
def check (env : Environment) (proof : String) : Option Reject :=
  let text := "by\n" ++ "\n".intercalate ((proof.splitOn "\n").map ("  " ++ ·))
  match Parser.runParserCategory env `term text "<proof>" with
  | .error msg => some (.notTactics msg)
  | .ok stx => ((words stx).find? forbidden.contains).map .uses

end Diva.ParseProof
