import Diva.Frontend.Parser
import Diva.Core.Interp
import Diva.AbsInt.ItvUnion
import Diva.Cli.Report
import Diva.Verify.Opt
import Diva.Verify.Cert
import Diva.Verify.Prove
import Diva.Verify.SpecOfHints
import Diva.Oracle.Oracle
import Diva.Transform.Entries
import Diva.Oracle.ProveOracle
import Diva.Oracle.ContractOracle
import Diva.Oracle.SynthOracle

/-!
# Command-line commands (untrusted)

Each command takes the source of a program and gives what `diva` prints. They are
pure functions, so that tests can check them. `Main` parses the arguments, reads
the file and prints.

- `run`: evaluate the program and print its value.
- `check`: say where the program may fail, or that it can't fail. With an oracle
  (`checkOracle`), if the check fails, an LLM is told where, and proposes hints.
- `opt`: print the optimised program. With `--cert` (`optCert`), print a Lean file
  stating that the optimised program is equivalent to the program.
- `hints`: print the hints inferred for the program, one per line.
- `cert`: print a certificate, a Lean file stating that the program can't fail.
- `prove`: print a Lean file stating that the functions meet their contracts. With an
  oracle (`proveOracle`), an LLM completes the proofs that Lean doesn't accept.
- `spec`: an LLM writes the contracts of the functions called by the functions with a
  contract (or of all the functions, if none has one), and Lean checks the file of `prove` (`specOracle`).
- `synth`: an LLM writes the code of the functions whose body is `assert false`, and
  Lean proves that it meets their contracts (`synthOracle`).

The commands that infer hints take `inference`: the settings of the inference
(`InferOptions`).
-/

namespace Diva.Commands

open AbsInt

/-- What a command prints: lines on the standard output, lines on the standard
    error, and the exit code. -/
structure Result where
  out : List String := []
  err : List String := []
  code : UInt32 := 0
  deriving Inhabited, BEq, Repr

/-- The error `e` of a frontend on the program `sm`, with its file, line and column. -/
def parseError (sm : SourceMap) (e : SrcError) : Result :=
  { err := sm.errorLines e, code := 1 }

/-- The result of `cmd` on the program that `read` reads in `sm`, or the error. -/
def withParse (sm : SourceMap) (cmd : Expr → Result) (read : Reader := parseItemsLoc) :
    Result :=
  match read.expr sm.text with
  | .ok e => cmd e
  | .error e => parseError sm e

/-- The program `items` has nothing to run: it has no top-level expression (the frontends
    make one of `main` in C and Rust), and its last item defines a function. -/
def nothingToRun (items : List Item) : Bool :=
  let defsFn : Item → Bool
    | .decl (.recFn ..) _ _ | .decl (.recAnd ..) _ _ | .decl (.val _ (.lam ..)) _ _ => true
    | _ => false
  let isExpr : Item → Bool
    | .expr .. => true
    | _ => false
  !items.any isExpr && (items.getLast?.map defsFn).getD false

/-- `diva run`: parse the program `sm`, in the language `l`, run it, and print the value
    it returns. If the run fails, or goes deeper than `fuel` (option `--fuel`), print why
    and exit with code 1. A program with nothing to run (`nothingToRun`) is an error. -/
def run (sm : SourceMap) (l : Lang := .diva)
    (read : Reader := parseItemsLoc) (fuel : Nat) : Result :=
  match read.items sm.text with
  | .error e => parseError sm e
  | .ok items =>
    if nothingToRun items then { err := [l.nothingToRun], code := 1 }
    else withParse sm (read := read) fun e =>
      match eval fuel [] [] e with
      | .ok v _ => { out := [toString v] }
      | .err k _ => { err := [s!"runtime error: {ppErr k}"], code := 1 }
      | .outOfFuel => { err := ["out of fuel"], code := 1 }

/-- `diva print`: parse the program `sm`, and print it as DIVA reads it: one expression,
    where the `requires` of the contracts are `assert`s. -/
def print (sm : SourceMap)
    (read : Reader := parseItemsLoc) : Result :=
  withParse sm (read := read) fun e =>
    { out := [toString e] }

/-- The program that `read` reads in `sm`, with a call of each entry point of `entries`,
    and the values of the arguments of these calls (`withEntries`). The values come from
    the types of the parameters, `types` (from the OCaml frontend). Also gives the join
    points of C (`Program.joins`). -/
def readEntries (read : Reader) (sm : SourceMap)
    (types : List TypeHint) (entries : List String) :
    Except Result (LExpr × AEnv ItvUnion × List Var) :=
  match read.program sm.text types with
  | .error e => .error (parseError sm e)
  | .ok p =>
    let ⟨e, l⟩ := p.lexpr
    match withEntries entries p.types p.next e l with
    | .ok (le, σ) => .ok (le, σ, p.joins)
    | .error msg => .error { err := [msg], code := 1 }

/-- `diva check`: parse the program `sm`, and print the places where the analysis
    says it may fail, with their positions in `sm` (see `Report.report`). Exit with
    code 0 if the program can't fail, and 1 if it may. Code 0 may come from the analysis
    of arrays, refs, exceptions and the elements of lists (`mayFailExt`), which isn't
    proved yet. The message then says so. The functions of `entries` are checked for all
    the arguments of their types (`readEntries`). With a fuel, the calls on literals are
    run (`Inline.expand`). -/
def check (sm : SourceMap)
    (read : Reader := parseItemsLoc) (types : List TypeHint := []) (entries : List String := [])
    (inference : InferOptions := {}) (fuel : Option Nat := none) : Result :=
  match readEntries read sm types entries with
  | .error r => r
  | .ok (⟨e, l⟩, σ, joins) =>
    let H := inferHints σ e (inference := inference)
    let msgs := Report.report σ e (l := l) (place := sm.format) (code := sm.code)
      (excerpt := sm.excerpt) (inference := inference) (fuel := fuel) (joins := joins)
    let fails := Report.mayFailUnproved σ e (inference := inference) (fuel := fuel) (joins := joins)
    { out := msgs, code := if mayFail H σ e && fails then 1 else 0 }

/-- The item has a loop without an invariant: a function of `info.loops` that
    has no entry in `info.invariants`. -/
def hasLoop (info : ItemInfo) : Bool :=
  info.loops.any fun (f, _) => (info.invariants.lookup f).isNone

/-- A line for each item of `src` that `prove` checks and that has a loop without an
    invariant: `prove` uses the invariant `True`, which is often not enough. `prove`
    checks the functions with a contract or with loop invariants, and the top-level
    expressions with loop invariants. `diva prove` prints the lines when Lean rejects its
    proofs. -/
def loopNotes (src : String) (read : Reader := parseItemsLoc) : List String :=
  let note (what : String) := s!"{what} has a loop without an invariant: `prove` uses the invariant `True`"
  match read.items src with
  | .error _ => []
  | .ok items => items.filterMap fun
    | .decl b sp info =>
      if (sp.isSome || !info.invariants.isEmpty) && hasLoop info then
        some (note s!"`{b.name}`")
      else none
    | .expr _ info =>
      if !info.invariants.isEmpty && hasLoop info then
        some (note "the program")
      else none

/-- The messages of `check` about the calls of the program `sm` that may break a
    `requires` (`Report.brokenRequires`), without the other messages of `check`.
    `diva prove` prints them when Lean rejects its proofs: such a call makes the proof
    of the top-level expressions fail. -/
def brokenRequires (sm : SourceMap)
    (read : Reader := parseItemsLoc) (types : List TypeHint := []) (inference : InferOptions := {})
    (fuel : Option Nat := none) : List String :=
  match readEntries read sm types [] with
  | .error _ => []
  | .ok (⟨e, l⟩, σ, joins) =>
    Report.brokenRequires σ e (l := l) (place := sm.format) (code := sm.code)
      (excerpt := sm.excerpt) (inference := inference) (fuel := fuel) (joins := joins)

/-- `diva check --oracle`: parse the program `sm`, and ask `oracle` for hints, at most
    `rounds` times, until the program is safe with them (`Oracle.consult`). Print each
    round, then what `check` prints with the last hints, with the positions in `sm`. -/
def checkOracle [Monad m] (oracle : String → m String) (rounds : Nat) (sm : SourceMap)
    (read : Reader := parseItemsLoc)
    (types : List TypeHint := []) (entries : List String := []) (inference : InferOptions := {})
    (fuel : Option Nat := none) : m Result :=
  match readEntries read sm types entries with
  | .error r => return r
  | .ok (⟨e, l⟩, σ, joins) => do
    let rs ← Oracle.consult oracle σ e rounds (if sm.files.isEmpty then none else some ⟨sm, l⟩) inference fuel joins
    let shown := rs.zipIdx.flatMap fun (r, i) =>
      [s!"round {i + 1}: the oracle proposes"] ++
        (match r.error with
         | some msg => [s!"  an answer that isn't in the format: {msg}"]
         | none =>
           if r.hints.isEmpty then ["  nothing"] else r.hints.map fun (x, a) => s!"  {x} : {a}") ++
        [if r.accepted then "accepted" else "rejected"]
    let fixed := (rs.getLast?.map (·.hints)).getD []
    let H := inferHints σ e fixed (inference := inference)
    let msgs := Report.report σ e fixed l (sm.format) (sm.code) inference fuel joins sm.excerpt
    let fails := Report.mayFailUnproved σ e fixed inference fuel joins
    return { out := shown ++ msgs, code := if mayFail H σ e && fails then 1 else 0 }

/-- `diva opt`: parse the program `sm`, optimise it using what the analysis knows
    about its values, and print the optimised program. With `infer`, each function
    without a contract first gets the contract that the analysis infers
    (`SpecOfHints.inferContracts`). Its `requires` is then checked at the start of the
    function, as for the contracts in the source. In the body, after that check, the
    optimiser knows the precondition. If the analysis proves that the program never
    fails, the checks (`assert`) are erased: they always hold. -/
def opt (sm : SourceMap) (infer : Bool := false)
    (read : Reader := parseItemsLoc) (inference : InferOptions := {}) : Result :=
  match read.items sm.text with
  | .error e => parseError sm e
  | .ok items =>
    let items := if infer then (SpecOfHints.inferContracts items inference).1 else items
    let e := Item.toExpr items
    let H := inferHints ([] : AEnv ItvUnion) e (inference := inference)
    { out := [toString (Opt.opt H (!mayFail H [] e) [] e)] }

/-- `diva opt --cert`: like `opt`, but print the certificate of the optimisation
    (`Cert.optCertificate`): a Lean file stating that the program and its optimised
    version are equivalent. -/
def optCert (sm : SourceMap) (infer : Bool := false)
    (read : Reader := parseItemsLoc) (inference : InferOptions := {}) : Result :=
  match read.items sm.text with
  | .error e => parseError sm e
  | .ok items =>
    let items := if infer then (SpecOfHints.inferContracts items inference).1 else items
    let e := Item.toExpr items
    { out := [Cert.optCertificate (inferHints ([] : AEnv ItvUnion) e (inference := inference)) e] }

/-- `diva hints`: parse the program `sm`, infer its hints, and print them, one per
    line, as `name : values`. A hint gives the values that a function parameter can
    take, or that a function can return: `$f` is the result of the function `f`.
    Each name is followed by `#` and its id, which makes it unique (`HintKey.text`).
    With `entries`, as for `check`. -/
def hints (sm : SourceMap)
    (read : Reader := parseItemsLoc) (types : List TypeHint := []) (entries : List String := [])
    (inference : InferOptions := {}) : Result :=
  match readEntries read sm types entries with
  | .error r => r
  | .ok (⟨e, _⟩, σ, _) =>
    let H := inferHints σ e (ext := true) (inference := inference)
    { out := H.map fun (x, a) => s!"{x} : {a}" }

/-- `diva cert`: parse the program `sm`, and print its certificate
    (`Cert.certificate`): a Lean file stating that the program never fails, with the
    hints inferred for it. If the analysis says that the program may fail, there is
    no certificate: print why and exit with code 1. -/
def cert (sm : SourceMap)
    (read : Reader := parseItemsLoc) (inference : InferOptions := {}) (fuel : Option Nat := none) : Result :=
  withParse sm (read := read) fun e =>
    let H := inferHints ([] : AEnv ItvUnion) e (inference := inference)
    match Cert.certificate H e with
    | some c => { out := [c] }
    | none =>
      let fails := Report.mayFailUnproved ([] : AEnv ItvUnion) e (inference := inference) (fuel := fuel)
      let why := if fails then "the program may fail"
        else Report.unprovedParts
      { err := [s!"{why}, so there is no certificate (see `diva check`)"], code := 1 }

/-- The items of `src` for `prove`, and the functions whose contract the analysis inferred
    (`SpecOfHints`, with `infer`). -/
def proveItems (src : String) (infer : Bool) (read : Reader) (inference : InferOptions) :
    Except SrcError (List Item × List Var) := do
  let p ← read.program src
  let items := p.items.map (·.1)
  let (items, inferred) := if infer then SpecOfHints.inferContracts items inference else (items, [])
  let items := if infer then SpecOfHints.inferInvariants items p.next inference else items
  return (items, inferred)

/-- `diva prove`: parse the program `sm`, and print the Lean file (`Prove.file`) that
    states and proves that its functions meet their contracts. If the program doesn't
    parse, has no contract, or has a contract that isn't supported, print why and exit
    with code 1. With `infer`, each function without a contract gets the contract that
    the analysis infers (`SpecOfHints.inferContracts`), and each loop without a
    `loop invariant` gets the intervals that the analysis infers for its locals
    (`SpecOfHints.inferInvariants`). -/
def prove (l : Lang) (sm : SourceMap) (infer : Bool := false)
    (read : Reader := parseItemsLoc) (inference : InferOptions := {}) : Result :=
  match proveItems sm.text infer read inference with
  | .error e => parseError sm e
  | .ok (items, inferred) =>
    match Prove.file items (inferred := inferred) (l := l) with
    | .ok o => { out := [o.text] }
    | .error msg => { err := [msg], code := 1 }

/-- When Lean rejects the file of `prove` with `errors`: the file of the
    `Prove.clauseChecks` of the functions whose proof fails. -/
def clauseFile (src errors : String) (infer : Bool := false)
    (read : Reader := parseItemsLoc) (inference : InferOptions := {}) : Option Prove.Output :=
  match proveItems src infer read inference with
  | .error _ => none
  | .ok (items, inferred) => do
    let o ← (Prove.file items (inferred := inferred)).toOption
    let failing := ProveOracle.failing o errors
    if failing.isEmpty then none
    (Prove.fileWithChecks items (inferred := inferred) (diagnose := failing)).toOption

/-- The parts of the contracts that Lean can't prove, from its `errors` on the file
    `o` of `clauseFile`. -/
def clauseMessages (sm : SourceMap) (o : Prove.Output) (errors : String) :
    List String :=
  let checks := o.checks
  let thms := ProveOracle.withErrors o errors
  let failed := checks.filter (thms.contains ·.thm)
  (checks.map (·.fn)).eraseDups.flatMap fun f =>
    let mine := failed.filter (·.fn == f)
    if mine.any (·.clause.isNone) then [s!"`{f}` may fail, or break a `requires` or a loop invariant"]
    else mine.flatMap fun c => (c.clause.map fun
      | (_, some sp) => s!"{sm.format sp}: `{f}` may not meet `{sm.code sp}`" :: sm.excerpt sp
      | (t, none) => [s!"`{f}` may not meet `ensures {condText (t.toExpr)}`"]).getD []

/-- `diva prove --oracle`: build the Lean file of `sm` (`Prove.file`) and check it with
    `lean`. Each proof that Lean doesn't accept is replaced by one from `oracle`, with
    at most `rounds` questions in all (`ProveOracle.consult`). `check` says why a proof
    from `oracle` can't be used (see `ParseProof.check`).
    Exit with code 1 if Lean doesn't accept the last file. -/
def proveOracle [Monad m] (l : Lang) (oracle : String → m String) (lean : String → m (Option String))
    (check : String → Option String) (rounds : Nat) (sm : SourceMap)
    (read : Reader := parseItemsLoc) : m Result := do
  match read.items sm.text with
  | .error e => return parseError sm e
  | .ok items =>
    match ← (ProveOracle.consult l oracle lean check items rounds).run with
    | .error msg => return { err := [msg], code := 1 }
    | .ok ⟨log, none⟩ => return { out := log ++ ["checked by Lean: the functions meet their contracts, and the top-level expressions don't fail"] }
    | .ok ⟨log, some errors⟩ => return { out := log, err := [errors], code := 1 }

/-- `diva spec --oracle`: ask `oracle` for the missing contracts of `sm`
    (`ContractOracle.consult`), and print each round.
    - `lean`: Lean's errors on the file of `prove`, or `none`.
    - `lang`: the language of `sm`.
    - `reread`: reads the edited program, in the language of `sm`. It has the files of
      `sm`.
    - `save`: saves the accepted program, and gives the lines to print. By default, the
      program.
    Exit code 1 if a function is left without a contract, or if Lean can't prove the
    program. -/
def specOracle [Monad m] (oracle : String → m String) (lean : String → m (Option String))
    (rounds : Nat) (sm : SourceMap)
    (read : Reader := parseItemsLoc)
    (lang : Lang := .diva)
    (reread : SourceMap → m (Except String (List Src.Item × List Item)) :=
      fun sm => pure ((parseItemsLoc.both sm.text).mapError sm.error))
    (save : SourceMap → m (List String) := fun sm => pure ["", sm.text]) : m Result := do
  match read sm.text with
  | .error e => return parseError sm e
  | .ok located =>
    let items ← match programOf located with
      | .ok p => pure (p.items.map (·.1))
      | .error e => return parseError sm e
    if (ContractOracle.toSpecify items).isEmpty && (ContractOracle.withLoopsToFill located items).isEmpty then
      let msg := if ContractOracle.noContract items then "the program has no function"
        else "no function needs a contract, and no loop needs an invariant: use `diva prove`"
      return { err := [msg], code := 1 }
    let r ← ContractOracle.consult lang oracle lean reread sm located items rounds
    match r.program with
    | some prog =>
      let warning := if ContractOracle.noContract items then
          ["", "warning: the oracle wrote all the contracts. Read them to know what is proved."]
        else []
      let out := r.log ++ warning ++ (← save prog)
      if r.complete then return { out } else return { out, err := [r.errors], code := 1 }
    | none =>
      if r.complete then return { out := r.log }
      else return { out := r.log, err := [r.errors], code := 1 }

/-- `diva synth --oracle`: ask `oracle` for the bodies of the stubs of `sm`, the
    functions `let f x = assert false` (`SynthOracle.consult`), and print each round.
    `lean`, `lang`, `reread` and `save` are as in `specOracle`. Exit code 1 if no answer
    is accepted. -/
def synthOracle [Monad m] (oracle : String → m String) (lean : String → m (Option String))
    (rounds : Nat) (sm : SourceMap)
    (read : Reader := parseItemsLoc)
    (lang : Lang := .diva)
    (reread : SourceMap → m (Except String (List Src.Item × List Item)) :=
      fun sm => pure ((parseItemsLoc.both sm.text).mapError sm.error))
    (save : SourceMap → m (List String) := fun sm => pure ["", sm.text]) : m Result := do
  match read sm.text with
  | .error e => return parseError sm e
  | .ok located =>
    let items := located.map Prod.fst
    let fs := SynthOracle.stubs items
    if fs.isEmpty then
      let stub := SynthOracle.stubBody lang
      return { err := [s!"no function to write: write a function whose body is `{stub}`, with a contract"],
               code := 1 }
    if let some (f, _) := fs.find? (·.2.isNone) then
      return { err := [s!"the stub `{f}` has no contract"], code := 1 }
    let r ← SynthOracle.consult lang oracle lean reread sm located rounds
    match r.program with
    | some prog => return { out := r.log ++ (← save prog) }
    | none => return { out := r.log, err := [r.errors], code := 1 }

end Diva.Commands
