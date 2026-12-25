import Diva.Frontend.Parser
import Diva.Core.Interp
import Diva.AbsInt.ItvUnion
import Diva.Cli.Notes
import Diva.Verify.Opt
import Diva.Verify.Cert
import Diva.Verify.Prove
import Diva.Verify.SpecOfHints
import Diva.Oracle.Oracle
import Diva.Transform.Entries
import Diva.Transform.Equiv
import Diva.Oracle.ProveOracle
import Diva.Oracle.ContractOracle
import Diva.Oracle.SynthOracle
import Diva.Oracle.PortOracle

/-!
# Command-line commands (untrusted)

Each command takes the source of a program and gives what `diva` prints. They are pure,
so tests can check them. `Main` parses the arguments, reads the file and prints.

- `run`: evaluate the program and print its value.
- `analyze`: where the program may fail. With an LLM (`analyzeOracle`), it proposes hints.
- `opt`: the optimised program. With `--cert` (`optCert`), a Lean proof that it is
  equivalent.
- `hints`: the inferred hints.
- `cert`: a Lean proof that the program can't fail.
- `prove`: a Lean proof that the functions meet their contracts. With an LLM
  (`proveOracle`), it completes the proofs that Lean rejects.
- `equiv`: a Lean proof that a function gives the same results in two programs.
- `spec` (`specOracle`): an LLM writes the missing contracts.
- `synth` (`synthOracle`): an LLM writes the bodies of the stubs (`assert false`).
- `port` (`runPort` in `Main.lean`, `PortOracle.consult`): an LLM writes the Rust version
  of a C function, checked as `equiv` does.

-/

namespace Diva.Commands

open AbsInt

/-- What a command prints: lines on the standard output, lines on the standard
    error, and the exit code. -/
structure Result where
  out : List Line := []
  err : List Line := []
  code : UInt32 := 0
  deriving Inhabited, BEq

/-- The text of the lines `ls`. -/
def text (ls : List Line) : List String := ls.flatMap (·.lines)

/-- The error `e` of a frontend on the program `sm`, with its file, line and column. -/
def parseError (sm : SourceMap) (e : SrcError) : Result :=
  { err := [Note.parseError sm e], code := 1 }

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
    if nothingToRun items then { err := [Note.nothingToRun l], code := 1 }
    else withParse sm (read := read) fun e =>
      match eval fuel [] [] e with
      | .ok v _ => { out := [.data (toString v)] }
      | .err k _ => { err := [Note.runtimeError k], code := 1 }
      | .outOfFuel => { err := [Note.outOfFuel], code := 1 }

/-- `diva print`: parse the program `sm`, and print it as DIVA reads it: one expression,
    where the `requires` of the contracts are `assert`s. -/
def print (sm : SourceMap)
    (read : Reader := parseItemsLoc) : Result :=
  withParse sm (read := read) fun e =>
    { out := [.data (toString e)] }

/-- The program that `read` reads in `sm`, with a call of each entry point of `entries`,
    and the values of the arguments of these calls (`withEntries`). The values come from
    the types of the parameters, `types`, and the facts of these types. Also gives the join
    points of C (`Program.joins`). -/
def readEntries (read : Reader) (sm : SourceMap)
    (types : List TypeHint) (entries : List String) :
    Except Result (LExpr × AEnv ItvUnion × List Var) :=
  match read.program sm.text types with
  | .error e => .error (parseError sm e)
  | .ok p =>
    let ⟨e, l⟩ := p.lexpr
    -- the facts of the types of the parameters of each function
    let facts := p.items.filterMap fun (i, _) => match i with
      | .decl b _ info => some (b.name, info.facts.map (·.toExpr))
      | .expr .. => none
    match withEntries entries p.types facts p.next e l with
    | .ok (le, σ) => .ok (le, σ, p.joins)
    | .error msg => .error { err := [Note.entries msg], code := 1 }

/-- What the analysis finds in the program `sm` (`Report.report`), or the error that stops
    it. The functions of `entries` are analyzed for all arguments of their types
    (`readEntries`). With a fuel, calls on literals are run (`Inline.expand`). -/
def outcome (sm : SourceMap)
    (read : Reader := parseItemsLoc) (types : List TypeHint := []) (entries : List String := [])
    (fuel : Option Nat := none) : Except Result (Report.Outcome ItvUnion) :=
  match readEntries read sm types entries with
  | .error r => .error r
  | .ok (⟨e, l⟩, σ, joins) => .ok (Report.report σ e (l := l) (fuel := fuel) (joins := joins))

/-- The result of `analyze` for the outcome `o`, with the entry points `entries`. Exit code 0
    if the program can't fail, 1 otherwise. Code 0 may come from the unproved `mayFailExt`, and
    the message then says so. -/
def analyzed (sm : SourceMap) (o : Report.Outcome ItvUnion) (entries : List String := []) :
    Result :=
  { out := [Note.analysis sm o entries], code := if o.fails then 1 else 0 }

/-- `diva analyze`: print where the program `sm` may fail (`outcome`). -/
def analyze (sm : SourceMap)
    (read : Reader := parseItemsLoc) (types : List TypeHint := []) (entries : List String := [])
    (fuel : Option Nat := none) : Result :=
  match outcome sm read types entries fuel with
  | .error r => r
  | .ok o => analyzed sm o entries

/-- The item has a loop without an invariant: a function of `info.loops` that
    has no entry in `info.invariants`. -/
def hasLoop (info : ItemInfo) : Bool :=
  info.loops.any fun (f, _) => (info.invariants.lookup f).isNone

/-- A line for each item of `src` that `prove` checks and that has a loop without an
    invariant: `prove` uses the invariant `True`, which is often not enough. `prove`
    checks the functions with a contract or with loop invariants, and the top-level
    expressions with loop invariants. `diva prove` prints the lines when Lean rejects its
    proofs. -/
def loopNotes (src : String) (read : Reader := parseItemsLoc) : List Note :=
  match read.items src with
  | .error _ => []
  | .ok items => items.filterMap fun
    | .decl b sp info =>
      if (sp.isSome || !info.invariants.isEmpty) && hasLoop info then
        some (.loopWithoutInvariant (some b.name))
      else none
    | .expr _ info =>
      if !info.invariants.isEmpty && hasLoop info then
        some (.loopWithoutInvariant none)
      else none

/-- The messages of `analyze` about the calls of the program `sm` that may break a
    `requires` (`Report.brokenRequires`), without the other messages of `analyze`.
    `diva prove` prints them when Lean rejects its proofs: such a call makes the proof
    of the top-level expressions fail. -/
def brokenRequires (sm : SourceMap)
    (read : Reader := parseItemsLoc) (types : List TypeHint := [])
    (fuel : Option Nat := none) : List Note :=
  match readEntries read sm types [] with
  | .error _ => []
  | .ok (⟨e, l⟩, σ, joins) => [.brokenRequires sm (Report.brokenRequires σ e (l := l) (fuel := fuel) (joins := joins))]

/-- `diva analyze --oracle`: parse the program `sm`, and ask `oracle` for hints, at most
    `rounds` times, until the program is safe with them (`Oracle.consult`). Print each
    round, then what `analyze` prints with the last hints, with the positions in `sm`. -/
def analyzeOracle [Monad m] (oracle : String → m String) (rounds : Nat) (sm : SourceMap)
    (read : Reader := parseItemsLoc)
    (types : List TypeHint := []) (entries : List String := [])
    (fuel : Option Nat := none) : m Result :=
  match readEntries read sm types entries with
  | .error r => return r
  | .ok (⟨e, l⟩, σ, joins) => do
    let (rs, H) ← Oracle.consult oracle σ e rounds (if sm.files.isEmpty then none else some ⟨sm, l⟩) fuel joins
    let shown := rs.zipIdx.map fun (r, i) => Line.note (.oracleRound i r.hints r.error r.accepted)
    let fixed := (rs.getLast?.map (·.hints)).getD []
    let o := Report.report σ e fixed l fuel joins H
    return { out := shown ++ [Line.note (.analysis sm o entries)], code := if o.fails then 1 else 0 }

/-- `diva opt`: print the program `sm` optimised with what the analysis knows. With
    `infer`, functions without a contract get the inferred one, checked at their start
    like a source contract. If the analysis proves that the program never fails, the
    checks (`assert`) are erased. -/
def opt (sm : SourceMap) (infer : Bool := false)
    (read : Reader := parseItemsLoc) : Result :=
  match read.items sm.text with
  | .error e => parseError sm e
  | .ok items =>
    let items := if infer then (SpecOfHints.inferContracts items).1 else items
    let e := Item.toExpr items
    let H := inferHints ([] : AEnv ItvUnion) e
    { out := [.data (toString (Opt.opt H (!mayFail H [] e) [] e))] }

/-- `diva opt --cert`: like `opt`, but print the certificate of the optimisation
    (`Cert.optCertificate`): a Lean file stating that the program and its optimised
    version are equivalent. -/
def optCert (sm : SourceMap) (infer : Bool := false)
    (read : Reader := parseItemsLoc) : Result :=
  match read.items sm.text with
  | .error e => parseError sm e
  | .ok items =>
    let items := if infer then (SpecOfHints.inferContracts items).1 else items
    let e := Item.toExpr items
    { out := [.data (Cert.optCertificate (inferHints ([] : AEnv ItvUnion) e) e)] }

/-- `diva hints`: parse the program `sm`, infer its hints, and print them, one per
    line, as `name : values`. A hint gives the values that a function parameter can
    take, or that a function can return: `$f` is the result of the function `f`.
    Each name is followed by `#` and its id, which makes it unique (`HintKey.text`).
    With `entries`, as for `analyze`. -/
def hints (sm : SourceMap)
    (read : Reader := parseItemsLoc) (types : List TypeHint := []) (entries : List String := [])
    : Result :=
  match readEntries read sm types entries with
  | .error r => r
  | .ok (⟨e, _⟩, σ, _) =>
    let (H, E, R) := inferAll σ e (ext := true)
    let hs : List String := H.map (fun (x, a) => s!"{x} : {a}") ++
      E.map (fun ((x, s), c) => c.text x s) ++
      R.flatMap fun (x, fs, ls) => fs.map (Diff.text x) ++ ls.map (Lin.text x)
    { out := hs.map Line.data }

/-- `diva cert`: parse the program `sm`, and print its certificate
    (`Cert.certificate`): a Lean file stating that the program never fails, with the
    hints inferred for it. If the analysis says that the program may fail, there is
    no certificate: print why and exit with code 1. -/
def cert (sm : SourceMap)
    (read : Reader := parseItemsLoc) (fuel : Option Nat := none) : Result :=
  withParse sm (read := read) fun e =>
    let H := inferHints ([] : AEnv ItvUnion) e
    match Cert.certificate H e with
    | some c => { out := [.data c] }
    | none =>
      let fails := Report.mayFailUnproved ([] : AEnv ItvUnion) e (fuel := fuel)
      { err := [Note.noCertificate fails], code := 1 }

/-- The items of `src` for `prove`, and the functions whose contract the analysis inferred
    (`SpecOfHints`, with `infer`). -/
def proveItems (src : String) (infer : Bool) (read : Reader) :
    Except SrcError (List Item × List Var) := do
  let p ← read.program src
  let items := p.items.map (·.1)
  let (items, inferred) := if infer then SpecOfHints.inferContracts items else (items, [])
  let items := if infer then SpecOfHints.inferInvariants items p.next else items
  return (items, inferred)

/-- `diva prove`: print the Lean file (`Prove.file`) that proves that the functions of
    `sm` meet their contracts, or why there is none (exit code 1). With `infer`, functions
    without a contract get the inferred one (`SpecOfHints.inferContracts`), and loops
    without a `loop invariant` get the inferred intervals (`inferInvariants`). -/
def prove (l : Lang) (sm : SourceMap) (infer : Bool := false)
    (read : Reader := parseItemsLoc) : Result :=
  match proveItems sm.text infer read with
  | .error e => parseError sm e
  | .ok (items, inferred) =>
    match Prove.file items (inferred := inferred) (l := l) with
    | .ok o => { out := [.data o.text] }
    | .error e => { err := [Note.proveError e], code := 1 }

/-- The Lean file of `equiv`, or the error to print. -/
def equivFile (fn : String) (a b : SourceMap × Reader) (l : Lang)
    (inv : Option String := none) : Except Result (Prove.Output × Equiv.Product) := do
  let fail (n : Note) : Result := { err := [n], code := 1 }
  -- one text for both programs, so that each position names its file
  let (sm, n) := a.1.append b.1
  let isA ← (a.2 a.1.text).mapError (parseError sm)
  let isB ← (b.2.shifted n b.1.text).mapError (parseError sm)
  let p ← (programOf (isA ++ isB)).mapError (parseError sm)
  let prod ← (Equiv.product fn isA.length p inv).mapError (fail <| .equiv ·)
  return (← (Prove.file prod.items (l := l)).mapError (fail <| .proveError ·), prod)

/-- The lines printed before Lean's `errors` on the file `o` of `equiv`: what each
    function of `prod` with an error means. -/
def equivNotes (fn : String) (o : Prove.Output) (prod : Equiv.Product) (errors : String) :
    List Note :=
  let failing := ProveOracle.failing o errors
  (if failing.contains prod.equiv then [.equivMayDiffer fn] else []) ++
  (if prod.requires.any failing.contains then [.requiresDiffer] else []) ++
  prod.notes.filterMap fun (f, note) => if failing.contains f then some (.equivRule note) else none

/-- `diva equiv`: the Lean file that proves that the function `fn` gives the same results
    in the programs `a` and `b`, each read by its reader (`Equiv.product`). `l` is the
    language of `a`, for the messages. -/
def equiv (fn : String) (a b : SourceMap × Reader) (l : Lang := .diva) : Result :=
  match equivFile fn a b l with
  | .ok (o, _) => { out := [Line.data o.text] }
  | .error r => r

/-- When Lean rejects the file of `prove` with `errors`: the file of the
    `Prove.clauseChecks` of the functions whose proof fails. -/
def clauseFile (src errors : String) (infer : Bool := false)
    (read : Reader := parseItemsLoc) : Option Prove.Output :=
  match proveItems src infer read with
  | .error _ => none
  | .ok (items, inferred) => do
    let o ← (Prove.file items (inferred := inferred)).toOption
    let failing := ProveOracle.failing o errors
    if failing.isEmpty then none
    (Prove.fileWithChecks items (inferred := inferred) (diagnose := failing)).toOption

/-- The parts of the contracts that Lean can't prove, from its `errors` on the file
    `o` of `clauseFile`. -/
def clauseMessages (sm : SourceMap) (o : Prove.Output) (errors : String) :
    List Note :=
  let checks := o.checks
  let thms := ProveOracle.withErrors o errors
  let failed := checks.filter (thms.contains ·.thm)
  (checks.map (·.fn)).eraseDups.flatMap fun f =>
    let mine := failed.filter (·.fn == f)
    if mine.any (·.clause.isNone) then [.mayFailOrBreak f]
    else mine.filterMap fun c => c.clause.map fun
      | { span, bounds := true, .. } => .indexMayBeOut sm f span
      | { span := some sp, .. } => .mayNotMeet sm f sp
      | { term, span := none, .. } => .mayNotMeetEnsures f term.toExpr

/-- `diva prove --oracle`: build the Lean file of `sm` (`Prove.file`) and check it with
    `lean`. Each proof that Lean doesn't accept is replaced by one from `oracle`, with
    at most `rounds` questions in all (`ProveOracle.consult`). `check` says why a proof
    from `oracle` can't be used (see `ParseProof.check`).
    Exit with code 1 if Lean doesn't accept the last file. -/
def proveOracle [Monad m] (l : Lang) (oracle : String → m String) (lean : String → m (Option String))
    (check : String → Option ParseProof.Reject) (rounds : Nat) (sm : SourceMap)
    (read : Reader := parseItemsLoc) : m Result := do
  match read.items sm.text with
  | .error e => return parseError sm e
  | .ok items =>
    match ← (ProveOracle.consult l oracle lean check items rounds).run with
    | .error e => return { err := [Note.proveError e], code := 1 }
    | .ok ⟨log, none⟩ => return { out := log.map (Line.note ∘ .proveRound) ++ [Line.note .proved] }
    | .ok ⟨log, some errors⟩ =>
      return { out := log.map (Line.note ∘ .proveRound), err := [Line.data errors], code := 1 }

/-- `diva spec --oracle`: ask `oracle` for the missing contracts of `sm`
    (`ContractOracle.consult`), and print each round. `lean` gives Lean's errors on the
    file of `prove`. `lang` is the language of `sm`. `reread` reads the edited program,
    with the files of `sm`. `save` saves the accepted program and gives the lines to
    print. Exit code 1 if a function is left without a contract, or if Lean can't prove
    the program. -/
def specOracle [Monad m] (oracle : String → m String) (lean : String → m (Option String))
    (rounds : Nat) (sm : SourceMap)
    (read : Reader := parseItemsLoc)
    (lang : Lang := .diva)
    (reread : SourceMap → m (Except ReadError (List Src.Item × List Item)) :=
      fun sm => pure ((parseItemsLoc.both sm.text).mapError (.src sm)))
    (save : SourceMap → m (List Line) := fun sm => pure [.data "", .data sm.text]) : m Result := do
  match read sm.text with
  | .error e => return parseError sm e
  | .ok located =>
    let items ← match programOf located with
      | .ok p => pure (p.items.map (·.1))
      | .error e => return parseError sm e
    if (ContractOracle.toSpecify items).isEmpty && (ContractOracle.withLoopsToFill located items).isEmpty then
      let n := if ContractOracle.noContract items then Note.noFunction else .nothingToSpec
      return { err := [n], code := 1 }
    let r ← ContractOracle.consult lang oracle lean reread sm located items rounds
    let log := r.log.map (Line.note ∘ .specEvent)
    let err := r.errors.toList.map (Line.note ∘ .specFailure)
    match r.program with
    | some prog =>
      let warning := if ContractOracle.noContract items then [Line.note .oracleWroteAll] else []
      let out := log ++ warning ++ (← save prog)
      if r.complete then return { out } else return { out, err, code := 1 }
    | none =>
      if r.complete then return { out := log }
      else return { out := log, err, code := 1 }

/-- `diva synth --oracle`: ask `oracle` for the bodies of the stubs of `sm`, the
    functions `let f x = assert false` (`SynthOracle.consult`), and print each round.
    `lean`, `lang`, `reread` and `save` are as in `specOracle`. Exit code 1 if no answer
    is accepted. -/
def synthOracle [Monad m] (oracle : String → m String) (lean : String → m (Option String))
    (rounds : Nat) (sm : SourceMap)
    (read : Reader := parseItemsLoc)
    (lang : Lang := .diva)
    (reread : SourceMap → m (Except ReadError (List Src.Item × List Item)) :=
      fun sm => pure ((parseItemsLoc.both sm.text).mapError (.src sm)))
    (save : SourceMap → m (List Line) := fun sm => pure [.data "", .data sm.text]) : m Result := do
  match read sm.text with
  | .error e => return parseError sm e
  | .ok located =>
    let items := located.map Prod.fst
    let fs := SynthOracle.stubs items
    if fs.isEmpty then
      return { err := [Note.noStub lang], code := 1 }
    if let some (f, _) := fs.find? (·.2.isNone) then
      return { err := [Note.stubNoContract f], code := 1 }
    let r ← SynthOracle.consult lang oracle lean reread sm located rounds
    let log := r.log.map (Line.note ∘ .synthEvent)
    match r.program with
    | some prog => return { out := log ++ (← save prog) }
    | none => return { out := log, err := r.errors.toList.map (Line.note ∘ .synthFailure), code := 1 }

end Diva.Commands
