import Diva
import Cli
import Diva.Cli.Load

/-!
The command-line interface of `diva` (untrusted).

Trusted: with `--check`, `writeAndCheck` and `runEquiv` print "checked by Lean" only when
Lean accepts the file and its theorems use only the standard axioms (`runLean`).
-/

open Diva Diva.Load Cli

/-- Print `msg` on the standard error as `[diva] msg`, unless the flag `--quiet` is given.
    These lines say what `diva` is doing, so that the standard output stays the
    result alone. -/
def log (p : Parsed) (msg : String) : IO Unit :=
  unless p.hasFlag "quiet" do IO.eprintln s!"[diva] {msg}"

/-- Runs `cmd`, which may do IO, on the file given as argument, and prints its
    result. -/
def runWith' (l : Lang) (cmd : SourceMap → IO Commands.Result) (p : Parsed) : IO UInt32 := do
  let r ← cmd (← readProgram l p)
  for l in Commands.text r.out do IO.println l
  (← IO.getStdout).flush
  for l in Commands.text r.err do IO.eprintln l
  return r.code

/-- The value of the flag `--fuel`: how deep a run may go, for `run`, and for the calls on
    literals that `analyze` computes (100000 by default, see `Inline.expand`). -/
def fuel (p : Parsed) : Nat :=
  (p.flag? "fuel").map (·.as! Nat) |>.getD 100000

/-- Runs `cmd` on the file given as argument, and prints its result. -/
def runWith (l : Lang) (cmd : SourceMap → Commands.Result) : Parsed → IO UInt32 :=
  runWith' l fun sm => pure (cmd sm)

/-- `diva run`. A Rust crate that is a library has no `main`: there is nothing to run. -/
def runRun (l : Lang) (p : Parsed) : IO UInt32 := do
  if let .rust := l then
    if (← rustCrate p).library then
      IO.eprintln Lang.rust.nothingToRun
      return 1
  runWith l (Commands.run (l := l) (fuel := fuel p) (read := ← reader l p)) p

/-- The result of `reader`, or `none` if `seconds` seconds pass first (no limit if
    `seconds` is `none`). A second task, `timer`, sleeps for `seconds` seconds.
    `IO.waitAny` waits for the first of the two tasks to finish, without polling. -/
def waitFor (reader : Task α) : Option Nat → BaseIO (Option α)
  | none => return some (← IO.wait reader)
  | some seconds => do
    let timer ← IO.asTask (IO.sleep (seconds * 1000).toUInt32) .dedicated
    IO.waitAny [reader.map some, timer.map fun _ => none]

/-- Run the shell command `cmd` (any LLM) with `question` on its standard input, and
    return what it prints. After `timeout` seconds, `cmd` is stopped, with an error. -/
def askCommand (cmd : String) (timeout : Option Nat) (question : String) : IO String := do
  let child ← IO.Process.spawn
    { cmd := "sh", args := #["-c", cmd], stdin := .piped, stdout := .piped, setsid := true }
  let (stdin, child) ← child.takeStdin
  stdin.putStr question
  stdin.flush  -- `stdin` is closed after its last use, so `cmd` sees the end of the question
  -- the answer is read in another task, so that `waitFor` can stop waiting for it
  let reader ← IO.asTask child.stdout.readToEnd .dedicated
  let some answer ← waitFor reader timeout | do
    -- `child.kill` stops only `sh`, so the whole group is stopped with `kill`
    discard <| IO.Process.output { cmd := "kill", args := #["-KILL", "--", s!"-{child.pid}"] }
    throw (IO.userError s!"the oracle `{cmd}` didn't answer within {timeout.getD 0} seconds")
  let answer ← IO.ofExcept answer
  let code ← child.wait
  if code != 0 then throw (IO.userError s!"the oracle `{cmd}` exited with code {code}")
  return answer

/-- The value of the flag `--rounds`: how many times to ask the oracle (3 by default). -/
def rounds (p : Parsed) : Nat :=
  (p.flag? "rounds").map (·.as! Nat) |>.getD 3

/-- The oracle that runs the shell command `cmd` for each question, and returns its
    answer. If the flag `--timeout N` is given, `cmd` is stopped after `N` seconds.
    Each question is logged, with its number. -/
def oracleOf (p : Parsed) (cmd : String) : IO (String → IO String) := do
  let asked ← IO.mkRef 0
  return fun question => do
    asked.modify (· + 1)
    log p s!"asking the oracle `{cmd}` (question {← asked.get})"
    askCommand cmd ((p.flag? "timeout").map (·.as! Nat)) question

/-- `diva analyze`. With `--oracle CMD`, the shell command `CMD` (an LLM, for example)
    is asked for hints when the analysis finds a possible failure. The checker checks
    them. -/
def runAnalyze (l : Lang) (p : Parsed) : IO UInt32 :=
  match p.flag? "oracle" with
  | none => do
    let (read, types) ← fileReader l p
    runWith l (Commands.analyze (fuel := some (fuel p))
      (read := read) (types := types) (entries := ← entries l p)) p
  | some cmd => do
    let (read, types) ← fileReader l p
    runWith' l (Commands.analyzeOracle (← oracleOf p (cmd.as! String)) (rounds p)
      (fuel := some (fuel p)) (read := read)
      (types := types) (entries := ← entries l p)) p

def runHints (l : Lang) (p : Parsed) : IO UInt32 := do
  let (read, types) ← fileReader l p
  runWith l (Commands.hints
    (read := read) (types := types) (entries := ← entries l p)) p

/-- The folder of Diva's compiled modules (`.olean` files): `../lib/lean`, starting from
    the folder of the `diva` executable. `lake build` puts them there, in `.lake/build`.
    An install must keep the same layout. -/
def libDir : IO System.FilePath := do
  let app ← IO.appPath
  let pre := app.parent.bind (·.parent) |>.getD "."
  return pre / "lib" / "lean"

/-- The name of the Lean file that `diva cert`, `diva opt --cert` and `diva prove` write:
    - the name given with `-o`, if there is one
    - otherwise `<name>.lean` for the program `<name>.ml`
    - for a program read from the standard input, or from a project (a folder, a `dune`
      file or a `compile_commands.json`), the argument `name`: `cert.lean` for
      `diva cert`, `prove.lean` for `diva prove`. -/
def outFile (l : Lang) (p : Parsed) (name : String) : IO String := do
  if let some f := p.flag? "output" then return f.as! String
  let path : System.FilePath := p.positionalArg! "file" |>.as! String
  if path.toString == "-" || (← projectFile l p).isSome then return name
  return (path.withExtension "lean").toString

/-- Make Lean find its own modules and Diva's (`libDir`). The files that `diva` checks
    import Diva's modules, which only load in the Lean version that built `diva`.
    If `lean` is elan's, `ELAN_TOOLCHAIN` makes it give that version's folder. -/
def initSearchPath : IO Unit := do
  let toolchain := s!"leanprover/lean4:v{Lean.versionString}"
  let out ← IO.Process.output
    { cmd := "lean", args := #["--print-prefix"], env := #[("ELAN_TOOLCHAIN", some toolchain)] }
  Lean.initSearchPath out.stdout.trimAscii.toString [← libDir]

/-- Check the file `output` with Lean, inside `diva` (`CheckFile.run`). If Lean accepts
    the file, and its theorems use only the standard axioms, the result is `none`.
    Otherwise it is `some errors`, where `errors` is what is wrong, in Lean's format. -/
def runLean (p : Parsed) (output : String) : IO (Option String) := do
  log p s!"running Lean on {output}"
  initSearchPath
  CheckFile.run output (← IO.FS.readFile output)

/-- The environment of the files that `diva prove` writes: Lean's own modules,
    `Diva.Verify.VcSound` and `Diva.Verify.Tactics`. It has the tactics, which `ParseProof.check`
    needs to parse a proof.
    `main` must run `Lean.enableInitializersExecution` first. -/
def proofEnv : IO Lean.Environment := do
  initSearchPath
  return (← CheckFile.header (Lean.Parser.mkInputContext "import Diva.Verify.VcSound\nimport Diva.Verify.Tactics" "<header>")).1

/-- The parts of the contracts that Lean can't prove, when it rejects the file of `prove`
    with `errors` (`Commands.clauseFile`, checked without writing it). -/
def clauseNotes (p : Parsed) (read : Reader) (sm : SourceMap) (errors : String) :
    IO (List String) := do
  let some o := Commands.clauseFile sm.text errors
    (infer := p.hasFlag "infer") (read := read) | return []
  log p "the proof failed: checking each clause"
  initSearchPath
  match ← CheckFile.run "checks.lean" o.text with
  | none => return []
  | some errs => return (Commands.clauseMessages sm o errs).flatMap (·.lines)

/-- Write the Lean file that `cmd` gives for the program to `outFile`. With `--check`,
    also run Lean on that file, so Lean's errors give positions in it, and print the
    message `ok` if Lean accepts it (`runLean`). If Lean rejects it, `explain` gives
    lines printed before Lean's errors, from the source of the program, and so does
    `diagnose`, from the source and Lean's errors. -/
def writeAndCheck (l : Lang) (cmd : SourceMap → Commands.Result) (stdin ok : String) (p : Parsed)
    (explain : SourceMap → List String := fun _ => [])
    (diagnose : SourceMap → String → IO (List String) := fun _ _ => pure []) :
    IO UInt32 := do
  let output ← outFile l p stdin
  let sm ← readProgram l p
  let r := cmd sm
  for l in Commands.text r.err do IO.eprintln l
  if r.code != 0 then return r.code
  IO.FS.writeFile output ("\n".intercalate (Commands.text r.out))
  IO.println s!"wrote {output}"
  if !p.hasFlag "check" then return 0
  match ← runLean p output with
  | none =>
    IO.println ok
    return 0
  | some errors =>
    for l in explain sm do IO.println l
    for l in ← diagnose sm errors do IO.println l
    IO.print errors
    return 1

/-- `diva cert`: write the certificate, a Lean file stating that the program never
    fails. -/
def runCert (l : Lang) (p : Parsed) : IO UInt32 := do
  writeAndCheck l (Commands.cert (fuel := some (fuel p)) (read := ← reader l p)) "cert.lean"
    "certificate checked by Lean: the program never fails" p

/-- `diva opt`: print the optimised program. With `--cert`, write the certificate of the
    optimisation instead, a Lean file stating that the two programs are equivalent. -/
def runOpt (l : Lang) (p : Parsed) : IO UInt32 := do
  let infer := p.hasFlag "infer"
  if p.hasFlag "cert" then
    writeAndCheck l (Commands.optCert (infer := infer) (read := ← reader l p)) "opt.lean"
      "certificate checked by Lean: the optimised program is equivalent to the program" p
  else runWith l (Commands.opt (infer := infer) (read := ← reader l p)) p

/-- `diva prove`: write a Lean file stating that the functions meet their contracts.
    With `--oracle CMD`, the command `CMD` completes the proofs that Lean doesn't accept.
    If Lean rejects the file, the calls that `analyze` says may break a `requires`, and the
    functions with a contract and a loop, are printed before Lean's errors. -/
def runProve (l : Lang) (p : Parsed) : IO UInt32 :=
  match p.flag? "oracle" with
  | none => do
    let (read, types) ← fileReader l p
    writeAndCheck l (Commands.prove l (infer := p.hasFlag "infer") (read := read))
      "prove.lean"
      "checked by Lean: the functions meet their contracts, and the top-level expressions don't fail" p
      (explain := fun sm =>
        Commands.brokenRequires sm (fuel := some (fuel p)) (read := read)
          (types := types) ++
        (Commands.loopNotes sm.text (read := read)).flatMap (·.lines))
      (diagnose := clauseNotes p read)
  | some cmd => do
    let output ← outFile l p "prove.lean"
    let lean (file : String) : IO (Option String) := do
      IO.FS.writeFile output file
      runLean p output
    let check := ParseProof.check (← proofEnv)
    runWith' l (Commands.proveOracle l (← oracleOf p (cmd.as! String)) lean check (rounds p)
      (read := ← reader l p)) p


/-- `diva equiv`: write a Lean file stating that the function `--fn` gives the same
    results in the two programs. With `--check`, also run Lean on it. -/
def runEquiv (p : Parsed) : IO UInt32 := do
  let some fn := (p.flag? "fn").map (·.as! String)
    | do IO.eprintln "error: `equiv` needs the function to compare: `--fn f`"; return 1
  let (l, smA, readA) ← fileProgram p (p.positionalArg! "first" |>.as! String)
  let (_, smB, readB) ← fileProgram p (p.positionalArg! "second" |>.as! String)
  let inv := (p.flag? "invariant").map (·.as! String)
  let (o, prod) ← match Commands.equivFile fn (smA, readA) (smB, readB) l inv with
    | .ok r => pure r
    | .error r => do
      for line in Commands.text r.err do IO.eprintln line
      return r.code
  let output := ((p.flag? "output").map (·.as! String)).getD "equiv.lean"
  IO.FS.writeFile output o.text
  IO.println s!"wrote {output}"
  if !p.hasFlag "check" then return 0
  match ← runLean p output with
  | none =>
    IO.println s!"checked by Lean: `{fn}` gives the same results in both programs"
    return 0
  | some errors =>
    for line in (Commands.equivNotes fn o prod errors).flatMap (·.lines) do IO.println line
    IO.print errors
    return 1

/-- For `spec` and `synth`: write the file of `diva prove` to `--lean`, or to a
    temporary folder, and run Lean on it. -/
def leanChecker (p : Parsed) : IO (String → IO (Option String)) := do
  let output ← match p.flag? "lean" with
    | some f => pure (f.as! String)
    | none => pure ((← IO.FS.createTempDir) / "prove.lean").toString
  return fun file => do
    IO.FS.writeFile output file
    runLean p output

/-- `diva c port`: ask the oracle for the Rust version of the function `--fn` of the file
    (`PortOracle.consult`). Each answer is checked as `equiv` does, with the original
    program first. Only an answer that Lean accepts is written, to `-o`. -/
def runPort (p : Parsed) : IO UInt32 := do
  let some fn := (p.flag? "fn").map (·.as! String)
    | do IO.eprintln "error: `port` needs the function to port: `--fn f`"; return 1
  let some cmd := (p.flag? "oracle").map (·.as! String)
    | do IO.eprintln "error: `port` needs `--oracle CMD`"; return 1
  let (l, smA, readA) ← fileProgram p (p.positionalArg! "file" |>.as! String)
  let output := ((p.flag? "output").map (·.as! String)).getD s!"{fn}.rs"
  -- each answer goes to a temporary folder, with the Lean file of `equiv`
  let dir ← IO.FS.createTempDir
  let rsPath := (dir / s!"{fn}.rs").toString
  let lean ← leanChecker p
  let check (text : String) : IO (Option (List String × String)) := do
    IO.FS.writeFile rsPath text
    match ← rustReader [rsPath] (p.hasFlag "conversion-check") with
    | .error msg => return some ([s!"DIVA can't read the Rust file: {msg.trimAscii}"], "")
    | .ok (readB, _) =>
      match Commands.equivFile fn (smA, readA) (.ofFile rsPath text, readB) l with
      | .error r => return some (Commands.text r.err, "")
      | .ok (o, prod) =>
        match ← lean o.text with
        | none => return none
        | some errors => return some ((Commands.equivNotes fn o prod errors).flatMap (·.lines), errors)
  let r ← PortOracle.consult (← oracleOf p cmd) check
    (PortOracle.prompt l smA fn) (rounds p)
  IO.FS.removeDirAll dir
  for line in r.log do IO.println line
  match r.rust with
  | some text =>
    IO.FS.writeFile output text
    IO.println s!"wrote {output}"
    IO.println s!"checked by Lean: `{fn}` gives the same results in both programs"
    return 0
  | none =>
    IO.eprintln r.errors
    return 1

/-- Write `text` to `target`: first to a temporary file, then renamed, so that a crash
    never leaves half a file. -/
def writeFile (target text : String) : IO Unit := do
  let tmp := target ++ ".diva"
  IO.FS.writeFile tmp text
  IO.FS.rename tmp target

/-- For `spec` and `synth`, a program of several files is written over its files: `-o FILE`
    can't say which file to write. `-o -` prints the files. -/
def checkOutput (l : Lang) (p : Parsed) : IO Unit := do
  if (← paths l p).length > 1 && ((p.flag? "output").map (·.as! String)).any (· != "-") then
    throw (IO.userError "a program of several files is written over its files: `-o` only takes `-`")
  else pure ()

/-- For `spec` and `synth`: write the accepted program to `-o`, or over the input file.
    Print it if the target is `-`. A program of several files is written over its files,
    but only the files that changed. With `-o -`, each file is printed after its name. -/
def saveProgram (l : Lang) (p : Parsed) (prog : SourceMap) : IO (List String) := do
  match ← paths l p with
  | [path] =>
    let target := match p.flag? "output" with
      | some f => f.as! String
      | none => path
    if target == "-" then return ["", prog.text]
    writeFile target prog.text
    return ["", s!"wrote {target}"]
  | ps =>
    if ((p.flag? "output").map (·.as! String)) == some "-" then return ["", prog.markdown]
    let mut out := #[""]
    for (path, (_, text)) in ps.zip prog.split do
      if withNewline (← IO.FS.readFile path) != text then
        writeFile path text
        out := out.push s!"wrote {path}"
    return out.toList

/-- `diva spec --oracle CMD`: `CMD` writes the missing contracts. Lean checks them
    (`leanChecker`), and the program is saved (`saveProgram`). -/
def runSpec (l : Lang) (p : Parsed) : IO UInt32 := do
  let some cmd := p.flag? "oracle" | throw (IO.userError "`diva spec` needs `--oracle CMD`")
  checkOutput l p
  runWith' l (Commands.specOracle (← oracleOf p (cmd.as! String)) (← leanChecker p) (rounds p)
    (read := ← reader l p) (lang := l) (reread := readText l p) (save := saveProgram l p)) p

/-- `diva synth --oracle CMD`: `CMD` writes the bodies of the stubs. Lean checks them
    (`leanChecker`), and the program is saved (`saveProgram`). -/
def runSynth (l : Lang) (p : Parsed) : IO UInt32 := do
  let some cmd := p.flag? "oracle" | throw (IO.userError "`diva synth` needs `--oracle CMD`")
  checkOutput l p
  runWith' l (Commands.synthOracle (← oracleOf p (cmd.as! String)) (← leanChecker p) (rounds p)
    (read := ← reader l p) (lang := l) (reread := readText l p) (save := saveProgram l p)) p

/-- Print the result `r` of a command. -/
def printResult (r : Commands.Result) : IO Unit := do
  for l in Commands.text r.out do IO.println l
  (← IO.getStdout).flush
  for l in Commands.text r.err do IO.eprintln l

/-- `diva verify`: run the commands that apply to the file, then print a summary.
    1. With `--oracle CMD`: `synth` writes the code of the stubs, then `spec` writes the
       missing contracts. Each one updates the file, as the command does.
    2. `analyze` looks for runtime errors.
    3. If a function has a contract, `prove` proves the contracts with Lean.
    Exit code 1 if a step fails. -/
def runVerify (l : Lang) (p : Parsed) : IO UInt32 := do
  let path := (← paths l p).headD "-"
  let mut file := path
  let mut summary : Array String := #[]
  if let some cmd := p.flag? "oracle" then
    checkOutput l p
    let target := ((p.flag? "output").map (·.as! String)).getD path
    if target == "-" then
      throw (IO.userError "`diva verify --oracle` writes the program: give a file, or `-o FILE`")
    let oracle ← oracleOf p (cmd.as! String)
    let lean ← leanChecker p
    -- 1. `synth`, if there are stubs
    let (sm, read, _) ← program l p file
    let stubs := (SynthOracle.stubs ((read.srcItems sm.text).toOption.getD [])).map (·.1)
    if !stubs.isEmpty then
      let r ← Commands.synthOracle oracle lean (rounds p) sm (read := read)
        (lang := l) (reread := readText l p) (save := saveProgram l p)
      printResult r
      if r.code != 0 then return r.code
      summary := summary.push s!"the oracle wrote the code of {names stubs}, and Lean proved it"
      file := target
    -- 1. `spec`, if a function with a contract calls a function without one, or if a
    -- loop may need an invariant
    let (sm, read, _) ← program l p file
    let items := (read.items sm.text).toOption.getD []
    let need := (ContractOracle.toSpecify items).map (·.name)
    let loopy := ContractOracle.withLoopsToFill ((read sm.text).toOption.getD []) items
    if !ContractOracle.noContract items && (!need.isEmpty || !loopy.isEmpty) then
      let r ← Commands.specOracle oracle lean (rounds p) sm (read := read)
        (lang := l) (reread := readText l p) (save := saveProgram l p)
      printResult r
      if r.code != 0 then return r.code
      if !need.isEmpty then
        summary := summary.push s!"the oracle wrote the contracts of {names need}, and Lean proved them"
      -- `spec` gives no file if Lean needs no loop invariant
      if (Commands.text r.out).any (·.startsWith "wrote ") then
        if need.isEmpty then
          summary := summary.push "the oracle wrote the loop invariants that Lean needed, and Lean proved them"
        file := target
  -- 2. `analyze`
  let (sm, read, types) ← program l p file
  let r := Commands.analyze sm (read := read) (types := types)
    (entries := ← entries l p) (fuel := some (fuel p))
  printResult r
  let mut ok := r.code == 0
  -- `analyze` says whether the absence of runtime errors is proved
  summary := summary.push (if !ok then "the program may fail: see the messages of `analyze` above"
    else if Commands.text r.out == ["no runtime error is possible"] then "no runtime error is possible"
    else "no runtime error found, but not proved: see the message of `analyze` above")
  -- 3. `prove`, if a function has a contract
  if !ContractOracle.noContract ((read.items sm.text).toOption.getD []) then
    let r := Commands.prove l sm (read := read)
      (infer := p.hasFlag "infer")
    if r.code != 0 then
      printResult r
      return r.code
    match ← (← leanChecker p) ("\n".intercalate (Commands.text r.out)) with
    | none => summary := summary.push "Lean proved that the functions meet their contracts"
    | some errors =>
      for l in Commands.brokenRequires sm (read := read) (types := types)
          (fuel := some (fuel p)) ++ (Commands.loopNotes sm.text (read := read)).flatMap (·.lines) do
        IO.println l
      for l in ← clauseNotes p read sm errors do IO.println l
      IO.print errors
      ok := false
      summary := summary.push "Lean can't prove some contracts: see Lean's errors above"
  IO.println ""
  IO.println "summary:"
  for l in summary do IO.println s!"  {l}"
  return if ok then 0 else 1
where
  /-- The names `fs`, as `` `f`, `g` ``. -/
  names (fs : List String) : String := ", ".intercalate (fs.map fun f => s!"`{f}`")
  /-- The program, its reader and the types of its parameters. The program is the files
      given as arguments, or the file `file` that the oracle wrote (`-o`). -/
  program (l : Lang) (p : Parsed) (file : String) : IO (SourceMap × Reader × List TypeHint) := do
    if file == (← paths l p).headD "-" then
      let (read, types) ← fileReader l p
      return (← readProgram l p, read, types)
    let (read, types) ← readerOrExit l p [file]
    return (.ofFile file (← readSource file), read, types)

/-- `diva` without a command: print the help. -/
def runDiva (p : Parsed) : IO UInt32 := do
  p.printHelp
  return 2

def oracleDoc :=
  "A shell command, such as an LLM, that reads a question on its standard input and answers on its standard output."

def quietDoc := "Don't print the lines `[diva] ...` that say what diva is doing."

def unsignedDoc :=
  "With `diva c`: an `unsigned` overflow is a failure, instead of wrapping around."

def conversionDoc :=
  "With `diva c` and `diva rust`: a conversion to an integer type where the value doesn't fit is a failure, instead of wrapping around."

def wrapDoc :=
  "With `diva ocaml` and `diva go`: an integer that overflows wraps around, as in the language, instead of being a failure."

def clangArgsDoc :=
  "With `diva c`: more arguments for clang, separated by spaces, such as `-I include -DN=3 -std=c11`."

/-- The help of the argument `file`, in the language `l`. -/
def fileDoc : Lang → String
  | .diva => "The program (`-` reads the standard input)."
  | .ocaml => "The program: a `.ml` file, the `dune` file of an executable, or its folder."
  | .c => "The program: a `.c` file, a `compile_commands.json`, or its folder."
  | .rust => "The program: the root file of a crate (such as `main.rs`), a `Cargo.toml`, or its folder."
  | .go => "The program: a `.go` file of the package `main`."

/-- The help of the other files given as arguments, in the language `l`. -/
def moreDoc : Lang → String
  | .diva => "Not used: a program in DIVA's syntax has one file."
  | .ocaml => "The other `.ml` files of the program, in any order."
  | .c => "The other `.c` files of the program."
  | .rust => "Not used: the files of the modules come from the `mod` items."
  | .go => "The other `.go` files of the package `main`, in any order."

/-- How the contracts are written, in the language `l`. -/
def contractDoc : Lang → String
  | .diva | .ocaml => "in `(*@ requires ... ensures ... *)` comments"
  | .c => "in ACSL comments, `/*@ requires ... ensures ... */`"
  | .rust => "as the attributes `#[requires(...)]` and `#[ensures(|r| ...)]` of the crate `diva-contracts`"
  | .go => "in `//@ requires ...` and `//@ ensures ...` comments"

/-- The body of a function that has no code yet, in the language `l`. -/
def stubDoc : Lang → String
  | .diva | .ocaml => "`assert false`"
  | .c => "`{ assert(0); }`"
  | .rust => "only `todo!()`, or another macro that panics"
  | .go => "only `panic(...)`"

def roundsDoc := "How many times to ask the oracle (3 by default)."

def fuelDoc :=
  "How deep a run may go: how many calls, one inside the other (100000 by default). `run` stops with `out of fuel` beyond it. `analyze` runs each call whose arguments are literals and uses its result if the run ends within the fuel."

def entryDoc :=
  "Functions that other code may call, as in a library, separated by commas: after the top-level code, each one is analyzed for all the arguments of its OCaml type (with `diva ocaml`), or for any argument. Without it, a function that nothing calls never runs, so it can't fail."

def timeoutDoc :=
  "How many seconds to wait for each answer of the oracle (no limit by default). If the time is up, the oracle is stopped, and `diva` stops with an error."

def runPrint (l : Lang) (p : Parsed) : IO UInt32 := do
  runWith l (Commands.print (read := ← reader l p)) p

/-- `print`, for a file in the language `l`. -/
def printCmd (l : Lang) : Cmd :=
  let go := runPrint l
  let fileHelp := fileDoc l
  let moreHelp := moreDoc l
  `[Cli|
  print VIA go;
  "Print the program as DIVA reads it."
  FLAGS:
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
    "unsigned-overflow-check"; unsignedDoc
    "conversion-check"; conversionDoc
    wrap; wrapDoc
  ARGS:
    file : String; fileHelp
    ...more : String; moreHelp
]

/-- `run`, for a file in the language `l`. -/
def runCmd (l : Lang) : Cmd :=
  let go := runRun l
  let fileHelp := fileDoc l
  let moreHelp := moreDoc l
  `[Cli|
  run VIA go;
  "Evaluate the program and print its return value."
  FLAGS:
    fuel : Nat; fuelDoc
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
    "unsigned-overflow-check"; unsignedDoc
    "conversion-check"; conversionDoc
    wrap; wrapDoc
  ARGS:
    file : String; fileHelp
    ...more : String; moreHelp
]

def analyzeOracleDoc := oracleDoc ++ " It proposes hints, which are checked."

/-- `analyze`, for a file in the language `l`. -/
def analyzeCmd (l : Lang) : Cmd :=
  let go := runAnalyze l
  let fileHelp := fileDoc l
  let moreHelp := moreDoc l
  `[Cli|
  analyze VIA go;
  "Say where the program may fail. Exits with 1 if it may fail."
  FLAGS:
    entry : Array String; entryDoc
    fuel : Nat; fuelDoc
    oracle : String; analyzeOracleDoc
    rounds : Nat; roundsDoc
    timeout : Nat; timeoutDoc
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
    "unsigned-overflow-check"; unsignedDoc
    "conversion-check"; conversionDoc
    wrap; wrapDoc
  ARGS:
    file : String; fileHelp
    ...more : String; moreHelp
]

/-- `opt`, for a file in the language `l`. -/
def optCmd (l : Lang) : Cmd :=
  let go := runOpt l
  let fileHelp := fileDoc l
  let moreHelp := moreDoc l
  `[Cli|
  opt VIA go;
  "Optimize the program and print it."
  FLAGS:
    infer; "Give each function without a contract the contract that the analysis infers (see `diva hints`). Its `requires` is checked at run time, and the optimizer uses it."
    cert; "Write a certificate instead: a Lean file stating that the optimized program is equivalent to the program."
    check; "With `--cert`, also run Lean on the certificate. Exits with 1 if Lean rejects it."
    o, output : String; "With `--cert`, the certificate file to write. By default `<name>.lean` for `<name>.ml`, `opt.lean` for `-`."
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
    "unsigned-overflow-check"; unsignedDoc
    "conversion-check"; conversionDoc
    wrap; wrapDoc
  ARGS:
    file : String; fileHelp
    ...more : String; moreHelp
]

/-- `hints`, for a file in the language `l`. -/
def hintsCmd (l : Lang) : Cmd :=
  let go := runHints l
  let fileHelp := fileDoc l
  let moreHelp := moreDoc l
  `[Cli|
  hints VIA go;
  "Print the hints inferred for the program."
  FLAGS:
    entry : Array String; entryDoc
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
    "unsigned-overflow-check"; unsignedDoc
    "conversion-check"; conversionDoc
    wrap; wrapDoc
  ARGS:
    file : String; fileHelp
    ...more : String; moreHelp
]

/-- `cert`, for a file in the language `l`. -/
def certCmd (l : Lang) : Cmd :=
  let go := runCert l
  let fileHelp := fileDoc l
  let moreHelp := moreDoc l
  `[Cli|
  cert VIA go;
  "Write a certificate: a Lean file stating that the program never fails. \
   Exits with 1 if the program may fail."
  FLAGS:
    fuel : Nat; fuelDoc
    check; "Also run Lean on the certificate. Exits with 1 if Lean rejects it."
    o, output : String; "The certificate file to write. By default `<name>.lean` for `<name>.ml`, `cert.lean` for `-`."
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
    "unsigned-overflow-check"; unsignedDoc
    "conversion-check"; conversionDoc
    wrap; wrapDoc
  ARGS:
    file : String; fileHelp
    ...more : String; moreHelp
]

def proveOracleDoc :=
  oracleDoc ++ " It completes the proofs that Lean doesn't accept. Implies `--check`."

/-- `prove`, for a file in the language `l`. -/
def proveCmd (l : Lang) : Cmd :=
  let go := runProve l
  let about := s!"Write a Lean file stating that the functions meet their contracts, \
    written {contractDoc l}. \
    Exits with 1 if there is no contract."
  let fileHelp := fileDoc l
  let moreHelp := moreDoc l
  `[Cli|
  prove VIA go;
  about
  FLAGS:
    fuel : Nat; fuelDoc
    check; "Also run Lean on the file. Exits with 1 if Lean rejects it."
    infer; "Give each function (loop) without a contract (loop invariant) the contract (loop invariant) that the analysis infers (see `diva hints`)."
    o, output : String; "The file to write. By default `<name>.lean` for `<name>.ml`, `prove.lean` for `-`."
    oracle : String; proveOracleDoc
    rounds : Nat; roundsDoc
    timeout : Nat; timeoutDoc
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
    "unsigned-overflow-check"; unsignedDoc
    "conversion-check"; conversionDoc
    wrap; wrapDoc
  ARGS:
    file : String; fileHelp
    ...more : String; moreHelp
]

def specOracleDoc := oracleDoc ++ " It writes the new contracts. Required."

/-- `spec`, for a file in the language `l`. -/
def specCmd (l : Lang) : Cmd :=
  let go := runSpec l
  let fileHelp := fileDoc l
  let moreHelp := moreDoc l
  `[Cli|
  spec VIA go;
  "Ask an LLM for the contracts of the functions called by the functions with a contract \
   (or of all the functions, if none has one), and prove all the contracts with Lean. \
   Write the program with the new contracts in place of the file (or to `-o`). \
   Exits with 1 if no answer is accepted."
  FLAGS:
    oracle : String; specOracleDoc
    rounds : Nat; roundsDoc
    timeout : Nat; timeoutDoc
    o, output : String; "Write the program to this file, or print it with `-`, instead of changing the files given as arguments. With several files, only `-` is accepted."
    lean : String; "The Lean file of the proof to write (by default, in a temporary folder)."
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
    "unsigned-overflow-check"; unsignedDoc
    "conversion-check"; conversionDoc
    wrap; wrapDoc
  ARGS:
    file : String; fileHelp
    ...more : String; moreHelp
]

def synthOracleDoc := oracleDoc ++ " It writes the code of the functions. Required."

/-- `synth`, for a file in the language `l`. -/
def synthCmd (l : Lang) : Cmd :=
  let go := runSynth l
  let about := s!"Ask an LLM for the code of the functions whose body is {stubDoc l}, \
    and prove with Lean that the code meets their contracts. \
    Write the program with the code in place of the file (or to `-o`). \
    Exits with 1 if no answer is accepted."
  let fileHelp := fileDoc l
  let moreHelp := moreDoc l
  `[Cli|
  synth VIA go;
  about
  FLAGS:
    oracle : String; synthOracleDoc
    rounds : Nat; roundsDoc
    timeout : Nat; timeoutDoc
    o, output : String; "Write the program to this file, or print it with `-`, instead of changing the files given as arguments. With several files, only `-` is accepted."
    lean : String; "The Lean file of the proof to write (by default, in a temporary folder)."
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
    "unsigned-overflow-check"; unsignedDoc
    "conversion-check"; conversionDoc
    wrap; wrapDoc
  ARGS:
    file : String; fileHelp
    ...more : String; moreHelp
]

def verifyOracleDoc :=
  oracleDoc ++ " It writes the code of the stubs and the missing contracts, which Lean checks."

/-- `verify`, for a file in the language `l`. -/
def verifyCmd (l : Lang) : Cmd :=
  let go := runVerify l
  let fileHelp := fileDoc l
  let verifyFileHelp :=
    if let .diva := l then "The program (`-` reads the standard input, without `--oracle`)." else fileHelp
  let moreHelp := moreDoc l
  `[Cli|
  verify VIA go;
  "Run the commands that apply to the program, then print a summary: with `--oracle`, \
   `synth` and `spec` (which update the file), then `analyze`, then `prove` if a function \
   has a contract. Exits with 1 if a step fails."
  FLAGS:
    entry : Array String; entryDoc
    fuel : Nat; fuelDoc
    infer; "Run `prove` with `--infer`: functions and loops without a contract or a `loop invariant` get the ones that the analysis infers."
    oracle : String; verifyOracleDoc
    rounds : Nat; roundsDoc
    timeout : Nat; timeoutDoc
    o, output : String; "With `--oracle`, write the program to this file, instead of changing the file given as argument."
    lean : String; "The Lean file of the proofs to write (by default, in a temporary folder)."
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
    "unsigned-overflow-check"; unsignedDoc
    "conversion-check"; conversionDoc
    wrap; wrapDoc
  ARGS:
    file : String; verifyFileHelp
    ...more : String; moreHelp
]

/-- `equiv`: two programs, each in the language of its extension (`langOf`). -/
def equivCmd : Cmd := `[Cli|
  equiv VIA runEquiv;
  "Prove that the function `--fn` gives the same results in both programs. The language of \
   each file comes from its extension. The function can't be recursive. If both bodies end \
   with a loop, `--invariant` relates them."
  FLAGS:
    fn : String; "The function to compare (required)."
    invariant : String; "The invariant that relates the loop at the end of each body, such \
      as \"s = s' && i = i'\". A primed name is a local of the second program. Given once: \
      only one loop per body is supported."
    check; "Also run Lean on the file. Exits with 1 if Lean rejects it."
    o, output : String; "The file to write. By default `equiv.lean`."
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
    "unsigned-overflow-check"; unsignedDoc
    "conversion-check"; conversionDoc
    wrap; wrapDoc
  ARGS:
    first : String; "The first program."
    second : String; "The second program."
]

/-- `port`, for a C file. -/
def portCmd : Cmd := `[Cli|
  port VIA runPort;
  "Ask an LLM for the Rust version of the function `--fn`, and prove with Lean that it \
   gives the same results, as `equiv` does. If Lean rejects it, ask again with Lean's \
   errors. Write the Rust file only if Lean accepts it. Exits with 1 if no answer is \
   accepted."
  FLAGS:
    fn : String; "The function to port (required)."
    oracle : String; "The shell command to ask (such as an LLM). Required."
    rounds : Nat; roundsDoc
    timeout : Nat; timeoutDoc
    o, output : String; "The Rust file to write. By default `f.rs` for `--fn f`."
    lean : String; "The Lean file of the last proof (by default, in a temporary folder)."
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
    "unsigned-overflow-check"; unsignedDoc
    "conversion-check"; conversionDoc
    wrap; wrapDoc
  ARGS:
    file : String; "The C file."
]

def ocamlCmd : Cmd :=
  let (run, print, analyze, opt, hints, cert, spec, synth, prove) := (runCmd .ocaml,
    printCmd .ocaml, analyzeCmd .ocaml, optCmd .ocaml, hintsCmd .ocaml, certCmd .ocaml,
    specCmd .ocaml, synthCmd .ocaml, proveCmd .ocaml)
  let verify := verifyCmd .ocaml
  `[Cli|
  ocaml VIA runDiva;
  "Run a command on an OCaml file: the OCaml compiler type-checks it, and DIVA's \
   OCaml frontend translates it (see `frontend/ocaml`). (WIP)"
  SUBCOMMANDS:
    run;
    print;
    analyze;
    opt;
    hints;
    cert;
    prove;
    spec;
    synth;
    verify
]

def cCmd : Cmd :=
  let (run, print, analyze, opt, hints, cert, spec, synth, prove) := (runCmd .c,
    printCmd .c, analyzeCmd .c, optCmd .c, hintsCmd .c, certCmd .c, specCmd .c,
    synthCmd .c, proveCmd .c)
  let verify := verifyCmd .c
  let port := portCmd
  let equiv := equivCmd
  `[Cli|
  c VIA runDiva;
  "Run a command on a C file: clang type-checks it, and DIVA's C frontend translates it \
   (see `Diva/Frontend/C.lean`). Only a small part of C is supported. (WIP)"
  SUBCOMMANDS:
    run;
    print;
    analyze;
    opt;
    hints;
    cert;
    prove;
    spec;
    synth;
    verify;
    port;
    equiv
]

def rustCmd : Cmd :=
  let (run, print, analyze, opt, hints, cert, spec, synth, prove) := (runCmd .rust,
    printCmd .rust, analyzeCmd .rust, optCmd .rust, hintsCmd .rust, certCmd .rust,
    specCmd .rust, synthCmd .rust, proveCmd .rust)
  let verify := verifyCmd .rust
  `[Cli|
  rust VIA runDiva;
  "Run a command on a Rust crate that rustc accepts: DIVA's Rust frontend translates it \
   (see `frontend/rust`). Only a small part of Rust is supported. (WIP)"
  SUBCOMMANDS:
    run;
    print;
    analyze;
    opt;
    hints;
    cert;
    prove;
    spec;
    synth;
    verify
]

def goCmd : Cmd :=
  let (run, print, analyze, opt, hints, cert, spec, synth, prove) := (runCmd .go,
    printCmd .go, analyzeCmd .go, optCmd .go, hintsCmd .go, certCmd .go, specCmd .go,
    synthCmd .go, proveCmd .go)
  let verify := verifyCmd .go
  `[Cli|
  go VIA runDiva;
  "Run a command on a Go program of one file that the Go compiler accepts: DIVA's Go \
   frontend translates it (see `frontend/go`). Only a small part of Go is supported. The \
   contracts are comments `//@ requires e` and `//@ ensures e` before a function, and \
   the loop invariants `//@ invariant e` before a `for`. DIVA \
   counts an overflow as a failure, unless `--wrap`. (WIP)"
  SUBCOMMANDS:
    run;
    print;
    analyze;
    opt;
    hints;
    cert;
    prove;
    spec;
    synth;
    verify
]

def divaCmd : Cmd :=
  let (run, print, analyze, opt, hints, cert, spec, synth, prove) := (runCmd .diva,
    printCmd .diva, analyzeCmd .diva, optCmd .diva, hintsCmd .diva, certCmd .diva,
    specCmd .diva, synthCmd .diva, proveCmd .diva)
  let verify := verifyCmd .diva
  `[Cli|
  diva VIA runDiva; ["dev"]
  "A simple program verifier."
  SUBCOMMANDS:
    run;
    print;
    analyze;
    opt;
    hints;
    cert;
    prove;
    spec;
    synth;
    verify;
    equivCmd;
    ocamlCmd;
    cCmd;
    rustCmd;
    goCmd
]
-- TODO: instead of using different commands for different languages, make diva
-- decide which parser to use by itself

/-- An error, such as an oracle that takes too long, is printed as `error: ...`, with
    the exit code 1. `IO.Process.exit` ends `diva` without waiting for the tasks that
    are still running, such as the `timer` of `waitFor`. -/
unsafe def main (args : List String) : IO UInt32 := do
  -- `proofEnv` loads the tactics of Lean's library, which are added by initializers
  Lean.enableInitializersExecution
  -- `diva --stats FILE CMD ...`: the heartbeats of each Lean check go to `FILE`
  let args ← match args with
    | "--stats" :: f :: rest => do
      CheckFile.statsFile.set (some f)
      pure rest
    | _ => pure args
  let code ← try divaCmd.validate args
    catch e =>
      IO.eprintln s!"error: {e}"
      pure 1
  (← IO.getStdout).flush
  (← IO.getStderr).flush
  IO.Process.exit code.toUInt8
