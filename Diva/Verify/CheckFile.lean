import Lean

/-!
# Checking a Lean file inside `diva` (trusted)

`run` checks a Lean file as the command `lean` does, but inside `diva`. Running it inside
`diva` lets `run` look at the theorems that Lean accepted, and reject those that use the
axiom `sorryAx` (Lean only warns about `sorry`). `imported` imports each list of modules once,
since importing them again in the same process gives an environment without them.

TODO: each check runs Lean on the whole file again, even if one proof changed. Bisect the
file, keeping only what a proof needs.
-/

namespace Diva.CheckFile

open Lean Elab

/-- The axioms that a proof may use. `native_decide` and `decide +native` use other
    axioms, such as `Lean.ofReduceBool`. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The environments imported so far, with the list of modules of each one. -/
initialize importedRef : IO.Ref (List (Array Import × Environment)) ← IO.mkRef []

/-- The environment of the modules `imports`. They are imported only the first time.
    The modules must be in Lean's search path. -/
def imported (imports : Array Import) : IO Environment := do
  if let some (_, env) := (← importedRef.get).find? (·.1 == imports) then return env
  let env ← importModules imports {} (loadExts := true)
  importedRef.modify ((imports, env) :: ·)
  return env

/-- The environment of the modules that the file `input` imports (its `import` lines),
    with the parser state after these lines. -/
def header (inputCtx : Parser.InputContext) :
    IO (Environment × Parser.ModuleParserState) := do
  let (header, parserState, _) ← Parser.parseHeader inputCtx
  return (← imported (HeaderSyntax.imports header), parserState)

/-- The commands of a file from the parser state `ps`, elaborated one after the other on the
    current thread, from the state `st`. Gives the state after them, and their messages
    after `acc`. -/
partial def elabOnThread (inputCtx : Parser.InputContext) (ps : Parser.ModuleParserState)
    (st : Command.State) (acc : List Message) : IO (Command.State × List Message) := do
  let scope := st.scopes.head!
  let pmctx := { env := st.env, options := scope.opts, currNamespace := scope.currNamespace,
                 openDecls := scope.openDecls }
  let (cmd, ps', parsed) := Parser.parseCommand inputCtx pmctx ps {}
  let ctx : Command.Context :=
    { cmdPos := ps.pos, fileName := inputCtx.fileName, fileMap := inputCtx.fileMap,
      snap? := none, cancelTk? := none }
  match ← ((Command.elabCommandTopLevel cmd ctx).run st).toIO' with
  | .error e => throw (IO.userError s!"internal error of Lean: {← e.toMessageData.toString}")
  | .ok ((), st') =>
    -- the messages of this command: `elabCommandTopLevel` clears them at the next one
    let mut msgs := parsed.toList ++ st'.messages.toList
    for t in st'.snapshotTasks do
      for snap in t.get.getAll do
        msgs := msgs ++ snap.diagnostics.msgLog.toList
    let st' := { st' with snapshotTasks := #[] }
    if Parser.isTerminalCommand cmd then return (st', acc ++ msgs)
    elabOnThread inputCtx ps' st' (acc ++ msgs)

/-- The environment and Lean's messages after Lean checks the file `input`, named `fileName`.
    With `stats`, it checks on this thread only, so that Lean counts all the heartbeats, and
    adds `fileName heartbeats` to the file `stats`. Otherwise it checks in parallel. -/
def elabFile (fileName input : String) (stats : Option System.FilePath := none) :
    IO (Environment × List Message) := do
  let inputCtx := Parser.mkInputContext input fileName
  let (env, parserState) ← header inputCtx
  match stats with
  | none =>
    let opts := Elab.async.set {} true
    let s ← IO.processCommands inputCtx parserState (Command.mkState env {} opts)
    return (s.commandState.env, s.commandState.messages.toList)
  | some f =>
    let opts := Elab.async.set {} false
    let before ← IO.getNumHeartbeats
    let (st, msgs) ← elabOnThread inputCtx parserState (Command.mkState env {} opts) []
    let n := ((← IO.getNumHeartbeats) - before) / 1000
    IO.FS.withFile f .append fun h => h.putStrLn s!"{fileName} {n}"
    return (st.env, msgs)

/-- `collectAxioms` needs a monad that holds an environment. -/
instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

/-- The axioms that the theorem `n` uses, other than `standardAxioms`. -/
def otherAxioms (env : Environment) (n : Name) : List Name :=
  ((collectAxioms n : StateM Environment _).run' env).toList.filter
    (!standardAxioms.contains ·)

/-- An error, in Lean's format `file:line:col: error: ...`, for each theorem of `input`
    that uses other axioms than `standardAxioms`. A theorem is found by its line
    `theorem name ...`. -/
def axiomErrors (env : Environment) (fileName input : String) : List String :=
  (input.splitOn "\n").zipIdx.filterMap fun (l, i) =>
    if !l.startsWith "theorem " then none
    else
      let name := ((l.drop 8).toString.splitOn " ").headD ""
      match otherAxioms env name.toName with
      | [] => none
      | axs => some s!"{fileName}:{i + 1}:0: error: `{name}` uses the axioms {axs}, so it isn't proved"

/-- The file where `run` adds a line `fileName heartbeats` for each file it checks, given by
    `diva --stats FILE`. A heartbeat is Lean's unit of work, as in `maxHeartbeats`: 1000
    memory allocations. The count is the same at each run, unlike the time. -/
initialize statsFile : IO.Ref (Option System.FilePath) ← IO.mkRef none

/-- Check the file `input`, named `fileName`, with Lean. If Lean accepts it, and its
    theorems use only `standardAxioms`, the result is `none`. Otherwise it is
    `some errors`, where `errors` are Lean's errors, or the errors of `axiomErrors`.
    The axioms are checked only if Lean has no error. With `statsFile`, it writes the heartbeats (`elabFile`). -/
def run (fileName input : String) : IO (Option String) := do
  let (env, messages) ← elabFile fileName input (← statsFile.get)
  let errors ← messages.filter (·.severity == .error) |>.mapM (·.toString)
  if !errors.isEmpty then return some (String.join errors)
  match axiomErrors env fileName input with
  | [] => return none
  | errs => return some ("\n".intercalate errs ++ "\n")

end Diva.CheckFile
