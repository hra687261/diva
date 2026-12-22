import Cli
import Diva.Cli.Commands
import Diva.Frontend.Sexp
import Diva.Frontend.C

/-!
# Loading a program (trusted)

From the files given on the command line to the program: find the files of the project
(dune, cargo, `compile_commands.json`), then run the frontend of the language on them.

Trusted, like the frontends. It chooses the files that make up the program. If it reads a
wrong file, or leaves one out, the theorems are about a program that isn't the user's.
-/

namespace Diva.Load

open Diva Cli

/-- Why a crate can't be read. -/
inductive CrateIssue where
  | workspace
  /-- The crate depends on `name`, other than `diva-contracts`. -/
  | dependency (name : String)
  | targetWithoutFile
  | noTarget
  | severalBinaries

/-- The text of `i`. -/
def CrateIssue.msg : CrateIssue → String
  | .workspace => "a workspace of several crates isn't supported yet"
  | .dependency name =>
    s!"the dependency `{name}` isn't supported: DIVA reads only the crate and `diva-contracts`"
  | .targetWithoutFile => "`cargo metadata` gives a target without a file"
  | .noTarget => "the crate has no binary and no library"
  | .severalBinaries => "the crate has several binaries: this isn't supported yet"

/-- Why the program can't be loaded. -/
inductive Error where
  /-- The compilation database `db` can't be read. -/
  | database (db msg : String)
  /-- The folder `path` has no file `name`. -/
  | noFile (path name : String)
  | notInDatabase (file : String)
  | noDune
  | noCargo
  | noClang
  /-- A tool (dune, cargo) fails, with its error. -/
  | toolFailed (stderr : String)
  /-- The JSON output of a tool can't be read, with Lean's error. -/
  | badJson (msg : String)
  /-- The output of a frontend isn't an S-expression of the format. -/
  | badSexp (e : Sexp.Error)
  | noDuneRoot
  | undescribedLibrary (dune : String)
  | libraryOutside (dune name : String)
  | libraryMain (dune name : String)
  | noExecutable (dune : String)
  /-- The frontend of `lang`, named `name` in the message, isn't built. -/
  | frontendNotBuilt (lang name : String)
  | crate (manifest : String) (i : CrateIssue)
  | rustModules
  /-- `cmd` can't read the standard input. -/
  | needsFile (cmd : String)
  | goNoFiles
  | severalFilesStdin
  | severalMains (files : List String)
  | severalFilesLang

/-- The text of `e`. -/
def Error.msg : Error → String
  | .database db msg => s!"{db}: {msg}"
  | .noFile path name => s!"the folder {path} has no `{name}`"
  | .notInDatabase file => s!"{file} isn't in the compilation database"
  | .noDune => "reading a dune project needs dune, which isn't in the PATH"
  | .noCargo => "reading a Cargo project needs cargo, which isn't in the PATH"
  | .noClang => "`diva c` reads C files with clang, which isn't in the PATH (`nix develop` has it)"
  | .toolFailed stderr => stderr.trimAsciiEnd.toString
  | .badJson msg => msg
  | .badSexp e => e.msg
  | .noDuneRoot => "`dune describe` gives no root"
  | .undescribedLibrary dune => s!"{dune}: the executable needs a library that dune doesn't describe"
  | .libraryOutside dune name =>
    s!"{dune}: the library `{name}` isn't in the project. DIVA reads only the libraries of the project"
  | .libraryMain dune name =>
    s!"{dune}: the library `{name}` has a main module, `{name}.ml`. It isn't supported yet"
  | .noExecutable dune => s!"{dune} defines no executable"
  | .frontendNotBuilt lang name => s!"the {name} frontend isn't built: run frontend/{lang}/build.sh"
  | .crate manifest i => s!"{manifest}: {i.msg}"
  | .rustModules =>
    "a Rust program is given by its root file or its `Cargo.toml`: the files of its modules come from its `mod` items"
  | .needsFile cmd => s!"`{cmd}` needs a file, not `-`"
  | .goNoFiles => "the Go frontend gives no list of files"
  | .severalFilesStdin => "a program of several files can't be read from the standard input (`-`)"
  | .severalMains files =>
    s!"several files define `main`: {", ".intercalate files}. Give the one to check after the project, as in `diva c analyze build main.c`"
  | .severalFilesLang => "only `diva c` and `diva ocaml` read a program of several files"

/-- Stop with the error `e`. `main` prints it as `error: ...`. -/
private def fail (e : Error) : IO α :=
  throw (IO.userError e.msg)

/-- The JSON value of `x`, or stop with its error. -/
private def ofJson (x : Except String α) : IO α :=
  match x with
  | .ok a => pure a
  | .error msg => fail (.badJson msg)

/-- The S-expression value of `x`, or stop with its error. -/
private def ofSexp (x : Except Sexp.Error α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => fail (.badSexp e)

/-- The contents of `path`, or of the standard input if `path` is `-`. -/
def readSource (path : String) : IO String :=
  if path == "-" then do (← IO.getStdin).readToEnd
  else IO.FS.readFile path

/-- A C file, as clang's compilation database (`compile_commands.json`) gives it: its path,
    the folder where it is compiled, and its flags. -/
structure CFile where
  path : String
  dir : Option String := none
  flags : List String := []

/-- The flags of a compile command, without the compiler, the file `file`, and the flags
    that write files (`-c`, `-o`, `-MD`, ...). -/
def compileFlags (file : String) : List String → List String
  | [] => []
  | x :: rest =>
    if x == file || ["-c", "-MD", "-MMD"].contains x then compileFlags file rest
    -- these flags are followed by a file name
    else if ["-o", "-MF", "-MT", "-MQ"].contains x then
      match rest with
      | [] => []
      | _ :: after => compileFlags file after
    else x :: compileFlags file rest

/-- The path of the file `path`, without `.` and `..`, and relative to the current folder
    when the file is in it. -/
def relativePath (path : String) : IO String := do
  let cwd := (← IO.currentDir).toString ++ "/"
  let path := (← IO.FS.realPath path).toString
  return if path.startsWith cwd then (path.drop cwd.length).toString else path

/-- The C files of the compilation database `db`. A relative folder is in the folder of
    `db`. A path is relative to the current folder when the file is in it. -/
def readCompileCommands (db : String) : IO (List CFile) := do
  let home ← IO.FS.realPath ((System.FilePath.mk db).parent.getD ".")
  let text ← IO.FS.readFile db
  let files : Except String (List CFile) := do
    let entries ← (← Lean.Json.parse text).getArr?
    entries.toList.mapM fun e => do
      let dir : String ← e.getObjValAs? String "directory"
      let file : String ← e.getObjValAs? String "file"
      -- the arguments are a list, or a string where spaces separate them
      let args ← match e.getObjValAs? (List String) "arguments" with
        | .ok args => pure args
        | .error _ => pure (((← e.getObjValAs? String "command").splitOn " ").filter (!·.isEmpty))
      let dir := (home / dir).toString
      return { path := (System.FilePath.mk dir / file).toString, dir := some dir,
               flags := compileFlags file (args.drop 1) }
  let files ← match files with
    | .ok fs => pure fs
    | .error msg => fail (.database db msg)
  files.mapM fun f => return { f with path := ← relativePath f.path }

/-- The file that describes the project given as argument, if one is given: in C, a
    `compile_commands.json`, in OCaml, the `dune` file of an executable, in Rust, a
    `Cargo.toml`, and in Go, a `go.mod`. A folder stands for this file in it. -/
def projectFile (l : Lang) (p : Parsed) : IO (Option System.FilePath) := do
  let some name := (match l with
    | .c => some "compile_commands.json"
    | .ocaml => some "dune"
    | .rust => some "Cargo.toml"
    | .go => some "go.mod"
    | .diva => none) | return none
  let path : System.FilePath := p.positionalArg! "file" |>.as! String
  let file := if ← path.isDir then path / name else path
  if file.fileName != some name then return none
  unless ← file.pathExists do fail (.noFile path.toString name)
  return some file

/-- The C files of the compilation database given as argument, if one is (`projectFile`). -/
def compileCommands (p : Parsed) : IO (Option (List CFile)) := do
  let some db ← projectFile .c p | return none
  return some (← readCompileCommands db.toString)

/-- The files given after a compilation database, by their index in it. The program is
    these files, and the files they need. -/
def chosenFiles (p : Parsed) (fs : List CFile) : IO (List Nat) := do
  let given := ((p.variableArgsAs? String).getD #[]).toList
  given.mapM fun g => do
    let path ← relativePath g
    match fs.findIdx? (·.path == path) with
    | some i => return i
    | none => fail (.notInDatabase g)

/-- The value of the field `(name v)` of the S-expression `x`, a list of fields. -/
def field (name : String) : Sexp → Option Sexp
  | .list xs => xs.findSome? fun
    | .list [.atom n, v] => if n == name then some v else none
    | _ => none
  | _ => none

/-- The text of an atom or of a string. -/
def _root_.Diva.Sexp.name? : Sexp → Option String
  | .atom a | .str a => some a
  | _ => none

/-- An OCaml file of a dune project: its path, and the module of its library if it is in
    one (`Mylib` for the library `mylib`). -/
structure OCamlFile where
  path : String
  library : Option String := none

/-- The `.ml` files of the dune executable defined in the file `dune`, from
    `dune describe`, then the files of the libraries of the project that it needs. The
    file of the main module comes first. A path is relative to the current folder when
    the file is in it. -/
def duneModules (dune : String) : IO (List OCamlFile) := do
  let dir ← IO.FS.realPath ((System.FilePath.mk dune).parent.getD ".")
  let args := #["describe", "workspace", "--lang", "0.1", "--format", "sexp"]
  let out ← try IO.Process.output { cmd := "dune", args, cwd := dir }
    catch _ => fail .noDune
  if out.exitCode != 0 then fail (.toolFailed out.stderr)
  let desc ← ofSexp (Sexp.parse out.stdout)
  let some root := (field "root" desc).bind Sexp.name? | fail .noDuneRoot
  let ctx := ((field "build_context" desc).bind Sexp.name?).getD "_build/default"
  let items := match desc with | .list xs => xs | _ => []
  -- the source of each module of `x`: `_build/default/bin/main.ml` is `bin/main.ml`
  let sources (x : Sexp) : List String :=
    let modules := match field "modules" x with | some (.list ms) => ms | _ => []
    modules.filterMap fun m => do
      let .list [impl] ← field "impl" m | none
      let path ← impl.name?
      guard (path.endsWith ".ml")
      return (System.FilePath.mk root / (path.drop (ctx.length + 1)).toString).toString
  -- the libraries that `x` requires, by their `uid`
  let requires (x : Sexp) : List String :=
    match field "requires" x with | some (.list us) => us.filterMap Sexp.name? | _ => []
  let libraries := items.filterMap fun | .list [.atom "library", lib] => some lib | _ => none
  for item in items do
    let .list [.atom "executables", exe] := item | continue
    let files := sources exe
    unless files.any fun f => (System.FilePath.mk f).parent == some dir do continue
    -- the main module first: `(names (main))` is the file `main.ml`
    let names := match field "names" exe with | some (.list ns) => ns.filterMap Sexp.name? | _ => []
    let isMain (f : String) : Bool := (System.FilePath.mk f).fileStem == names.head?
    let mut all : List OCamlFile :=
      (files.filter isMain ++ files.filter (!isMain ·)).map fun path => { path }
    -- the libraries that the executable needs, and the libraries that they need
    let mut todo := requires exe
    let mut seen : List String := []
    while !todo.isEmpty do
      let u := todo.headD ""
      todo := todo.tail
      if seen.contains u then continue
      seen := u :: seen
      let some lib := libraries.find? fun l => (field "uid" l).bind Sexp.name? == some u
        | fail (.undescribedLibrary dune)
      let name := ((field "name" lib).bind Sexp.name?).getD ""
      if (field "local" lib).bind Sexp.name? != some "true" then
        fail (.libraryOutside dune name)
      let fs := sources lib
      if fs.any fun f => (System.FilePath.mk f).fileStem == some name then
        fail (.libraryMain dune name)
      all := all ++ fs.map fun path => { path, library := some name.capitalize }
      todo := todo ++ requires lib
    return ← all.mapM fun (f : OCamlFile) => return { f with path := ← relativePath f.path }
  fail (.noExecutable dune)

/-- The `.ml` files of the dune executable given as argument, if one is (`projectFile`). -/
def duneProject (p : Parsed) : IO (Option (List OCamlFile)) := do
  let some dune ← projectFile .ocaml p | return none
  return some (← duneModules dune.toString)

/-- The files given as arguments: the file, then the other files after it. -/
def argPaths (p : Parsed) : List String :=
  (p.positionalArg! "file" |>.as! String) :: ((p.variableArgsAs? String).getD #[]).toList

/-- The OCaml files of the program: those of the dune project (`duneProject`), or the
    files given as arguments. Each `.ml` file is followed by its `.mli` file, if there is
    one: the contracts of its `val`s are those of the functions. -/
def ocamlFiles (p : Parsed) : IO (List OCamlFile) := do
  let fs ← match ← duneProject p with
    | some fs => pure fs
    | none => pure ((argPaths p).map fun path => ({ path } : OCamlFile))
  let given := fs.map (·.path)
  let withIntf ← fs.mapM fun f => do
    let intf := f.path ++ "i"
    if f.path.endsWith ".ml" && !given.contains intf && (← System.FilePath.pathExists intf) then
      return [f, { f with path := intf }]
    return [f]
  return withIntf.flatten

/-- The C files of the program: those of the compilation database (`compileCommands`), or
    the files given as arguments. The header `x.h` of each file `x.c` comes just before it,
    if there is one: the contracts of its prototypes are those of the functions. The header
    gets the folder and the flags of `x.c`. -/
def cFiles (p : Parsed) : IO (List CFile) := do
  let fs ← match ← compileCommands p with
    | some fs => pure fs
    | none => pure ((argPaths p).map fun path => ({ path } : CFile))
  let given := fs.map (·.path)
  let withHeaders ← fs.mapM fun f => do
    let header := ((System.FilePath.mk f.path).withExtension "h").toString
    if f.path.endsWith ".c" && !given.contains header && (← System.FilePath.pathExists header) then
      return [{ f with path := header }, f]
    return [f]
  return withHeaders.flatten

/-- The frontend of the language `lang` (`ocaml` or `rust`): the executable
    `{lang}-frontend`, next to the `diva` executable, where `frontend/{lang}/build.sh`
    puts it. `name` is the name of the language in the error. -/
def frontendPath (lang name : String) : IO String := do
  let app ← IO.appPath
  let p := (app.parent.getD ".") / s!"{lang}-frontend"
  unless ← p.pathExists do
    fail (.frontendNotBuilt lang name)
  return p.toString

/-- The root file of the crate described by the file `Cargo.toml` `manifest`, from
    `cargo metadata`, and whether the crate is a library. The crate is its binary if it has
    one, else its library. Its only dependency may be `diva-contracts`. -/
def cargoRoot (manifest : String) : IO (String × Bool) := do
  let issue {α : Type} (i : CrateIssue) : IO α := fail (.crate manifest i)
  let args := #["metadata", "--format-version", "1", "--no-deps", "--offline", "--manifest-path", manifest]
  let out ← try IO.Process.output { cmd := "cargo", args }
    catch _ => fail .noCargo
  if out.exitCode != 0 then fail (.toolFailed out.stderr)
  let info ← ofJson (Lean.Json.parse out.stdout)
  let .ok [pkg] := info.getObjValAs? (List Lean.Json) "packages"
    | issue .workspace
  for d in (pkg.getObjValAs? (List Lean.Json) "dependencies").toOption.getD [] do
    let name := (d.getObjValAs? String "name").toOption.getD ""
    if name != "diva-contracts" then
      issue (.dependency name)
  let targets := (pkg.getObjValAs? (List Lean.Json) "targets").toOption.getD []
  let ofKind (k : String) := targets.filter fun t =>
    ((t.getObjValAs? (List String) "kind").toOption.getD []).contains k
  let root (t : Lean.Json) : IO String :=
    match t.getObjValAs? String "src_path" with
    | .ok path => relativePath path
    | .error _ => issue .targetWithoutFile
  match ofKind "bin", ofKind "lib" with
  | [b], _ => return (← root b, false)
  | [], [l] => return (← root l, true)
  | [], _ => issue .noTarget
  | _, _ => issue .severalBinaries

/-- Stop on the error message `err` of a frontend, or of clang: print it, and exit with 1.
    It has its positions already (`file:line:col: ...`), so it isn't printed as
    `error: ...`, as the other errors are (`main`). -/
def frontendExit {α : Type} (err : String) : IO α := do
  (← IO.getStdout).flush
  IO.eprintln err.trimAsciiEnd.toString
  IO.Process.exit 1

/-- A Rust crate: its files, the root first, and the functions that another crate may
    call (the `pub` functions whose modules are `pub`). -/
structure RustCrate where
  files : List String
  entries : List String
  /-- The crate is the library of a `Cargo.toml`. -/
  library : Bool

/-- The crate given as argument: a `Cargo.toml` (`projectFile`), or its root file. The
    Rust frontend gives the files of its modules, from the `mod` items. -/
def rustCrate (p : Parsed) : IO RustCrate := do
  let (root, library) ← match ← projectFile .rust p with
    | some manifest => cargoRoot manifest.toString
    | none => match argPaths p with
      | [path] => pure (path, false)
      | _ => fail .rustModules
  if root == "-" then fail (.needsFile "diva rust")
  let out ← IO.Process.output { cmd := ← frontendPath "rust" "Rust", args := #["--crate", root] }
  if out.exitCode != 0 then frontendExit out.stderr
  let info ← ofSexp (Sexp.parse out.stdout)
  -- the strings of the field `(kind "a" ...)` of `(crate FIELD ...)`
  let strings (kind : String) : List String := match info with
    | .list xs => (xs.findSome? fun
        | .list (.atom k :: ys) => if k == kind then some (ys.filterMap Sexp.name?) else none
        | _ => none).getD []
    | _ => []
  let files ← (strings "files").mapM relativePath
  return { files, entries := strings "entries", library }

/-- The files of the Go module given as argument (`projectFile`), as the Go frontend reads
    them: the package `main` and the packages of the module that it imports. -/
def goFiles (mod : System.FilePath) : IO (List String) := do
  let out ← IO.Process.output { cmd := ← frontendPath "go" "Go", args := #["--files", mod.toString] }
  if out.exitCode != 0 then frontendExit out.stderr
  match Sexp.parse out.stdout with
  | .ok (.list (_ :: files)) => (files.filterMap Sexp.name?).mapM relativePath
  | _ => fail .goNoFiles

/-- The files of the program: the file given as argument, then the other files given
    after it. The file given may describe a project (`projectFile`), which gives the
    files. In OCaml, each `.ml` file comes with its `.mli` file (`ocamlFiles`). In C, each
    `.c` file comes with its header (`cFiles`). In Rust, the files are those of the crate
    (`rustCrate`). In Go, they are those of the module (`goFiles`). -/
def paths (l : Lang) (p : Parsed) : IO (List String) := do
  match l with
  | .c => return (← cFiles p).map (·.path)
  | .ocaml => return (← ocamlFiles p).map (·.path)
  | .rust => return (← rustCrate p).files
  | .go => if let some mod ← projectFile .go p then return ← goFiles mod
  | .diva => pure ()
  return argPaths p

/-- `t`, with a newline at its end if it has none and isn't empty. -/
def withNewline (t : String) : String :=
  if t.isEmpty || t.endsWith "\n" then t else t ++ "\n"

/-- The files `paths` read as one text (`SourceMap`). Each file ends with a newline, so
    that each file starts a line of the text. -/
def readFiles (paths : List String) : IO SourceMap := do
  if paths.contains "-" then
    fail .severalFilesStdin
  let mut text := ""
  let mut parts := #[]
  for path in paths do
    parts := parts.push (path, text.utf8ByteSize)
    text := text ++ withNewline (← IO.FS.readFile path)
  return .make text parts.toList

/-- The program given as arguments. A program of one file `-` is read from the standard
    input, and its file is `<stdin>`. -/
def readProgram (l : Lang) (p : Parsed) : IO SourceMap := do
  match ← paths l p with
  | [path] => return .ofFile (if path == "-" then "<stdin>" else path) (← readSource path)
  | ps => readFiles ps

/-- The functions that other code may call (see `withEntries`): those of the flag
    `--entry f,g`. Without it, those of a Rust library (`rustCrate`), and none in the other
    programs. -/
def entries (l : Lang) (p : Parsed) : IO (List String) := do
  if let some e := p.flag? "entry" then return (e.as! (Array String)).toList
  if let .rust := l then
    let c ← rustCrate p
    if c.library then return c.entries
  return []

/-- The checks of the C frontend that the flags `--unsigned-overflow-check` and
    `--conversion-check` ask for. -/
def cChecks (p : Parsed) : C.Checks :=
  { unsigned := p.hasFlag "unsigned-overflow-check", conversion := p.hasFlag "conversion-check" }

/-- The C program of the files `files`, read by clang, then translated by DIVA's C
    frontend (`C.translate`). clang reads each file separately, with its flags. `extra` are
    more arguments for clang (`--clang-args`). A translation error is given as a reader that fails, so
    that it has the position of the code in the file. `checks` are the checks of
    `--unsigned-overflow-check` and `--conversion-check` (`cChecks`). -/
def cReader (files : List CFile) (extra : List String := []) (entries : List String := [])
    (chosen : List Nat := []) (checks : C.Checks := {}) :
    IO (Except String (Reader × List TypeHint)) := do
  if files.any (·.path == "-") then fail (.needsFile "diva c")
  let sm ← readFiles (files.map (·.path))
  let cwd ← IO.currentDir
  let mut tus := #[]
  for (f, (_, base)) in files.zip sm.files do
    -- clang runs in the folder of the compile command, so it gets the full path of the file
    let path := if f.dir.isNone || (System.FilePath.mk f.path).isAbsolute then f.path
      else (cwd / f.path).toString
    -- `-x c`: clang reads the file as C, whatever its extension (such as `-o out.new`)
    let args := #["-Xclang", "-ast-dump=json", "-fsyntax-only",
      "-Wno-unused-command-line-argument"] ++ f.flags.toArray ++ extra.toArray ++ #["-x", "c", path]
    let out ← try IO.Process.output { cmd := "clang", args, cwd := f.dir } catch _ => fail .noClang
    -- without clang, the process that would run it fails with this message
    if out.stderr.startsWith "could not execute external process" then fail .noClang
    if out.exitCode != 0 then return .error out.stderr
    let tu ← ofJson (Lean.Json.parse out.stdout)
    tus := tus.push (path, base, tu)
  -- only the files that the program needs: from the files `chosen`, or from the files of
  -- `main` and of the functions `entries`
  let trees := tus.toList.map fun (path, _, tu) => (path, tu)
  let defines (f : String) (i : Nat) : Bool :=
    match trees[i]? with
    | some (path, tu) => (C.definedNames (C.ofFile path (C.inner tu))).contains f
    | none => false
  let indices := List.range trees.length
  let mains := indices.filter (defines "main")
  if chosen.isEmpty && mains.length > 1 then
    fail (.severalMains (mains.map fun i => (files.getD i {path := ""}).path))
  let starts := if !chosen.isEmpty then chosen
    else indices.filter fun i => defines "main" i || entries.any (defines · i)
  let needed := if starts.isEmpty then tus.toList
    else (C.neededFiles trees starts).filterMap (tus[·]?)
  match C.translate needed sm.text checks with
  | .ok (items, types) => return .ok (fun _ => .ok items, types)
  | .error (sp, e) => return .ok (fun _ => .error { pos := some sp.start, kind := .c e }, [])

/-- The OCaml program of the files `files`, translated by the OCaml frontend. With the file
    `main`, only the files that it needs are kept. The commands read the S-expressions of
    the frontend (`Sexp.items`), with the types of the parameters (`Sexp.types`). With
    `wrap`, an integer that overflows wraps around, as in OCaml (`--wrap`). -/
def ocamlReader (files : List OCamlFile) (main : Option String := none) (wrap := false) :
    IO (Except String (Reader × List TypeHint)) := do
  if files.any (·.path == "-") then fail (.needsFile "diva ocaml")
  -- a file of the library `Mylib` is `Mylib:lib/a.ml` for the frontend
  let paths := files.map fun f => match f.library with
    | some l => s!"{l}:{f.path}"
    | none => f.path
  let args := (match main with | some m => #["--main", m] | none => #[]) ++
    (if wrap then #["--wrap"] else #[]) ++ paths.toArray
  let out ← IO.Process.output { cmd := ← frontendPath "ocaml" "OCaml", args }
  if out.exitCode != 0 then return .error out.stderr
  let types ← ofSexp (Sexp.types out.stdout)
  return .ok (fun _ => Sexp.items out.stdout, types)

/-- The Go program of the files `paths` of the package `main`, or of the module given by
    its folder or its `go.mod`, translated by the Go frontend (`frontend/go`). With `wrap`, an
    integer that overflows wraps around, as in Go (`--wrap`). -/
def goReader (paths : List String) (wrap := false) : IO (Except String (Reader × List TypeHint)) := do
  let flags := if wrap then #["--wrap"] else #[]
  let out ← IO.Process.output { cmd := ← frontendPath "go" "Go", args := flags ++ paths.toArray }
  if out.exitCode != 0 then return .error out.stderr
  let types ← ofSexp (Sexp.types out.stdout)
  return .ok (fun _ => Sexp.items out.stdout, types)

/-- The Rust program of the files `paths` of a crate, in the order of `rustCrate`,
    translated by the Rust frontend (`frontend/rust`). With `conversion`, a cast with `as`
    fails when its value doesn't fit in its type (`--conversion-check`). -/
def rustReader (paths : List String) (conversion := false) :
    IO (Except String (Reader × List TypeHint)) := do
  let flags := if conversion then #["--conversion-check"] else #[]
  let out ← IO.Process.output { cmd := ← frontendPath "rust" "Rust", args := flags ++ paths.toArray }
  if out.exitCode != 0 then return .error out.stderr
  let types ← ofSexp (Sexp.types out.stdout)
  return .ok (fun _ => Sexp.items out.stdout, types)

/-- The reader of the files `paths` in the language `l`, and the types of its parameters.
    DIVA's parser gives no types. Only C, OCaml, Rust and Go programs may have several files.
    clang also looks for headers in the folders `dirs`. -/
def readerAt (l : Lang) (p : Parsed) (paths : List String) (dirs : List String := []) :
    IO (Except String (Reader × List TypeHint)) := do
  match l, paths with
  | .diva, [_] => return .ok (parseItemsLoc, [])
  | .rust, _ => rustReader paths (p.hasFlag "conversion-check")
  | .go, paths =>
    -- a module: the frontend reads its files again (`goFiles`)
    match ← projectFile .go p, paths with
    | some mod, _ => goReader [mod.toString] (p.hasFlag "wrap")
    | none, paths => goReader paths (p.hasFlag "wrap")
  | .ocaml, _ =>
    -- in a dune project, the first file is the main module: the others may not all be
    -- needed. The files keep their library, in the same order (`ocamlFiles`).
    let main := if (← projectFile .ocaml p).isSome then paths.head? else none
    ocamlReader (paths.zipWith (fun path f => { f with path }) (← ocamlFiles p)) main
      (p.hasFlag "wrap")
  | .c, _ =>
    let extra := ((p.flag? "clang-args").map (·.as! String)).getD ""
    let includes := dirs.flatMap fun d => ["-I", d]
    -- the files keep their folder and their flags, in the same order (`cFiles`)
    let fs ← cFiles p
    let files := paths.zipWith (fun path f => { f with path }) fs
    let chosen ← if (← projectFile .c p).isSome then chosenFiles p fs else pure []
    cReader files (includes ++ (extra.splitOn " ").filter (!·.isEmpty)) (← entries .c p) chosen
      (cChecks p)
  | _, _ => fail .severalFilesLang

/-- How the commands read the files `paths` (`readerAt`). An error of the frontend stops
    `diva` (`frontendExit`). -/
def readerOrExit (l : Lang) (p : Parsed) (paths : List String) : IO (Reader × List TypeHint) := do
  match ← readerAt l p paths with
  | .ok r => return r
  | .error msg => frontendExit msg

/-- How the commands read the files given as arguments (`readerOrExit`). -/
def fileReader (l : Lang) (p : Parsed) : IO (Reader × List TypeHint) := do
  readerOrExit l p (← paths l p)

/-- The folder of the file `path`, for clang's `-I`. -/
def folder (path : String) : String :=
  match (System.FilePath.mk path).parent with
  | some d => if d.toString.isEmpty then "." else d.toString
  | none => "."

/-- The items of the program `prog` in the language `l`, in the source and after the
    frontend (`Reader.both`), or the reader's error. For OCaml and C, each file of `prog`
    is written to a temporary folder, with the name of the file given as argument. clang
    also looks for headers in the folders of the files given as arguments. -/
def readText (l : Lang) (p : Parsed) (prog : SourceMap) :
    IO (Except ReadError (List Src.Item × List Item)) := do
  if let .diva := l then return (parseItemsLoc.both prog.text).mapError (.src prog)
  let paths ← paths l p
  let tmp ← IO.FS.createTempDir
  let mut files := #[]
  for ((path, (_, text)), i) in (paths.zip prog.split).zipIdx do
    -- one folder per file: two files may have the same name
    let dir := tmp / toString i
    IO.FS.createDirAll dir
    let file := dir / ((System.FilePath.mk path).fileName.getD "program")
    IO.FS.writeFile file text
    files := files.push file.toString
  try
    match ← readerAt l p files.toList (paths.map folder) with
    | .ok (read, _) => return (read.both prog.text).mapError (.src prog)
    | .error msg =>
      -- the frontend names the temporary files: the message names the files given
      -- as arguments instead
      return .error (.tool ((files.toList.zip paths).foldl
        (fun m (file, path) => m.replace file path) msg.trimAsciiEnd.toString))
  catch e => return .error (.tool e.toString)

/-- How the commands read the program (`fileReader`, without the types). In DIVA's syntax,
    integers have no bound. -/
def reader (l : Lang) (p : Parsed) : IO Reader := return (← fileReader l p).1

/-- The language of the file `path`, from its extension: `.c`, `.ml`, `.rs`, else DIVA's
    syntax. -/
def langOf (path : String) : Lang :=
  match (System.FilePath.mk path).extension with
  | some "c" => .c
  | some "ml" => .ocaml
  | some "rs" => .rust
  | some "go" => .go
  | _ => .diva

/-- The file `path` alone, as a program in its language (`langOf`): its language, its
    text and its reader. For `equiv`, which reads two programs. -/
def fileProgram (p : Parsed) (path : String) : IO (Lang × SourceMap × Reader) := do
  let l := langOf path
  let extra := ((p.flag? "clang-args").map (·.as! String)).getD ""
  let r ← match l with
    | .diva => pure (.ok (parseItemsLoc, []))
    | .c => cReader [{ path }] ((extra.splitOn " ").filter (!·.isEmpty)) (checks := cChecks p)
    | .ocaml => ocamlReader [{ path }] (wrap := p.hasFlag "wrap")
    | .rust => rustReader [path] (p.hasFlag "conversion-check")
    | .go => goReader [path] (p.hasFlag "wrap")
  match r with
  | .ok (read, _) => return (l, .ofFile path (← readSource path), read)
  | .error msg => frontendExit msg

end Diva.Load
