import Diva
import Cli

/-! The `diva` executable's command-line interface. -/

open Diva Cli

/-- The contents of `path`, or of the standard input if `path` is `-`. -/
def readSource (path : String) : IO String :=
  if path == "-" then do (← IO.getStdin).readToEnd
  else IO.FS.readFile path

/-- Print `msg` on the standard error as `[diva] msg`, unless the flag `--quiet` is given.
    These lines say what `diva` is doing, so that the standard output stays the
    result alone. -/
def log (p : Parsed) (msg : String) : IO Unit :=
  unless p.hasFlag "quiet" do IO.eprintln s!"[diva] {msg}"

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
  let files ← IO.ofExcept (files.mapError fun msg => IO.userError s!"{db}: {msg}")
  files.mapM fun f => return { f with path := ← relativePath f.path }

/-- The file that describes the project given as argument, if one is given: in C, a
    `compile_commands.json`, in OCaml, the `dune` file of an executable, and in Rust, a
    `Cargo.toml`. A folder stands for this file in it. -/
def projectFile (l : Lang) (p : Parsed) : IO (Option System.FilePath) := do
  let some name := (match l with
    | .c => some "compile_commands.json"
    | .ocaml => some "dune"
    | .rust => some "Cargo.toml"
    | .diva => none) | return none
  let path : System.FilePath := p.positionalArg! "file" |>.as! String
  let file := if ← path.isDir then path / name else path
  if file.fileName != some name then return none
  unless ← file.pathExists do throw (IO.userError s!"the folder {path} has no `{name}`")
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
    | none => throw (IO.userError s!"{g} isn't in the compilation database")

/-- The value of the field `(name v)` of the S-expression `x`, a list of fields. -/
def field (name : String) : Sexp → Option Sexp
  | .list xs => xs.findSome? fun
    | .list [.atom n, v] => if n == name then some v else none
    | _ => none
  | _ => none

/-- The text of an atom or of a string. -/
def Diva.Sexp.name? : Sexp → Option String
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
    catch _ => throw (IO.userError "reading a dune project needs dune, which isn't in the PATH")
  if out.exitCode != 0 then throw (IO.userError out.stderr.trimAsciiEnd.toString)
  let desc ← IO.ofExcept ((Sexp.parse out.stdout).mapError IO.userError)
  let some root := (field "root" desc).bind Sexp.name? | throw (IO.userError "`dune describe` gives no root")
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
        | throw (IO.userError s!"{dune}: the executable needs a library that dune doesn't describe")
      let name := ((field "name" lib).bind Sexp.name?).getD ""
      if (field "local" lib).bind Sexp.name? != some "true" then
        throw (IO.userError s!"{dune}: the library `{name}` isn't in the project. DIVA reads only the libraries of the project")
      let fs := sources lib
      if fs.any fun f => (System.FilePath.mk f).fileStem == some name then
        throw (IO.userError s!"{dune}: the library `{name}` has a main module, `{name}.ml`. It isn't supported yet")
      all := all ++ fs.map fun path => { path, library := some name.capitalize }
      todo := todo ++ requires lib
    return ← all.mapM fun (f : OCamlFile) => return { f with path := ← relativePath f.path }
  throw (IO.userError s!"{dune} defines no executable")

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
    throw (IO.userError s!"the {name} frontend isn't built: run frontend/{lang}/build.sh")
  return p.toString

/-- The root file of the crate described by the file `Cargo.toml` `manifest`, from
    `cargo metadata`, and whether the crate is a library. The crate is its binary if it has
    one, else its library. Its only dependency may be `diva-contracts`. -/
def cargoRoot (manifest : String) : IO (String × Bool) := do
  let fail {α : Type} (msg : String) : IO α := throw (IO.userError s!"{manifest}: {msg}")
  let args := #["metadata", "--format-version", "1", "--no-deps", "--offline", "--manifest-path", manifest]
  let out ← try IO.Process.output { cmd := "cargo", args }
    catch _ => throw (IO.userError "reading a Cargo project needs cargo, which isn't in the PATH")
  if out.exitCode != 0 then throw (IO.userError out.stderr.trimAsciiEnd.toString)
  let info ← IO.ofExcept ((Lean.Json.parse out.stdout).mapError IO.userError)
  let .ok [pkg] := info.getObjValAs? (List Lean.Json) "packages"
    | fail "a workspace of several crates isn't supported yet"
  for d in (pkg.getObjValAs? (List Lean.Json) "dependencies").toOption.getD [] do
    let name := (d.getObjValAs? String "name").toOption.getD ""
    if name != "diva-contracts" then
      fail s!"the dependency `{name}` isn't supported: DIVA reads only the crate and `diva-contracts`"
  let targets := (pkg.getObjValAs? (List Lean.Json) "targets").toOption.getD []
  let ofKind (k : String) := targets.filter fun t =>
    ((t.getObjValAs? (List String) "kind").toOption.getD []).contains k
  let root (t : Lean.Json) : IO String :=
    match t.getObjValAs? String "src_path" with
    | .ok path => relativePath path
    | .error _ => fail "`cargo metadata` gives a target without a file"
  match ofKind "bin", ofKind "lib" with
  | [b], _ => return (← root b, false)
  | [], [l] => return (← root l, true)
  | [], _ => fail "the crate has no binary and no library"
  | _, _ => fail "the crate has several binaries: this isn't supported yet"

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
      | _ => throw (IO.userError "a Rust program is given by its root file or its `Cargo.toml`: the files of its modules come from its `mod` items")
  if root == "-" then throw (IO.userError "`diva rust` needs a file, not `-`")
  let out ← IO.Process.output { cmd := ← frontendPath "rust" "Rust", args := #["--crate", root] }
  if out.exitCode != 0 then frontendExit out.stderr
  let info ← IO.ofExcept ((Sexp.parse out.stdout).mapError IO.userError)
  -- the strings of the field `(kind "a" ...)` of `(crate FIELD ...)`
  let strings (kind : String) : List String := match info with
    | .list xs => (xs.findSome? fun
        | .list (.atom k :: ys) => if k == kind then some (ys.filterMap Sexp.name?) else none
        | _ => none).getD []
    | _ => []
  let files ← (strings "files").mapM relativePath
  return { files, entries := strings "entries", library }

/-- The files of the program: the file given as argument, then the other files given
    after it. The file given may describe a project (`projectFile`), which gives the
    files. In OCaml, each `.ml` file comes with its `.mli` file (`ocamlFiles`). In C, each
    `.c` file comes with its header (`cFiles`). In Rust, the files are those of the crate
    (`rustCrate`). -/
def paths (l : Lang) (p : Parsed) : IO (List String) := do
  match l with
  | .c => return (← cFiles p).map (·.path)
  | .ocaml => return (← ocamlFiles p).map (·.path)
  | .rust => return (← rustCrate p).files
  | .diva => pure ()
  return argPaths p

/-- `t`, with a newline at its end if it has none and isn't empty. -/
def withNewline (t : String) : String :=
  if t.isEmpty || t.endsWith "\n" then t else t ++ "\n"

/-- The files `paths` read as one text (`SourceMap`). Each file ends with a newline, so
    that each file starts a line of the text. -/
def readFiles (paths : List String) : IO SourceMap := do
  if paths.contains "-" then
    throw (IO.userError "a program of several files can't be read from the standard input (`-`)")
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

/-- The C program of the files `files`, read by clang, then translated by DIVA's C
    frontend (`C.translate`). clang reads each file separately, with its flags. `extra` are
    more arguments for clang (`--clang-args`). A translation error is given as a reader that fails, so
    that it has the position of the code in the file. -/
def cReader (files : List CFile) (extra : List String := []) (entries : List String := [])
    (chosen : List Nat := []) : IO (Except String (Reader × List TypeHint)) := do
  if files.any (·.path == "-") then throw (IO.userError "`diva c` needs a file, not `-`")
  let noClang := IO.userError
    "`diva c` reads C files with clang, which isn't in the PATH (`nix develop` has it)"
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
    let out ← try IO.Process.output { cmd := "clang", args, cwd := f.dir } catch _ => throw noClang
    -- without clang, the process that would run it fails with this message
    if out.stderr.startsWith "could not execute external process" then throw noClang
    if out.exitCode != 0 then return .error out.stderr
    let tu ← IO.ofExcept ((Lean.Json.parse out.stdout).mapError IO.userError)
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
    let names := ", ".intercalate (mains.map fun i => (files.getD i {path := ""}).path)
    throw (IO.userError s!"several files define `main`: {names}. Give the one to check after the project, as in `diva c check build main.c`")
  let starts := if !chosen.isEmpty then chosen
    else indices.filter fun i => defines "main" i || entries.any (defines · i)
  let needed := if starts.isEmpty then tus.toList
    else (C.neededFiles trees starts).filterMap (tus[·]?)
  match C.translate needed sm.text with
  | .ok (items, types) => return .ok (fun _ => .ok items, types)
  | .error (sp, msg) => return .ok (fun _ => .error { pos := some sp.start, msg }, [])

/-- The OCaml program of the files `files`, translated by the OCaml frontend. With the file
    `main`, only the files that it needs are kept. The commands read the S-expressions of
    the frontend (`Sexp.items`), with the types of the parameters (`Sexp.types`). -/
def ocamlReader (files : List OCamlFile) (main : Option String := none) :
    IO (Except String (Reader × List TypeHint)) := do
  if files.any (·.path == "-") then throw (IO.userError "`diva ocaml` needs a file, not `-`")
  -- a file of the library `Mylib` is `Mylib:lib/a.ml` for the frontend
  let paths := files.map fun f => match f.library with
    | some l => s!"{l}:{f.path}"
    | none => f.path
  let args := (match main with | some m => #["--main", m] | none => #[]) ++ paths.toArray
  let out ← IO.Process.output { cmd := ← frontendPath "ocaml" "OCaml", args }
  if out.exitCode != 0 then return .error out.stderr
  let types ← IO.ofExcept ((Sexp.types out.stdout).mapError IO.userError)
  return .ok (fun _ => Sexp.items out.stdout, types)

/-- The Rust program of the files `paths` of a crate, in the order of `rustCrate`,
    translated by the Rust frontend (`frontend/rust`). -/
def rustReader (paths : List String) : IO (Except String (Reader × List TypeHint)) := do
  let out ← IO.Process.output { cmd := ← frontendPath "rust" "Rust", args := paths.toArray }
  if out.exitCode != 0 then return .error out.stderr
  let types ← IO.ofExcept ((Sexp.types out.stdout).mapError IO.userError)
  return .ok (fun _ => Sexp.items out.stdout, types)

/-- The reader of the files `paths` in the language `l`, and the types of its parameters.
    DIVA's parser gives no types. Only C and OCaml programs may have several files.
    clang also looks for headers in the folders `dirs`. -/
def readerAt (l : Lang) (p : Parsed) (paths : List String) (dirs : List String := []) :
    IO (Except String (Reader × List TypeHint)) := do
  match l, paths with
  | .diva, [_] => return .ok (parseItemsLoc, [])
  | .rust, _ => rustReader paths
  | .ocaml, _ =>
    -- in a dune project, the first file is the main module: the others may not all be
    -- needed. The files keep their library, in the same order (`ocamlFiles`).
    let main := if (← projectFile .ocaml p).isSome then paths.head? else none
    ocamlReader (paths.zipWith (fun path f => { f with path }) (← ocamlFiles p)) main
  | .c, _ =>
    let extra := ((p.flag? "clang-args").map (·.as! String)).getD ""
    let includes := dirs.flatMap fun d => ["-I", d]
    -- the files keep their folder and their flags, in the same order (`cFiles`)
    let fs ← cFiles p
    let files := paths.zipWith (fun path f => { f with path }) fs
    let chosen ← if (← projectFile .c p).isSome then chosenFiles p fs else pure []
    cReader files (includes ++ (extra.splitOn " ").filter (!·.isEmpty)) (← entries .c p) chosen
  | _, _ => throw (IO.userError "only `diva c` and `diva ocaml` read a program of several files")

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
    IO (Except String (List Src.Item × List Item)) := do
  if let .diva := l then return (parseItemsLoc.both prog.text).mapError prog.error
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
    | .ok (read, _) => return (read.both prog.text).mapError prog.error
    | .error msg =>
      -- the frontend names the temporary files: the message names the files given
      -- as arguments instead
      return .error ((files.toList.zip paths).foldl
        (fun m (file, path) => m.replace file path) msg.trimAsciiEnd.toString)
  catch e => return .error e.toString

/-- How the commands read the program (`fileReader`, without the types). In DIVA's syntax,
    integers have no bound. -/
def reader (l : Lang) (p : Parsed) : IO Reader := return (← fileReader l p).1

/-- Runs `cmd`, which may do IO, on the file given as argument, and prints its
    result. -/
def runWith' (l : Lang) (cmd : SourceMap → IO Commands.Result) (p : Parsed) : IO UInt32 := do
  let r ← cmd (← readProgram l p)
  for l in r.out do IO.println l
  (← IO.getStdout).flush
  for l in r.err do IO.eprintln l
  return r.code

/-- The value of the flag `--fuel`: how deep a run may go, for `run`, and for the calls on
    literals that `check` computes (100000 by default, see `Inline.expand`). -/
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

/-- The settings of the inference of hints, from the flags `--depth`, `--hint-rounds` and
    `--widen-after` (see `InferOptions` for the defaults). -/
def inferOptions (p : Parsed) : AbsInt.InferOptions :=
  let d : AbsInt.InferOptions := {}
  { depth := (p.flag? "depth").map (·.as! Nat) |>.getD d.depth
    rounds := (p.flag? "hint-rounds").map (·.as! Nat) |>.getD d.rounds
    delay := (p.flag? "widen-after").map (·.as! Nat) |>.getD d.delay }

/-- The oracle that runs the shell command `cmd` for each question, and returns its
    answer. If the flag `--timeout N` is given, `cmd` is stopped after `N` seconds.
    Each question is logged, with its number. -/
def oracleOf (p : Parsed) (cmd : String) : IO (String → IO String) := do
  let asked ← IO.mkRef 0
  return fun question => do
    asked.modify (· + 1)
    log p s!"asking the oracle `{cmd}` (question {← asked.get})"
    askCommand cmd ((p.flag? "timeout").map (·.as! Nat)) question

/-- `diva check`. With `--oracle CMD`, the shell command `CMD` (an LLM, for example)
    is asked for hints when the check fails. `diva` checks them. -/
def runCheck (l : Lang) (p : Parsed) : IO UInt32 :=
  match p.flag? "oracle" with
  | none => do
    let (read, types) ← fileReader l p
    runWith l (Commands.check (inference := inferOptions p) (fuel := some (fuel p))
      (read := read) (types := types) (entries := ← entries l p)) p
  | some cmd => do
    let (read, types) ← fileReader l p
    runWith' l (Commands.checkOracle (← oracleOf p (cmd.as! String)) (rounds p)
      (inference := inferOptions p) (fuel := some (fuel p)) (read := read)
      (types := types) (entries := ← entries l p)) p

def runHints (l : Lang) (p : Parsed) : IO UInt32 := do
  let (read, types) ← fileReader l p
  runWith l (Commands.hints (inference := inferOptions p)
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

/-- The environment of the files that `diva prove` writes: Lean's own modules, and
    `Diva.Wp`. It has the tactics, which `ParseProof.check` needs to parse a proof.
    `main` must run `Lean.enableInitializersExecution` first. -/
def proofEnv : IO Lean.Environment := do
  initSearchPath
  return (← CheckFile.header (Lean.Parser.mkInputContext "import Diva.Verify.Wp" "<header>")).1

/-- The parts of the contracts that Lean can't prove, when it rejects the file of `prove`
    with `errors` (`Commands.clauseFile`, checked without writing it). -/
def clauseNotes (p : Parsed) (read : Reader) (sm : SourceMap) (errors : String) :
    IO (List String) := do
  let some o := Commands.clauseFile sm.text errors
    (infer := p.hasFlag "infer") (read := read) (inference := inferOptions p) | return []
  log p "the proof failed: checking each clause"
  initSearchPath
  match ← CheckFile.run "checks.lean" o.text with
  | none => return []
  | some errs => return Commands.clauseMessages sm o errs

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
  for l in r.err do IO.eprintln l
  if r.code != 0 then return r.code
  IO.FS.writeFile output ("\n".intercalate r.out)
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
  writeAndCheck l (Commands.cert (inference := inferOptions p) (fuel := some (fuel p)) (read := ← reader l p)) "cert.lean"
    "certificate checked by Lean: the program never fails" p

/-- `diva opt`: print the optimised program. With `--cert`, write the certificate of the
    optimisation instead, a Lean file stating that the two programs are equivalent. -/
def runOpt (l : Lang) (p : Parsed) : IO UInt32 := do
  let infer := p.hasFlag "infer"
  if p.hasFlag "cert" then
    writeAndCheck l (Commands.optCert (infer := infer) (inference := inferOptions p) (read := ← reader l p)) "opt.lean"
      "certificate checked by Lean: the optimised program is equivalent to the program" p
  else runWith l (Commands.opt (infer := infer) (inference := inferOptions p) (read := ← reader l p)) p

/-- `diva prove`: write a Lean file stating that the functions meet their contracts.
    With `--oracle CMD`, the command `CMD` completes the proofs that Lean doesn't accept.
    If Lean rejects the file, the calls that `check` says may break a `requires`, and the
    functions with a contract and a loop, are printed before Lean's errors. -/
def runProve (l : Lang) (p : Parsed) : IO UInt32 :=
  match p.flag? "oracle" with
  | none => do
    let (read, types) ← fileReader l p
    writeAndCheck l (Commands.prove l (infer := p.hasFlag "infer") (inference := inferOptions p) (read := read))
      "prove.lean"
      "checked by Lean: the functions meet their contracts, and the top-level expressions don't fail" p
      (explain := fun sm =>
        Commands.brokenRequires sm (inference := inferOptions p) (fuel := some (fuel p)) (read := read)
          (types := types) ++
        Commands.loopNotes sm.text (read := read))
      (diagnose := clauseNotes p read)
  | some cmd => do
    let output ← outFile l p "prove.lean"
    let lean (file : String) : IO (Option String) := do
      IO.FS.writeFile output file
      runLean p output
    let check := ParseProof.check (← proofEnv)
    runWith' l (Commands.proveOracle l (← oracleOf p (cmd.as! String)) lean check (rounds p)
      (read := ← reader l p)) p

/-- For `spec` and `synth`: write the file of `diva prove` to `--lean`, or to a
    temporary folder, and run Lean on it. -/
def leanChecker (p : Parsed) : IO (String → IO (Option String)) := do
  let output ← match p.flag? "lean" with
    | some f => pure (f.as! String)
    | none => pure ((← IO.FS.createTempDir) / "prove.lean").toString
  return fun file => do
    IO.FS.writeFile output file
    runLean p output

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
  for l in r.out do IO.println l
  (← IO.getStdout).flush
  for l in r.err do IO.eprintln l

/-- `diva verify`: run the commands that apply to the file, then print a summary.
    1. With `--oracle CMD`: `synth` writes the code of the stubs, then `spec` writes the
       missing contracts. Each one updates the file, as the command does.
    2. `check` looks for runtime errors.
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
      if r.out.any (·.startsWith "wrote ") then
        if need.isEmpty then
          summary := summary.push "the oracle wrote the loop invariants that Lean needed, and Lean proved them"
        file := target
  -- 2. `check`
  let (sm, read, types) ← program l p file
  let r := Commands.check sm (read := read) (types := types)
    (entries := ← entries l p) (inference := inferOptions p) (fuel := some (fuel p))
  printResult r
  let mut ok := r.code == 0
  -- `check` says whether the absence of runtime errors is proved
  summary := summary.push (if !ok then "the program may fail: see the messages of `check` above"
    else if r.out == ["no runtime error is possible"] then "no runtime error is possible"
    else "no runtime error found, but not proved: see the message of `check` above")
  -- 3. `prove`, if a function has a contract
  if !ContractOracle.noContract ((read.items sm.text).toOption.getD []) then
    let r := Commands.prove l sm (read := read) (inference := inferOptions p)
      (infer := p.hasFlag "infer")
    if r.code != 0 then
      printResult r
      return r.code
    match ← (← leanChecker p) ("\n".intercalate r.out) with
    | none => summary := summary.push "Lean proved that the functions meet their contracts"
    | some errors =>
      for l in Commands.brokenRequires sm (read := read) (types := types)
          (inference := inferOptions p) (fuel := some (fuel p)) ++ Commands.loopNotes sm.text (read := read) do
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

def clangArgsDoc :=
  "With `diva c`: more arguments for clang, separated by spaces, such as `-I include -DN=3 -std=c11`."

/-- The help of the argument `file`, in the language `l`. -/
def fileDoc : Lang → String
  | .diva => "The program (`-` reads the standard input)."
  | .ocaml => "The program: a `.ml` file, the `dune` file of an executable, or its folder."
  | .c => "The program: a `.c` file, a `compile_commands.json`, or its folder."
  | .rust => "The program: the root file of a crate (such as `main.rs`), a `Cargo.toml`, or its folder."

/-- The help of the other files given as arguments, in the language `l`. -/
def moreDoc : Lang → String
  | .diva => "Not used: a program in DIVA's syntax has one file."
  | .ocaml => "The other `.ml` files of the program, in any order."
  | .c => "The other `.c` files of the program."
  | .rust => "Not used: the files of the modules come from the `mod` items."

def roundsDoc := "How many times to ask the oracle (3 by default)."

def depthDoc :=
  "How deep the inferred hints describe the parts of lists and other ADT values (5 by default). Deeper hints are more precise for nested data, but the inference is slower."

def hintRoundsDoc :=
  "The most rounds of the inference of hints (10 by default): it grows the hints for at most this many rounds, then shrinks them for at most this many rounds. More rounds can find hints for code reached late, such as functions called inside other functions, but the inference is slower."

def widenAfterDoc :=
  "The rounds of the inference of hints that join the values found, before it widens them (3 by default). Widening makes the hints converge, but loses precision: a bound that keeps moving becomes infinite."

def fuelDoc :=
  "How deep a run may go: how many calls, one inside the other (100000 by default). `run` stops with `out of fuel` beyond it. `check` runs each call whose arguments are literals and uses its result if the run ends within the fuel."

def entryDoc :=
  "Functions that other code may call, as in a library, separated by commas: after the top-level code, each one is checked for all the arguments of its OCaml type (with `diva ocaml`), or for any argument. Without it, a function that nothing calls never runs, so it can't fail."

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
  ARGS:
    file : String; fileHelp
    ...more : String; moreHelp
]

def checkOracleDoc := oracleDoc ++ " It proposes hints, which are checked."

/-- `check`, for a file in the language `l`. -/
def checkCmd (l : Lang) : Cmd :=
  let go := runCheck l
  let fileHelp := fileDoc l
  let moreHelp := moreDoc l
  `[Cli|
  check VIA go;
  "Say where the program may fail. Exits with 1 if it may fail."
  FLAGS:
    entry : Array String; entryDoc
    depth : Nat; depthDoc
    "hint-rounds" : Nat; hintRoundsDoc
    "widen-after" : Nat; widenAfterDoc
    fuel : Nat; fuelDoc
    oracle : String; checkOracleDoc
    rounds : Nat; roundsDoc
    timeout : Nat; timeoutDoc
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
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
    depth : Nat; depthDoc
    "hint-rounds" : Nat; hintRoundsDoc
    "widen-after" : Nat; widenAfterDoc
    infer; "Give each function without a contract the contract that the analysis infers (see `diva hints`). Its `requires` is checked at run time, and the optimizer uses it."
    cert; "Write a certificate instead: a Lean file stating that the optimized program is equivalent to the program."
    check; "With `--cert`, also run Lean on the certificate. Exits with 1 if Lean rejects it."
    o, output : String; "With `--cert`, the certificate file to write. By default `<name>.lean` for `<name>.ml`, `opt.lean` for `-`."
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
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
    depth : Nat; depthDoc
    "hint-rounds" : Nat; hintRoundsDoc
    "widen-after" : Nat; widenAfterDoc
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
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
    depth : Nat; depthDoc
    "hint-rounds" : Nat; hintRoundsDoc
    "widen-after" : Nat; widenAfterDoc
    fuel : Nat; fuelDoc
    check; "Also run Lean on the certificate. Exits with 1 if Lean rejects it."
    o, output : String; "The certificate file to write. By default `<name>.lean` for `<name>.ml`, `cert.lean` for `-`."
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
  ARGS:
    file : String; fileHelp
    ...more : String; moreHelp
]

def proveOracleDoc :=
  oracleDoc ++ " It completes the proofs that Lean doesn't accept. Implies `--check`."

/-- `prove`, for a file in the language `l`. -/
def proveCmd (l : Lang) : Cmd :=
  let go := runProve l
  let fileHelp := fileDoc l
  let moreHelp := moreDoc l
  `[Cli|
  prove VIA go;
  "Write a Lean file stating that the functions meet their contracts, written in \
   `(*@ requires ... ensures ... *)` comments. Exits with 1 if there is no contract."
  FLAGS:
    depth : Nat; depthDoc
    "hint-rounds" : Nat; hintRoundsDoc
    "widen-after" : Nat; widenAfterDoc
    fuel : Nat; fuelDoc
    check; "Also run Lean on the file. Exits with 1 if Lean rejects it."
    infer; "Give each function (loop) without a contract (loop invariant) the contract (loop invariant) that the analysis infers (see `diva hints`)."
    o, output : String; "The file to write. By default `<name>.lean` for `<name>.ml`, `prove.lean` for `-`."
    oracle : String; proveOracleDoc
    rounds : Nat; roundsDoc
    timeout : Nat; timeoutDoc
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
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
  ARGS:
    file : String; fileHelp
    ...more : String; moreHelp
]

def synthOracleDoc := oracleDoc ++ " It writes the code of the functions. Required."

/-- `synth`, for a file in the language `l`. -/
def synthCmd (l : Lang) : Cmd :=
  let go := runSynth l
  let fileHelp := fileDoc l
  let moreHelp := moreDoc l
  `[Cli|
  synth VIA go;
  "Ask an LLM for the code of the functions whose body is `assert false`, and prove with \
   Lean that the code meets their contracts. Write the program with the code in place of \
   the file (or to `-o`). \
   Exits with 1 if no answer is accepted."
  FLAGS:
    oracle : String; synthOracleDoc
    rounds : Nat; roundsDoc
    timeout : Nat; timeoutDoc
    o, output : String; "Write the program to this file, or print it with `-`, instead of changing the files given as arguments. With several files, only `-` is accepted."
    lean : String; "The Lean file of the proof to write (by default, in a temporary folder)."
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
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
   `synth` and `spec` (which update the file), then `check`, then `prove` if a function \
   has a contract. Exits with 1 if a step fails."
  FLAGS:
    entry : Array String; entryDoc
    depth : Nat; depthDoc
    "hint-rounds" : Nat; hintRoundsDoc
    "widen-after" : Nat; widenAfterDoc
    fuel : Nat; fuelDoc
    infer; "Run `prove` with `--infer`: functions and loops without a contract or a `loop invariant` get the ones that the analysis infers."
    oracle : String; verifyOracleDoc
    rounds : Nat; roundsDoc
    timeout : Nat; timeoutDoc
    o, output : String; "With `--oracle`, write the program to this file, instead of changing the file given as argument."
    lean : String; "The Lean file of the proofs to write (by default, in a temporary folder)."
    quiet; quietDoc
    "clang-args" : String; clangArgsDoc
  ARGS:
    file : String; verifyFileHelp
    ...more : String; moreHelp
]

def ocamlCmd : Cmd :=
  let (run, print, check, opt, hints, cert, spec, synth, prove) := (runCmd .ocaml,
    printCmd .ocaml, checkCmd .ocaml, optCmd .ocaml, hintsCmd .ocaml, certCmd .ocaml,
    specCmd .ocaml, synthCmd .ocaml, proveCmd .ocaml)
  let verify := verifyCmd .ocaml
  `[Cli|
  ocaml VIA runDiva;
  "Run a command on an OCaml file: the OCaml compiler type-checks it, and DIVA's \
   OCaml frontend translates it (see `frontend/ocaml`). (WIP)"
  SUBCOMMANDS:
    run;
    print;
    check;
    opt;
    hints;
    cert;
    prove;
    spec;
    synth;
    verify
]

def cCmd : Cmd :=
  let (run, print, check, opt, hints, cert, spec, synth, prove) := (runCmd .c,
    printCmd .c, checkCmd .c, optCmd .c, hintsCmd .c, certCmd .c, specCmd .c,
    synthCmd .c, proveCmd .c)
  let verify := verifyCmd .c
  `[Cli|
  c VIA runDiva;
  "Run a command on a C file: clang type-checks it, and DIVA's C frontend translates it \
   (see `Diva/Frontend/C.lean`). Only a small part of C is supported. (WIP)"
  SUBCOMMANDS:
    run;
    print;
    check;
    opt;
    hints;
    cert;
    prove;
    spec;
    synth;
    verify
]

def rustCmd : Cmd :=
  let (run, print, check, opt, hints, cert, spec, synth, prove) := (runCmd .rust,
    printCmd .rust, checkCmd .rust, optCmd .rust, hintsCmd .rust, certCmd .rust,
    specCmd .rust, synthCmd .rust, proveCmd .rust)
  let verify := verifyCmd .rust
  `[Cli|
  rust VIA runDiva;
  "Run a command on a Rust crate that rustc accepts: DIVA's Rust frontend translates it \
   (see `frontend/rust`). Only a small part of Rust is supported. (WIP)"
  SUBCOMMANDS:
    run;
    print;
    check;
    opt;
    hints;
    cert;
    prove;
    spec;
    synth;
    verify
]

def divaCmd : Cmd :=
  let (run, print, check, opt, hints, cert, spec, synth, prove) := (runCmd .diva,
    printCmd .diva, checkCmd .diva, optCmd .diva, hintsCmd .diva, certCmd .diva,
    specCmd .diva, synthCmd .diva, proveCmd .diva)
  let verify := verifyCmd .diva
  `[Cli|
  diva VIA runDiva; ["dev"]
  "A simple program verifier."
  SUBCOMMANDS:
    run;
    print;
    check;
    opt;
    hints;
    cert;
    prove;
    spec;
    synth;
    verify;
    ocamlCmd;
    cCmd;
    rustCmd
]
-- TODO: instead of using different commands for different languages, make diva
-- decide which parser to use by itself

/-- An error, such as an oracle that takes too long, is printed as `error: ...`, with
    the exit code 1. `IO.Process.exit` ends `diva` without waiting for the tasks that
    are still running, such as the `timer` of `waitFor`. -/
unsafe def main (args : List String) : IO UInt32 := do
  -- `proofEnv` loads the tactics of Lean's library, which are added by initializers
  Lean.enableInitializersExecution
  let code ← try divaCmd.validate args
    catch e =>
      IO.eprintln s!"error: {e}"
      pure 1
  (← IO.getStdout).flush
  (← IO.getStderr).flush
  IO.Process.exit code.toUInt8
