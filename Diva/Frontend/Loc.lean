import Diva.Frontend.Item
import Lean.Data.Position
import Diva.Frontend.Sexp.Basic
import Diva.Frontend.C.Error

/-!
# Source locations (untrusted)

`Expr` has no positions, so the proofs don't see them. The parser also gives a tree
of positions (`Loc`) with the same shape, as Lean's info trees do for its terms.

A `Loc` node has a span, and the `Loc`s of the sub-expressions in constructor order:
`ite c t e` has `c`, `t`, `e`. A missing child gets its parent's span (`Loc.kid`).
-/

namespace Diva

/-- The positions of an expression: its span, and the positions of its
    sub-expressions. -/
inductive Loc where
  | node : Span → List Loc → Loc
  deriving Inhabited

/-- The span of the expression. -/
def Loc.span : Loc → Span
  | .node s _ => s

/-- The positions of the `i`-th sub-expression. If the tree has no child `i`, the
    positions of the expression itself. -/
def Loc.kid (l : Loc) (i : Nat) : Loc :=
  match l with
  | .node _ ks => ks.getD i l

/-- The positions of an expression without sub-expressions, or of code that the
    parser adds. -/
def Loc.leaf (s : Span) : Loc := .node s []

/-- `s` moved `n` bytes later. -/
def Span.shift (n : Nat) (s : Span) : Span := ⟨s.start + n, s.stop + n⟩

/-- `l` moved `n` bytes later. -/
def Loc.shift (n : Nat) : Loc → Loc
  | .node s ks => .node (s.shift n) (ks.map (shift n))

/-- The item `i` with its positions moved `n` bytes later: those of its contract and of
    its loops without invariant. -/
def Src.Item.shift (n : Nat) (i : Src.Item) : Src.Item :=
  let clauses (cs : List (Clause String)) := cs.map fun c => { c with span := c.span.map (·.shift n) }
  let info := { i.info with bareLoops := i.info.bareLoops.map (· + n) }
  match i with
  | .decl b sp _ => .decl b (sp.map fun sp => { sp with requires := clauses sp.requires, ensures := clauses sp.ensures }) info
  | .expr e _ => .expr e info

/-- An expression with its positions. `α` is the type of the names, as in `Expr`. -/
structure LExpr (α : Type := Var) where
  expr : Expr α
  loc : Loc
  deriving Inhabited

/-- An expression of a frontend, with its positions. -/
abbrev Src.LExpr := Diva.LExpr String

/-- The line and the column of the byte `off` of the file whose lines are indexed by `fm`
    (`Lean.FileMap.ofString`). Both start at 1, as in clang and editors. The column counts
    characters. -/
def FileMap.lineCol (fm : Lean.FileMap) (off : Nat) : Nat × Nat :=
  let p := fm.toPosition ⟨off⟩
  (p.line, p.column + 1)

/-- The line and the column (from 1) of the byte `off` of `src`. It indexes the
    lines of `src` each time: for several positions, use `FileMap.lineCol`. -/
def lineCol (src : String) (off : Nat) : Nat × Nat :=
  FileMap.lineCol (Lean.FileMap.ofString src) off

/-- The end of the last character of `src` between the bytes `start` and `stop` that
    isn't a space or in a comment `(* ... *)`. A span ends after the spaces and comments
    that the parser skips after each token. -/
def trimEnd (src : String) (start stop : Nat) : Nat := Id.run do
  let mut last := start
  -- `last` before the latest `(`, in case the `(` starts a comment
  let mut beforeParen := start
  -- the byte after `c`
  let mut i := start
  let mut inComment := false
  let mut prev := ' '
  -- only the characters of the span: reading the whole file for each span would make
  -- the messages of a long file slow
  for c in (String.Pos.Raw.extract src ⟨start⟩ ⟨stop⟩).toList do
    i := i + c.utf8Size
    if inComment then
      if prev == '*' && c == ')' then
        inComment := false
        prev := ' '
        continue
    else if prev == '(' && c == '*' then
      inComment := true
      last := beforeParen
    else if !c.isWhitespace then
      if c == '(' then beforeParen := last
      last := i
    prev := c
  return max start last

/-- The span of code that isn't in the file: the code of the prelude of the OCaml
    frontend (`frontend/ocaml/prelude.ml`). Its `stop` is before its `start`, so it
    can't be confused with a span of the file. -/
def Span.prelude : Span := ⟨1, 0⟩

/-- The span of the calls that `--entry` adds (`withEntries`): not in the file either. -/
def Span.entry : Span := ⟨2, 0⟩

/-- `s` is the span of code that isn't in the file (`Span.prelude`, `Span.entry`). -/
def Span.inPrelude (s : Span) : Bool := s.stop < s.start

/-- The text of `src` in the span `s`, on one line: each run of spaces and newlines
    becomes one space. `""` if `s` isn't a part of `src`. -/
def Span.text (src : String) (s : Span) : String :=
  if s.inPrelude then "" else
  let stop := trimEnd src s.start s.stop
  let t := String.Pos.Raw.extract src ⟨s.start⟩ ⟨stop⟩
  -- `space`: a space comes before the next character
  let (out, _) := t.toList.foldl (init := ("", false)) fun (acc, space) c =>
    if c.isWhitespace then (acc, true)
    else ((if space && !acc.isEmpty then acc.push ' ' else acc).push c, false)
  out


/-- What is wrong in a program. -/
inductive SrcError.Kind where
  | parse
  /-- `t` isn't a record, so it has no field `x`. -/
  | notRecord (t x : String)
  /-- The record type `n` has no field `x`. -/
  | noField (n x : String)
  /-- The function `f` got no name: a bug of DIVA. -/
  | noName (f : String)
  /-- A loop invariant uses `y`, which isn't a local. -/
  | invariantName (y : String)
  /-- The contract after `f` is about `g`. -/
  | contractOf (f g : String)
  /-- The contract of `f` has `n` parameters, but `f` has `m`. -/
  | contractArity (f : String) (n m : Nat)
  | contractSameName (f : String)
  /-- The contract of `f` uses `r` for a parameter and for the result. -/
  | contractResult (f r : String)
  /-- A `requires` uses the result `y`. -/
  | requiresResult (y : String)
  /-- `y` isn't a parameter of `f`. -/
  | notParam (y f : String)
  /-- `y` isn't a parameter of `f`, or its result `r`. -/
  | notParamOrResult (y f r : String)
  /-- The integer `n` doesn't fit in `t`. -/
  | intFit (n : Int) (t : IntType)
  /-- The output of a frontend isn't an S-expression of the format. -/
  | sexp (e : Sexp.Error)
  /-- The C frontend stops. -/
  | c (e : C.Error)
  deriving Inhabited, BEq

/-- The text of `k`. -/
def SrcError.Kind.msg : SrcError.Kind → String
  | .parse => "parse error"
  | .notRecord t x => s!"`{t}` isn't a record, so it has no field `{x}`"
  | .noField n x => s!"`{n}` has no field `{x}`"
  | .noName f => s!"internal error: no name for `{f}`"
  | .invariantName y => s!"the loop invariant uses `{y}`, which isn't a local here"
  | .contractOf f g => s!"the contract after `{f}` is about `{g}`"
  | .contractArity f n m => s!"the contract of `{f}` has {n} parameters, but `{f}` has {m}"
  | .contractSameName f => s!"the contract of `{f}` uses the same name for two parameters"
  | .contractResult f r => s!"the contract of `{f}` uses `{r}` for a parameter and for the result"
  | .requiresResult y => s!"`{y}` can't be in a `requires`: the function hasn't run yet"
  | .notParam y f => s!"`{y}` isn't a parameter of `{f}`"
  | .notParamOrResult y f r => s!"`{y}` isn't a parameter of `{f}`, or `{r}`"
  | .intFit n t => s!"the integer {n} doesn't fit in {t.describe}"
  | .sexp e => e.msg
  | .c e => e.msg

/-- An error of a frontend: what is wrong, and its byte in the program's text, if known. -/
structure SrcError where
  pos : Option Nat := none
  /-- The end of the code that the error is about, if known: `^` is under the code from
      `pos` to `stop` (`SourceMap.errorLines`). -/
  stop : Option Nat := none
  kind : SrcError.Kind
  deriving Inhabited, BEq

/-- The text of `e`, without its position. -/
def SrcError.msg (e : SrcError) : String := e.kind.msg

/-- The files of a program, read as one text. It gives the file, the line and the column
    of each byte, as rustc's `SourceMap` does. Build it with `SourceMap.make`. -/
structure SourceMap where
  /-- The files, one after the other, each one ending with a newline. -/
  text : String
  /-- Each file: its name, and the byte of `text` where it starts. -/
  files : List (String × Nat)
  /-- The lines of `text`, indexed once. -/
  lines : Lean.FileMap

/-- The source map of the text `text` of the files `files` (see `SourceMap.files`). -/
def SourceMap.make (text : String) (files : List (String × Nat)) : SourceMap :=
  ⟨text, files, Lean.FileMap.ofString text⟩

/-- A program without a file, such as the text of a test. -/
def SourceMap.ofText (text : String) : SourceMap := .make text []

/-- A program of one file, named `name`. -/
def SourceMap.ofFile (name text : String) : SourceMap := .make text [(name, 0)]

instance : Inhabited SourceMap := ⟨.ofText ""⟩

/-- `lines` comes from `text`, so it isn't compared. -/
instance : BEq SourceMap := ⟨fun a b => a.text == b.text && a.files == b.files⟩

/-- A string is the text of a program without a file (`SourceMap.ofText`). -/
instance : Coe String SourceMap := ⟨.ofText⟩

/-- `t`, with a newline at its end if it has none and isn't empty. -/
def withNewline (t : String) : String :=
  if t.isEmpty || t.endsWith "\n" then t else t ++ "\n"

/-- The files of `a`, then those of `b`, as one text, and the byte where `b` starts. -/
def SourceMap.append (a b : SourceMap) : SourceMap × Nat :=
  let text := withNewline a.text
  let n := text.utf8ByteSize
  (.make (text ++ b.text) (a.files ++ b.files.map fun (f, o) => (f, o + n)), n)

namespace SourceMap

/-- The names of the files, as `a.c, b.c`. -/
def names (sm : SourceMap) : String := ", ".intercalate (sm.files.map (·.1))

/-- The file of the byte `off`, and the line and the column of `off` in that file. Lines
    and columns start at 1, as in clang and editors. The column counts characters. -/
def position (sm : SourceMap) (off : Nat) : String × Nat × Nat :=
  let (file, base) := (sm.files.reverse.find? (·.2 ≤ off)).getD (sm.files.headD ("", 0))
  -- each file starts a line of `text`: the lines of the files before it are subtracted
  let (l, c) := FileMap.lineCol sm.lines off
  (file, l - ((FileMap.lineCol sm.lines base).1 - 1), c)

/-- The span `s` as `file:line:col-col`, or `file:line:col-line:col` if it spans several
    lines, as clang does: from the first character of `s` to its last one. An empty span
    gives its column twice. Code of the prelude is `prelude`. Without a file, `""`. -/
def format (sm : SourceMap) (s : Span) : String :=
  if sm.files.isEmpty then "" else
  if s.inPrelude then "prelude" else
  let (file, l1, c1) := sm.position s.start
  -- the column after the last character, minus 1: the column of the last character
  let (_, l2, c2) := sm.position (trimEnd sm.text s.start s.stop)
  let c2 := if l1 == l2 then max c1 (c2 - 1) else c2 - 1
  if l1 == l2 then s!"{file}:{l1}:{c1}-{c2}" else s!"{file}:{l1}:{c1}-{l2}:{c2}"

/-- The two lines printed under a message about the span `s`, as clang prints them: the
    line where `s` starts, with its number, then `^` under the code of `s`. A span over
    several lines gets `^` up to the end of its first line. Code of the prelude, or a
    program without a file, gets no lines. -/
def excerpt (sm : SourceMap) (s : Span) : List String :=
  if sm.files.isEmpty || s.inPrelude then [] else
  let (_, l1, c1) := sm.position s.start
  -- the column after the last character of `s`
  let (_, l2, c2) := sm.position (trimEnd sm.text s.start s.stop)
  -- the line of `text` where `s` starts, without its newline
  let row := (FileMap.lineCol sm.lines s.start).1
  let first := sm.lines.positions[row - 1]!
  let next := sm.lines.positions[row]?.getD ⟨sm.text.utf8ByteSize⟩
  let raw := (String.Pos.Raw.extract sm.text first next).toList
  let chars := (raw.reverse.dropWhile fun ch => ch == '\n' || ch == '\r').reverse
  let stop := if l1 == l2 then c2 else chars.length + 1
  -- under the code before `s`: a tab under each tab, so that the `^` line up
  let pad := (chars.take (c1 - 1)).map fun ch => if ch == '\t' then '\t' else ' '
  let num := toString l1
  -- the width of the column of line numbers, as in clang
  let width := max 4 num.length
  [s!"{"".pushn ' ' (width + 1 - num.length)}{num} | {String.ofList chars}",
   s!"{"".pushn ' ' (width + 2)}| {String.ofList pad}{"".pushn '^' (max 1 (stop - c1))}"]

/-- The code of the span `s`, on one line (`Span.text`). -/
def code (sm : SourceMap) (s : Span) : String := s.text sm.text

/-- The error `e` as a message: `file:line:col: msg`. Without a file, `line:col: msg`.
    Without a position, `file: msg`, or `msg`. -/
def error (sm : SourceMap) (e : SrcError) : String :=
  match e.pos, sm.files.isEmpty with
  | some off, false =>
    let (file, l, c) := sm.position off
    s!"{file}:{l}:{c}: {e.msg}"
  | some off, true =>
    let (l, c) := FileMap.lineCol sm.lines off
    s!"{l}:{c}: {e.msg}"
  | none, false => s!"{sm.names}: {e.msg}"
  | none, true => e.msg

/-- The error `e` as a message (`error`), then the line of its position, with `^` under
    the code from `e.pos` to `e.stop` (`excerpt`). -/
def errorLines (sm : SourceMap) (e : SrcError) : List String :=
  sm.error e :: ((e.pos.map fun off => sm.excerpt ⟨off, e.stop.getD off⟩).getD [])

/-- The text of each file, with the name of the file. -/
def split (sm : SourceMap) : List (String × String) :=
  let stops := (sm.files.drop 1).map (·.2) ++ [sm.text.utf8ByteSize]
  (sm.files.zip stops).map fun ((f, start), stop) =>
    (f, String.Pos.Raw.extract sm.text ⟨start⟩ ⟨stop⟩)

/-- The program in a question to an oracle: its text in a Markdown code block. With
    several files, each file has its own block, after its name. -/
def markdown (sm : SourceMap) : String :=
  match sm.files with
  | [] | [_] => s!"```\n{sm.text}\n```"
  | _ => "\n\n".intercalate (sm.split.map fun (f, t) => s!"`{f}`:\n\n```\n{t}```")

end SourceMap

/-- Why a program can't be read: an error of DIVA's reader in `sm`, or the message of a
    frontend that runs outside DIVA, such as clang. -/
inductive ReadError where
  | src (sm : SourceMap) (e : SrcError)
  | tool (msg : String)
  deriving BEq

/-- The text of `e`. -/
def ReadError.msg : ReadError → String
  | .src sm e => sm.error e
  | .tool msg => msg

/-- A user-provided program, and the positions of its expression. -/
structure Source where
  sm : SourceMap
  loc : Loc

end Diva
