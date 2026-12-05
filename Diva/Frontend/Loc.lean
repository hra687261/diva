import Diva.Core.Ast
import Lean.Data.Position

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

/-- An expression with its positions. `α` is the type of the names, as in `ExprOf`. -/
structure LExprOf (α : Type) where
  expr : ExprOf α
  loc : Loc
  deriving Inhabited

/-- An expression after the frontend, with its positions. -/
abbrev LExpr := LExprOf Var

/-- An expression of a frontend, with its positions. -/
abbrev Src.LExpr := LExprOf String

/-- The files of a program. A program of several files is read as one text: the files
    one after the other, each one ending with a newline. Each part is the name of a file,
    and the byte of the text where the file starts. -/
structure Files where
  parts : List (String × Nat)
  deriving Inhabited

/-- A program of one file. -/
instance : Coe String Files where
  coe f := ⟨[(f, 0)]⟩

/-- The names of the files, as `a.c, b.c`. -/
def Files.names (fs : Files) : String := ", ".intercalate (fs.parts.map (·.1))

/-- The name of the file of the byte `off` of the text, and the byte where that file
    starts. -/
def Files.find (fs : Files) (off : Nat) : String × Nat :=
  (fs.parts.reverse.find? (·.2 ≤ off)).getD (fs.parts.headD ("", 0))

/-- A user-provided program: its files, its text, and the positions of its
    expression. -/
structure Source where
  file : Files
  text : String
  loc : Loc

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
  let mut i := 0
  let mut inComment := false
  let mut prev := ' '
  for c in src.toList do
    if i ≥ stop then break
    i := i + c.utf8Size
    if i > start then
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

/-- `s` is the span of code that isn't in the file (`Span.prelude`). -/
def Span.inPrelude (s : Span) : Bool := s.stop < s.start

/-- The text of `src` in the span `s`, on one line: each run of spaces and newlines
    becomes one space. `""` if `s` isn't a part of `src`. -/
def Span.text (src : String) (s : Span) : String :=
  if s.inPrelude then "" else
  let stop := trimEnd src s.start s.stop
  let t := (String.fromUTF8? (src.toUTF8.extract s.start stop)).getD ""
  -- `space`: a space comes before the next character
  let (out, _) := t.toList.foldl (init := ("", false)) fun (acc, space) c =>
    if c.isWhitespace then (acc, true)
    else ((if space && !acc.isEmpty then acc.push ' ' else acc).push c, false)
  out

/-- The file of the byte `off` of `src`, and the line and the column of `off` in that
    file (from 1). `fm` indexes the lines of `src`. -/
def Files.lineCol (fs : Files) (fm : Lean.FileMap) (off : Nat) : String × Nat × Nat :=
  let (file, base) := fs.find off
  -- each file starts a line of `src`: the lines before it are subtracted
  let (l, c) := FileMap.lineCol fm off
  (file, l - ((FileMap.lineCol fm base).1 - 1), c)

/-- `s` as `file:line:col-col`, or `file:line:col-line:col` if it spans several lines, as
    clang does: lines and columns from 1, from the first character of `s` to its last one.
    An empty span gives its column twice. Code of the prelude is `prelude`. `fm` indexes
    the lines of `src`, and `files` says which file each byte of `src` is in. -/
def Span.format (src : String) (fm : Lean.FileMap) (files : Files) (s : Span) : String :=
  if s.inPrelude then "prelude" else
  let (file, l1, c1) := files.lineCol fm s.start
  -- the column after the last character, minus 1: the column of the last character
  let (_, l2, c2) := files.lineCol fm (trimEnd src s.start s.stop)
  let c2 := if l1 == l2 then max c1 (c2 - 1) else c2 - 1
  if l1 == l2 then s!"{file}:{l1}:{c1}-{c2}" else s!"{file}:{l1}:{c1}-{l2}:{c2}"

end Diva
