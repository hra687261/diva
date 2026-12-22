import Diva.Cli.Commands
import Diva.Frontend.Sexp

open Diva Commands

/-! The S-expressions of the OCaml frontend, written by hand. -/

/-- The OCaml file. -/
private def src := "let f x = 10 / x\nlet _ = f 0"

/-- Its program, as the frontend prints it. The numbers are byte offsets in `src`:
    `10 / x` is the bytes 10 to 16. -/
private def sexp := "(program
  (let \"f\" (lam 6 16 \"x\" (binop 10 16 div (int 10 12 10) (var 15 16 \"x\"))))
  (expr (app 25 28 (var 25 26 \"f\") (int 27 28 0))))"

/-- The reader of the frontend, for the program `s`. -/
private def read (s : String) : Reader := fun _ => Sexp.items s

-- the commands work on the program read, with the positions in `src`
#guard run (fuel := 1000) src (read := read sexp) ==
  { err := [.note (.runtimeError .divZero)], code := 1 }
#guard (analyze (.ofFile "f.ml" src) (read := read sexp)).code == 1
#guard Commands.text (analyze (.ofFile "f.ml" src) (read := read sexp)).out ==
  ["f.ml:1:11-16: `10 / x`: possible division by zero (divisor: 0) (in the call `f 0`)",
      "    1 | let f x = 10 / x",
      "      |           ^^^^^^"]

-- a contract is the text of its comment: `requires` is checked, and erased by `opt`
-- because the program never fails
#guard opt "" (read := read "(program
  (let \"f\" (lam 0 1 \"x\" (var 0 1 \"x\")) \"(*@ requires x >= 0 *)\")
  (expr (app 0 1 (var 0 1 \"f\") (int 0 1 0))))") ==
  { out := [.data "(let f = (fun x -> x) in (f 0))"] }

/-- The error of `Sexp.items` on `s`, or `ok`. -/
private def err (s : String) : String :=
  match Sexp.items s with
  | .ok _ => "ok"
  | .error e => e.msg

#guard err "(program (let f (int 0 1 2)))" == "`f` is not a name in quotes"
#guard err "(program (expr (int 0 1 2))" == "a list has no `)`"
#guard err "(program (expr (foo 0 1)))" == "`(foo 0 1)` is not an expression"
-- the byte of an error in a contract is where parsing fails: here the term after
-- `requires` is missing. The frontend puts spaces and newlines before the comment, so
-- that the byte is the one in the file
#guard (match Sexp.items "(program (let \"f\" (int 0 1 2) \"(*@ requires *)\"))" with
  | .error e => e.pos == some 13 && e.msg == "parse error"
  | .ok _ => false)
-- in a program of several files, the contract also gives the byte where its file starts
#guard (match Sexp.items "(program (let \"f\" (int 0 1 2) \"(*@ requires *)\" 100))" with
  | .error e => e.pos == some 113
  | .ok _ => false)

/-- The item `f p = p`, with the contract `c` and the type `ty` of its parameter `p`. -/
private def withParam (ty c : String) : String :=
  s!"(program (let \"f\" (lam 0 1 \"p\" (var 0 1 \"p\")) \"{c}\" (info (params {ty}) (result int))))"

/-- The type `point`, a record with the fields `x` and `y`. -/
private def point := "(record \"point\" (\"x\" int) (\"y\" int))"

-- a contract reads the fields of a record (`p.y`): the type of `p` names them
#guard (match Sexp.items (withParam point "(*@ r = f p requires p.y > 0 *)") with
  | .ok [(.decl _ (some sp) _, _)] =>
    Clause.terms sp.requires == [.binop .gt (.field (.var "p") 1) (.int 0)]
  | _ => false)
#guard err (withParam point "(*@ r = f p requires p.z > 0 *)") == "`point` has no field `z`"
-- a tuple has no names of fields
#guard err (withParam "(record int int)" "(*@ r = f p requires p.x > 0 *)") ==
  "`p` isn't a record, so it has no field `x`"

-- `(overflow START STOP BITS E)`: the frontend checks that `E` fits in `BITS` bits
#guard Commands.text (analyze "" (read := read "(program
  (expr (overflow 0 5 8 (binop 0 5 add (int 0 3 127) (int 4 5 1)))))")).out ==
  ["`(127 + 1)`: may overflow 8-bit integers (result: 128)"]
#guard run (fuel := 1000) "" (read := read "(program
  (expr (overflow 0 5 8 (binop 0 5 add (int 0 3 126) (int 4 5 1)))))") == { out := [.data "127"] }
-- `unsigned`: the integer is in `0 ..= 255`
#guard run (fuel := 1000) "" (read := read "(program
  (expr (overflow 0 5 8 unsigned (binop 0 5 add (int 0 3 200) (int 4 5 55)))))") == { out := [.data "255"] }
#guard run (fuel := 1000) "" (read := read "(program
  (expr (overflow 0 5 8 unsigned (binop 0 5 sub (int 0 1 0) (int 4 5 1)))))") ==
  { err := [.note (.runtimeError .assertFail)], code := 1 }

-- the types of the parameters (`TypeHints.lean`): the item `(types ...)` isn't a
-- top-level item, and each type becomes the hint of its parameter
private def typed := "(program
  (let \"f\" (lam 6 16 \"b\" (var 15 16 \"b\")))
  (types (6 16 \"b\" bool) (6 16 \"x\" (variant (\"None\") (\"Some\" (record int (range 0 255)))))))"
#guard (Sexp.items typed).toOption.map List.length == some 1
#guard ((Sexp.types typed).toOption.getD []).map (·.name) == ["b", "x"]
#guard ((Sexp.types typed).toOption.getD []).map
    -- each constructor gets the id 0: the names here are only printed
    (fun (t : TypeHint) => toString (Ty.flat (A := AbsInt.Itv) (t.ty.mapM (m := Id) (⟨0, ·⟩)))) ==
  ["bool", "None | Some {[-∞, +∞]; [0, 255]}"]

-- a contract given as terms, with the types of the parameter and of the result
private def withContract := "(program
  (let \"f\" (lam 0 5 \"x\" (var 4 5 \"x\"))
    (contract \"%result\" (requires 10 15 (binop gt (var \"x\") (int 0)))
      (ensures 20 25 (binop eq (var \"%result\") (var \"x\"))))
    (info (params (machine 8 unsigned)) (result (machine 8 unsigned)) (joins))))"
#guard match Sexp.items withContract with
  | .ok [(.decl _ (some sp) info, _)] =>
    sp.result == "%result" && sp.requires.length == 1 && sp.ensures.map (·.span.map (·.start)) == [some 20] &&
      info.params == [.machine { bits := 8, signed := false }]
  | _ => false

-- `letand`: a group of mutually recursive functions, in an expression and at the top level
#guard run (fuel := 1000) "" (read := read "(program
  (expr (letand 0 1 \"f\" \"x\" (app 0 1 (var 0 1 \"g\") (var 0 1 \"x\"))
    (letrec 0 1 \"g\" \"y\" (var 0 1 \"y\") (app 0 1 (var 0 1 \"f\") (int 0 1 7))))))") ==
  { out := [.data "7"] }
#guard run (fuel := 1000) "" (read := read "(program
  (letand \"f\" \"x\" (app 0 1 (var 0 1 \"g\") (var 0 1 \"x\")))
  (letrec \"g\" \"y\" (var 0 1 \"y\"))
  (expr (app 0 1 (var 0 1 \"f\") (int 0 1 7))))") ==
  { out := [.data "7"] }
