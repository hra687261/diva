import Diva.Cli.Commands
import Diva.AbsInt.ItvSound

open Diva Commands

/-- The id of the first name of a program (`Var.firstId`): the ids below follow it. -/
private def n0 : Nat := Diva.Var.firstId

-- `run`: the value, or a runtime error with exit code 1
#guard run (fuel := 1000) "let f x = x * 2 in f 21" == { out := [.data "42"] }
#guard run (fuel := 1000) "1 / 0" == { err := [.note (.runtimeError .divZero)], code := 1 }
#guard run (fuel := 1000) "let rec f x = f x in f 0" == { err := [.note .outOfFuel], code := 1 }
-- a parse error, at its byte. Its text gives the line and the column.
#guard run (fuel := 1000) "1 +" ==
  { err := [.note (.parseError "1 +" { pos := some 2, kind := .parse })], code := 1 }
#guard Commands.text (run (fuel := 1000) "1 +").err == ["1:3: parse error"]
#guard Commands.text (run (fuel := 1000) "let x = 1\n  in x +").err == ["2:8: parse error"]
-- only functions: nothing to run. A value, even a function, is printed.
#guard run (fuel := 1000) "let f x = x * 2" == { err := [.note (.nothingToRun .diva)], code := 1 }
#guard run (fuel := 1000) "let f x = x * 2\n;; fun x -> x" == { out := [.data "<fun>"] }
#guard run (fuel := 1000) "let x = 3 + 4" == { out := [.data "7"] }

-- `analyze`: exit code 1 if the program may fail
#guard analyze "let f y = 10 / y in f 3" == { out := [.note (.analysis "let f y = 10 / y in f 3" .safe)] }
-- the text of the messages. A message about the copy of a function at a call names the call.
#guard (analyze "let f y = 10 / y in f 0").code == 1
#guard Commands.text (analyze "let f y = 10 / y in f 0").out ==
  ["`10 / y`: possible division by zero (divisor: 0) (in the call `f 0`)"]
-- with a file name, each message starts with its position: `file:line:col-col`, with
-- lines and columns from 1, as in clang. Under it, as in clang: the line of the code,
-- with `^` under the code.
#guard Commands.text (analyze (.ofFile "f.ml" "let f y =\n  10 / y\n;; f 0")).out ==
  ["f.ml:2:3-8: `10 / y`: possible division by zero (divisor: 0) (in the call `f 0`)",
    "    2 |   10 / y",
    "      |   ^^^^^^"]
-- code over several lines: its first line, with `^` up to the end of that line
#guard Commands.text (analyze (.ofFile "f.ml" "let f y = (10\n  / y) in f 0")).out ==
  ["f.ml:1:12-2:5: `10 / y`: possible division by zero (divisor: 0) (in the call `f 0`)",
    "    1 | let f y = (10",
    "      |            ^^"]

-- a message shows the source text, on one line
#guard (Commands.text (analyze "let f y = (10\n  / y) in f 0").out).head? ==
  some "`10 / y`: possible division by zero (divisor: 0) (in the call `f 0`)"
-- a call that breaks a `requires` is reported at the call, with the values of the parameters.
-- `f 0` always breaks it, so `100 / x` after it gets no message.
#guard Commands.text (analyze (.ofFile "f.ml" "let f x = 100 / x\n(*@ requires x <> 0 *)\n;; f 0")).out ==
  ["f.ml:3:4-6: `f 0`: may break `requires x <> 0` at f.ml:2:5-19 (x: 0)",
    "    3 | ;; f 0",
    "      |    ^^^"]
-- a comment after an expression isn't in its span
#guard Commands.text (analyze (.ofFile "f.ml" "let f y = 10 / y (* y = 0 *)\n;; f 0")).out ==
  ["f.ml:1:11-16: `10 / y`: possible division by zero (divisor: 0) (in the call `f 0`)",
    "    1 | let f y = 10 / y (* y = 0 *)",
    "      |           ^^^^^^"]

-- `opt`: the optimised program, without the `#n` suffixes of names
#guard opt "let x = 2 in if x < 3 then x * 1 else 0" == { out := [.data "2"] }
#guard opt "fun y -> let x = 2 in if x < 3 then y + 1 else y" ==
  { out := [.data "(fun y -> (y + 1))"] }
-- the program never fails, so the check of `requires` is erased
#guard opt "let f x = x + 1\n(*@ r = f x\n    requires x >= 0 *)\n;; f 3" ==
  { out := [.data "(let f = (fun x -> (x + 1)) in (f 3))"] }
-- `f (0 - 1)` fails the check, so the check is kept
#guard opt "let f x = x + 1\n(*@ r = f x\n    requires x >= 0 *)\n;; f (0 - 1)" ==
  { out := [.data "(let f = (fun x -> (let %requires = (assert (x >= 0)) in (x + 1))) in (f -1))"] }

-- `hints`: one line per hint, each name with its id after `#`, `$f` for results. A function
-- that isn't recursive has one hint per context.
#guard hints "let f y = 10 / y in f 3 + f 7" == { out := [.data s!"y#{n0} : 3", .data s!"y#{n0} : 7"] }
#guard hints "let rec g n = if n <= 0 then 0 else g (n - 1) in g 5" ==
  { out := [.data s!"n#{n0+1} : [0, 5]", .data s!"$g#{n0} : 0"] }

-- `cert`: a Lean file stating that the program can't fail, or nothing if it may fail
#guard ((Commands.text (cert "10 / 2").out).head!.splitOn "\n").contains "  (.binop .div (.int 10) (.int 2))"
#guard cert "10 / 0" == { err := [.note (.noCertificate true)], code := 1 }

-- programs and hints as Lean terms
#guard Cert.expr (.letin ⟨6, "x"⟩ (.int (-5)) (.var ⟨6, "x"⟩)) =
  "(.letin ⟨6, \"x\"⟩ (.int (-5)) (.var ⟨6, \"x\"⟩))"
#guard Cert.hints [(.param ⟨6, "y"⟩, AbsInt.Flat.ofInt (.ofItv (.range (.fin 3) .posInf)))] =
  "[\n  (.param ⟨6, \"y\"⟩, { int := (.ofItv (.range (.fin 3) .posInf)), tt := false, ff := false, unit := false, \
list := false, fn := false, loc := false, ctor := false, len := (.ofItv .bot) })]"

-- `prove`: a function with a contract can't come after a value that `prove` can't write in
-- Lean (here a list), or after an expression
#guard match (prove .diva "let y = [3]\nlet f x = x + 1\n(*@ r = f x ensures r > x *)").err with
  | [.note (.proveError (.valueBefore f y))] => f.name == "f" && y.name == "y"
  | _ => false
#guard match (prove .diva ";; 1\nlet f x = x + 1\n(*@ r = f x ensures r > x *)").err with
  | [.note (.proveError (.valueBefore f y))] => f.name == "f" && y.anonymous
  | _ => false
-- `old` reads the store before the call, where the result doesn't exist yet
#guard Commands.text (prove .diva "let f x = x\n(*@ ensures old result = 0 *)").err ==
  ["2:5: `old` can't read `result`: the function hasn't run yet"]

-- `prove --infer`: a function without a contract gets the contract of its hints
#guard (SpecOfHints.inferContracts ((parseItems
  "let rec count n = if n <= 0 then 0 else 1 + count (n - 1)\n;; count 5").toOption.getD [])).2.map (·.name) ==
  ["count"]
#guard (SpecOfHints.inferContracts ((parseItems "let f x = x\n;; f true").toOption.getD [])).2.isEmpty

-- `requires` is checked when the function is called: a call that breaks it fails. The
-- header `r = f y` names the parameter `y`, which is `x` in the code.
#guard run (fuel := 1000) "let f x = x\n(*@ requires x >= 0 *)\n;; f (0 - 1)" ==
  { err := [.note (.runtimeError .assertFail)], code := 1 }
#guard run (fuel := 1000) "let f x = x\n(*@ r = f y\n    requires y >= 0 *)\n;; f (0 - 1)" ==
  { err := [.note (.runtimeError .assertFail)], code := 1 }
#guard run (fuel := 1000) "let f x = x\n(*@ requires x >= 0 *)\n;; f 2" == { out := [.data "2"] }

-- `equiv`: the product `f_equiv` compares the two bodies, with the `requires` of the
-- first program. Lean checks it (`test/cli/equiv`).
#guard (equiv "f" ("let f x = x + x\n(*@ requires x >= 0 *)", parseItemsLoc)
  ("let f y = 2 * y", parseItemsLoc)).code == 0
#guard equiv "g" ("let f x = x", parseItemsLoc) ("let f y = y", parseItemsLoc) ==
  { err := [.note (.equiv (.noFunction "g" .first))], code := 1 }
#guard equiv "f" ("let f x = x", parseItemsLoc) ("let rec f y = f y", parseItemsLoc) ==
  { err := [.note (.equiv (.noFunction "f" .second))], code := 1 }
#guard equiv "f" ("let f x = x", parseItemsLoc) ("let f x y = x", parseItemsLoc) ==
  { err := [.note (.equiv (.arity "f" 1 2))], code := 1 }
-- the two programs are read as one text: an error names its file
#guard Commands.text (equiv "f" (.ofFile "a.ml" "let f x = x\n(*@ requires y > 0 *)", parseItemsLoc)
    (.ofFile "b.ml" "let f x = x", parseItemsLoc)).err ==
  ["a.ml:2:5: `y` isn't a parameter of `f`", "    2 | (*@ requires y > 0 *)", "      |     ^^^^^^^^^^^^^^"]
#guard Commands.text (equiv "f" (.ofFile "a.ml" "let f x = x", parseItemsLoc)
    (.ofFile "b.ml" "let f x = x\n(*@ requires y > 0 *)", parseItemsLoc)).err ==
  ["b.ml:2:5: `y` isn't a parameter of `f`", "    2 | (*@ requires y > 0 *)", "      |     ^^^^^^^^^^^^^^"]
#guard Commands.text (equiv "f" (.ofFile "a.ml" "let f x = x", parseItemsLoc)
    (.ofFile "b.ml" "let f x = x\nlet g = (", parseItemsLoc)).err ==
  ["b.ml:2:1: parse error", "    2 | let g = (", "      | ^"]

-- `equivNotes`: an error of Lean in the body theorem of `thm` gives these lines
private def equivNotesAt (thm : String) : List String :=
  match equivFile "f" ("let f x = x", parseItemsLoc) ("let f y = y", parseItemsLoc) .diva with
  | .ok (o, prod) =>
    let lines := (o.text.splitOn "\n").zipIdx
    match lines.find? fun (l, _) => l.startsWith s!"theorem {thm}" && (l.splitOn "_body :").length > 1 with
    | some (_, i) => (equivNotes "f" o prod s!"equiv.lean:{i + 2}:1: error: e").flatMap (·.lines)
    | none => []
  | .error _ => []
#guard equivNotesAt "f_equiv" == ["`f` may fail or give different results in the two programs"]
#guard equivNotesAt "f_requires_b_a" == ["the `requires` of the two programs differ"]
