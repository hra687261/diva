import Diva.Cli.Commands

open Diva ContractOracle Lean

/-- An answer with the contracts `cs`, by function. -/
def answer (cs : List (String × String)) : String :=
  (Json.mkObj [("contracts", Json.mkObj (cs.map fun (f, c) => (f, Json.str c)))]).compress

/-- The items of `src`, after the frontend. -/
def items (src : String) : List Item := (parseItems src).toOption.getD []

/-- The items of `src`, as in the source. -/
def source (src : String) : List Src.Item := (parseItemsLoc.srcItems src).toOption.getD []

/-- `c` calls `b`, which calls `a`. Only `c` has a contract. -/
def src := "let a x = x\nlet b x = a x\nlet c x = b x\n(*@ ensures result = x *)\nlet d x = x"

-- the functions that need a contract: those called by `c`, and the ones they call
#guard (calledWithoutContract (items src)).map (·.name) == ["b", "a"]

-- an answer that changes the code, or a contract of the user, is rejected
#guard changes (source src) (source "let a x = x\nlet b x = a x\nlet c x = b x\n(*@ ensures result = x *)\nlet d x = 0") ==
  some .code
#guard changes (source src) (source "let a x = x\nlet b x = a x\nlet c x = b x\n(*@ ensures result >= x *)\nlet d x = x") ==
  some (.contract "c")
#guard changes (source src) (source "let a x = x\n(*@ ensures result = x *)\nlet b x = a x\nlet c x = b x\n(*@ ensures result = x *)\nlet d x = x") ==
  none

/-- A mock Lean, without IO. It proves every theorem, except the theorems `never...`, which
    say that no value meets a `requires`. -/
def lean (file : String) : Id (Option String) :=
  let nevers := (file.splitOn "\n").zipIdx.filter fun (l, _) => l.startsWith "theorem never"
  if nevers.isEmpty then none
  else some (String.join (nevers.map fun (_, n) => s!"never.lean:{n + 2}:2: error: omega failed\n"))

/-- A mock Lean, without IO, that proves every theorem. -/
def proveAll (_ : String) : Id (Option String) := none

-- one question for all the functions. Each contract goes after its function.
#guard Commands.text (Commands.specOracle (fun _ => (answer [("a", "(*@ ensures result = x *)"),
    ("b", "(*@ ensures result = x *)")] : Id String)) lean 1 src).out ==
  ["round 1: the oracle proposes", "  a: (*@ ensures result = x *)", "  b: (*@ ensures result = x *)",
   "accepted: `a`, `b`", "", "2 of 2 functions have a proved contract: `a`, `b`.",
   "Lean proves the whole program.", "",
   "let a x = x\n(*@ ensures result = x *)\nlet b x = a x\n(*@ ensures result = x *)\nlet c x = b x\n(*@ ensures result = x *)\nlet d x = x"]
-- an answer that isn't only JSON is rejected
#guard Commands.text (Commands.specOracle (fun _ => (src : Id String)) lean 1 src).out ==
  ["round 1: the answer of the oracle is wrong: the answer is not only JSON", "",
   "No answer was accepted for `a`, `b`."]
-- a contract for a function that wasn't asked for is rejected
#guard (Commands.text (Commands.specOracle (fun _ => (answer [("c", "(*@ ensures result = 0 *)")] : Id String))
    lean 1 src).out).take 1 ==
  ["round 1: the answer of the oracle is wrong: `c` isn't one of the functions that need a contract"]
-- the contract of `a` is kept, though `b` gets none. The exit code is 1. The contract of
-- `a` has no `ensures`: the summary says so.
/-- The oracle answers only for `a`. -/
def onlyA (_ : String) : Id String := answer [("a", "(*@ requires x >= 0 *)")]
#guard Commands.text (Commands.specOracle onlyA lean 1 src).out ==
  ["round 1: the oracle proposes", "  a: (*@ requires x >= 0 *)", "accepted: `a`", "",
   "1 of 2 functions have a proved contract: `a`.",
   "These contracts say nothing about the result (no `ensures`): `a`.",
   "No contract was accepted for `b`.", "Lean proves the whole program.", "",
   "let a x = x\n(*@ requires x >= 0 *)\nlet b x = a x\nlet c x = b x\n(*@ ensures result = x *)\nlet d x = x"]
#guard (Commands.specOracle onlyA lean 1 src).code == 1
-- here Lean proves that no value meets the `requires` of `a`: its contract is rejected.
-- `b` calls `a`, so the contract of `b` relies on it, and is rejected too.
#guard (Commands.text (Commands.specOracle (fun _ => (answer [("a", "(*@ requires x >= 0 *)"),
    ("b", "(*@ ensures result = x *)")] : Id String)) proveAll 1 src).out).take 5 ==
  ["round 1: the oracle proposes", "  a: (*@ requires x >= 0 *)", "  b: (*@ ensures result = x *)",
   "rejected `a`: no value meets its `requires`: Lean proves it",
   "rejected `b`: it relies on the contract of `a`, which isn't proved"]
-- no contract: the oracle writes the contracts of all the functions, with a warning
#guard (toSpecify (items "let f x = x\nlet g x = f x\n;; g 1")).map (·.name) == ["f", "g"]
#guard Commands.text (Commands.specOracle (fun _ => (answer [("f", "(*@ ensures result = x *)")] : Id String))
    lean 1 "let f x = x").out ==
  ["round 1: the oracle proposes", "  f: (*@ ensures result = x *)", "accepted: `f`", "",
   "1 of 1 functions have a proved contract: `f`.", "Lean proves the whole program.", "",
   "warning: the oracle wrote all the contracts. Read them to know what is proved.", "",
   "let f x = x\n(*@ ensures result = x *)"]
#guard Commands.text (Commands.specOracle (fun _ => ("" : Id String)) lean 1 "1 + 2").err ==
  ["the program has no function"]

-- a local name with the name of a function isn't a call of that function
#guard (calledWithoutContract
  (items "let a x = x\nlet c x = let a = 3 in a + x\n(*@ ensures result = x *)")).map (·.name) == []
#guard (calledWithoutContract
  (items "let a x = x\nlet c x = (fun a -> a) x\n(*@ ensures result = x *)")).map (·.name) == []

-- the edited program is read by `reread`: an error of the frontend rejects the answer
#guard (Commands.text (Commands.specOracle (fun _ => (answer [("a", "(*@ ensures result = x *)")] : Id String))
    lean 1 src (reread := fun _ => pure (.error (.tool "1:1: syntax error")))).out).take 3 ==
  ["round 1: the oracle proposes", "  a: (*@ ensures result = x *)", "rejected: DIVA can't read the program"]

/-- `s` contains `part`. -/
def has (s part : String) : Bool := (s.splitOn part).length > 1

-- in C, the question says that a contract goes before its function, and the example is
-- in ACSL
#guard has (prompt .c (.ofFile "f.c" "int f(int x) { return x; }") ["f"] [] true none)
  "DIVA puts each contract before its
function."
#guard has (prompt .c (.ofFile "f.c" "int f(int x) { return x; }") ["f"] [] true none)
  "{\"contracts\":{\"f\":\"/*@ ensures \\\\result > x; */\"}}"
#guard has (prompt .ocaml (.ofFile "f.ml" "let f x = x") ["f"] [] true none) "A contract is a Gospel comment"

-- `withErrors` names the theorem that contains Lean's error: here `double₇_body`, the proof
-- obligation of `double`, then `top0_wp`
def doubleFile : Prove.Output :=
  { text := "theorem double₇_body : True := by\n  omega\ntheorem top0_wp : True := by\n  omega"
    thms := [.body ⟨7, "double"⟩, .topWp 0], checks := [] }
#guard (ProveOracle.withErrors doubleFile
    "prove.lean:2:2: error: omega could not prove the goal").map describeThm ==
  ["`double` may not meet its contract"]
#guard (ProveOracle.withErrors doubleFile
    "prove.lean:4:2: error: omega could not prove the goal").map describeThm ==
  ["a top-level expression: a call may break a `requires`"]

/-- A program of two files: `a.c`, then `b.c`, which starts at the byte 12. -/
def twoFiles : SourceMap := .make "int a = 1;\n\nint b = 2;\n" [("a.c", 0), ("b.c", 12)]

-- the text of each file
#guard twoFiles.split == [("a.c", "int a = 1;\n\n"), ("b.c", "int b = 2;\n")]

-- the question shows each file after its name
#guard has (prompt .c twoFiles ["b"] [] true none) "`b.c`:\n\n```\nint b = 2;\n```"

-- an edit of `a.c` moves the start of `b.c`. An edit of `b.c` doesn't.
#guard (Splice.applyTo twoFiles [Splice.before 0 "/*@ ensures 1; */"]).split ==
  [("a.c", "/*@ ensures 1; */\nint a = 1;\n\n"), ("b.c", "int b = 2;\n")]
#guard (Splice.applyTo twoFiles [Splice.before 12 "/*@ ensures 2; */"]).split ==
  [("a.c", "int a = 1;\n\n"), ("b.c", "/*@ ensures 2; */\nint b = 2;\n")]

-- the theorem that no value meets a `requires`
#guard (Prove.neverHolds "never0" { Spec.empty with requires := [{ term := .binop .lt (.var ⟨1, "x"⟩) (.int 0) },
    { term := .binop .lt (.int 0) (.var ⟨1, "x"⟩) }] }).map
    (has · "theorem never0 : ∀ (x₁ : Int), ¬ ((x₁ < 0) ∧ (0 < x₁)) := by") == some true
#guard Prove.neverHolds "never0" Spec.empty == none

-- a loop invariant goes on its own line just before its loop, with the same indentation
def loopSrc := "int f() {\n  while (1) {}\n}"
#guard Splice.apply loopSrc [Splice.beforeIndented loopSrc 12 "/*@ loop invariant 1; */"] ==
  "int f() {\n  /*@ loop invariant 1; */\n  while (1) {}\n}"
