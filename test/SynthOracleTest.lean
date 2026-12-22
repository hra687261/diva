import Diva.Cli.Commands

open Diva SynthOracle Lean

/-- The items of `src`, as in the source. -/
def items (src : String) : List Src.Item := (parseItemsLoc.srcItems src).toOption.getD []

/-- An answer with the bodies `bs`, by function. -/
def answer (bs : List (String × String)) : String :=
  (Json.mkObj [("bodies", Json.mkObj (bs.map fun (f, b) => (f, Json.str b)))]).compress

/-- `abs` is a stub, with a contract. -/
def src := "let abs x = assert false\n(*@ ensures result >= 0 *)\n;; abs 3"

#guard (stubs (items src)).map (·.1) == ["abs"]

-- the stub with code: accepted
#guard changes (items src)
  (items "let abs x = if x < 0 then 0 - x else x\n(*@ ensures result >= 0 *)\n;; abs 3") == none

-- a changed contract, a stub left, a changed expression, or a new function: rejected
#guard (changes (items src) (items "let abs x = x\n(*@ ensures result >= x *)\n;; abs 3")).isSome
#guard (changes (items src) (items src)).isSome
#guard (changes (items src) (items "let abs x = x\n(*@ ensures result >= 0 *)\n;; abs 4")).isSome
#guard (changes (items src)
  (items "let abs x = x * x\n(*@ ensures result >= 0 *)\nlet f x = 0 - 1\n;; abs 3")).isSome

/-- A mock Lean, without IO: it accepts every file. -/
def lean (_ : String) : Id (Option String) := none

-- a program without a stub, or a stub without a contract
#guard (Commands.synthOracle (fun _ => ("" : Id String)) lean 1 "let f x = x").code == 1
#guard Commands.text (Commands.synthOracle (fun _ => ("" : Id String)) lean 1 "let f x = assert false").err ==
  ["the stub `f` has no contract"]

-- accepted: the body replaces `assert false`
#guard Commands.text (Commands.synthOracle (fun _ => (answer [("abs", "if x < 0 then 0 - x else x")] : Id String))
    lean 1 src).out ==
  ["round 1: the oracle proposes", "  abs: if x < 0 then 0 - x else x", "accepted", "",
   "let abs x = if x < 0 then 0 - x else x\n(*@ ensures result >= 0 *)\n;; abs 3"]
-- rejected: not only JSON, or a function that isn't a stub
#guard Commands.text (Commands.synthOracle (fun _ => (src : Id String)) lean 1 src).out ==
  ["round 1: the answer of the oracle is wrong: the answer is not only JSON"]
#guard Commands.text (Commands.synthOracle (fun _ => (answer [("f", "0")] : Id String)) lean 1 src).out ==
  ["round 1: the answer of the oracle is wrong: `f` isn't a function whose body is `assert false`"]

-- a stub with several parameters
#guard (stubs (items "let max a b = assert false\n(*@ ensures result >= a *)")).map (·.1) == ["max"]
#guard (stubs (items "let x = assert false")).isEmpty
