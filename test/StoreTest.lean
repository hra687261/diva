import Diva.Cli.Commands

open Diva Commands

/-- The id of the first name of a program (`Var.firstId`): the ids below follow it. -/
private def n0 : Nat := Diva.Var.firstId

/-! The analysis of arrays and refs (`aevalExt`, `mayFailExt`), in `diva analyze`. It isn't
proved yet: `analyze` says so when only this analysis shows that a program can't fail. -/

-- a ref: its contents are the hint `!0`, which the inference finds
#guard Commands.text (analyze "let r = ref 0 in r := !r + 1; !r").out == [Report.unprovedSafe]
#guard Commands.text (analyze "!3").out == ["`!3`: may not be a ref (3)"]

-- an array: its length is the hint `!0.length`, and each index is checked
#guard Commands.text (analyze "let a = Array.make 3 0 in a.(3)").out ==
  ["`a.(3)`: the index (3) may be out of bounds (length: 3)"]
#guard Commands.text (analyze "let a = Array.make 10 0 in for i = 0 to 9 do a.(i) <- i done; a.(5)").out ==
  [Report.unprovedSafe]
#guard Commands.text (hints "let a = Array.make 10 0 in for i = 0 to 9 do a.(i) <- i done; a.(5)").out ==
  ["!0 : [0, 9]", "!0.length : 10", s!"i#{n0+4} : [0, 10]", s!"$%for#{n0+3} : ()",
   s!"!0 at i#{n0+4} : [<i#{n0+4}] [0, 9], others 0"]
#guard Commands.text (analyze "Array.make (0 - 1) 0").out == ["`Array.make (0 - 1) 0`: the length may be negative (-1)"]

-- what is read is what was written, element by element along the code: `a.(0)` is `true`,
-- and `a.(1)` is still `0`
#guard Commands.text (analyze "let a = Array.make 2 0 in a.(0) <- true; a.(0) + 1").out ==
  ["`a.(0) + 1`: the operands may not be integers (true and 1)"]
#guard Commands.text (analyze "let a = Array.make 2 0 in a.(0) <- true; a.(1) + 1").out ==
  [Report.unprovedSafe]
-- `a.(2) <- a.(2) + 3` reads `0`, so `!0` doesn't grow with each write
#guard Commands.text (hints "let a = Array.make 4 0 in a.(2) <- a.(2) + 3; a.(2)").out ==
  ["!0 : 0 ∪ 3", "!0.length : 4"]

-- a parameter knows the sites of its arrays: here two sites, of lengths 3 and 1
#guard Commands.text (analyze "let f a = a.(0) in f (Array.make 3 1) + f (Array.make 1 2)").out ==
  [Report.unprovedSafe]
#guard Commands.text (analyze "let f a i = a.(i) in f (Array.make 3 1) 3").out ==
  ["`a.(i)`: the index (3) may be out of bounds (length: 3) (in the call `f (Array.make 3 1) 3`)"]

-- the exit code follows the analysis of the store, but `cert` needs the proved checker
#guard (analyze "let r = ref 0 in !r").code == 0
#guard cert "let r = ref 0 in !r" ==
  { err := [s!"{Report.unprovedParts}, so there is no certificate (see `diva analyze`)"], code := 1 }
