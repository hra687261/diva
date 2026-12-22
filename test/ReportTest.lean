import Diva.Frontend.Resolve
import Diva.AbsInt.ItvSound
import Diva.Cli.Report

open Diva Diva.AbsInt

/-- The outcome for the program `s`, with inferred hints. `fuel` runs the calls on
    literals (`Inline.expand`). -/
private def outcome (s : String) (fuel : Option Nat := none) : Option (Report.Outcome Itv) :=
  (Diva.parse s).toOption.map (Report.report [] · (fuel := fuel))

/-- The report for the program `s`. -/
private def check (s : String) (fuel : Option Nat := none) : Option (List String) :=
  (outcome s fuel).map (·.lines (fun _ => "") (fun _ => "") (fun _ => []))

#guard check "1 + 2" = some ["no runtime error is possible"]
#guard check "let f y = 10 / y in f 3" = some ["no runtime error is possible"]

-- division by zero. `f` isn't recursive: it has one summary per context (the value of
-- `y`), and only the body for `y = 0` divides by zero
#guard check "let f y = 10 / y in f 0 + f 3" = some [
  "`(10 / y)`: possible division by zero (divisor: 0)"]
-- a recursive function has one summary for all its calls, so `f 3` is
-- reported too
#guard check "let rec f y = 10 / y in f 3 + f 0" = some [
  "`(10 / y)`: possible division by zero (divisor: [0, 3])",
  "`(f 3)`: the function called may fail",
  "`(f 0)`: the function called may fail"]

/-- The report for the program `s`, where the calls on literals are run with the fuel
    1000. -/
private def checkRun (s : String) : Option (List String) := check s (some 1000)

-- `f 3` is run, and gives 3. `f 0` fails, so it is kept, and reported
#guard checkRun "let rec f y = 10 / y in f 3 + f 0" = some [
  "`(10 / y)`: possible division by zero (divisor: 0)",
  "`(f 0)`: the function called may fail"]
-- `count [1; 2; 3]` is run, and gives 3: no false alarm, unlike the summary of `count`
#guard check "let rec count l = match l with [] -> 0 | _ :: t -> 1 + count t in
  6 / count [1; 2; 3]" = some [
  "`(6 / (count (1 :: (2 :: (3 :: [])))))`: possible division by zero (divisor: [0, +∞])"]
#guard outcome "let rec count l = match l with [] -> 0 | _ :: t -> 1 + count t in
  6 / count [1; 2; 3]" (some 1000) == some .unprovedSafe
-- `count []` is run, and gives 0: the division by zero is reported
#guard checkRun "let rec count l = match l with [] -> 0 | _ :: t -> 1 + count t in
  6 / count []" = some ["`(6 / 0)`: possible division by zero (divisor: 0)"]
-- an argument may be the name of a literal
#guard outcome "let rec count l = match l with [] -> 0 | _ :: t -> 1 + count t in
  let l = [1; 2; 3] in 6 / count l" (some 1000) == some .unprovedSafe
-- a run that doesn't end runs out of fuel: the call is kept
#guard checkRun "let rec f x = f x in 10 / f 1" = some ["no runtime error is possible"]
-- the run sees only the functions and the literals around the call: `g` uses `n`, which
-- isn't a literal, so `g 3` isn't run, and its body is analyzed for `x = 3`
#guard checkRun "let n = 1 + 2 in let g x = x - n in 10 / g 3" = some [
  "`(10 / (g 3))`: possible division by zero (divisor: 0)"]

-- type errors
#guard check "1 + true" = some ["`(1 + true)`: the operands may not be integers (1 and true)"]
#guard check "1 :: 2" = some ["`(1 :: 2)`: the tail may not be a list (2)"]
#guard check "if 1 then 2 else 3" = some ["`1` may not be a boolean (1)"]
#guard check "match 1 with [] -> 0 | h :: t -> h" =
  some ["`(match 1 with [] -> 0 | h :: t -> h)`: may not match a list (1)"]
#guard check "y" = some ["`y` may be unbound"]

-- `assert`
#guard check "assert (1 < 2)" = some ["no runtime error is possible"]
-- one summary per context: only the body for `y = 7` fails
#guard check "let f y = assert (y < 5) in f 3; f 7" = some ["`(assert (y < 5))` may fail"]

-- dead branches are not reported
#guard check "if 1 < 2 then 0 else 1 / 0" = some ["no runtime error is possible"]
#guard check "match [1] with [] -> 1 / 0 | h :: t -> h" = some ["no runtime error is possible"]

-- a function given as an argument: a context can't describe it, so the call of `g` is
-- replaced by a copy of `g`, where `f` is that function (`Inline.Copies.fnArgs`)
#guard outcome "let g f = f 1 in g (fun x -> x + 1)" == some .unprovedSafe
-- the copy of `h` gives `f` to `g`: the call of `g` is copied too, and the body of
-- `fun x -> ...` is diagnosed at its call `f 1`, for `x = 1`
#guard check "let g f = f 1 in let h f = g f in h (fun x -> 10 / (x - 1))" = some [
  "`(10 / (x - 1))`: possible division by zero (divisor: 0)"]
-- a call through a name defined as another name: `k` is `f`, so `k 0` uses the summary
-- of `f` for `y = 0`
#guard check "let f y = 10 / y in let k = f in k 3 + k 0" = some [
  "`(10 / y)`: possible division by zero (divisor: 0)"]
-- a call inside a body: the body of `f` is diagnosed in the context `x = 0`, which only
-- `g 1` gives
#guard check "let f x = 10 / x in let g y = f (y - 1) in g 1 + g 5" = some [
  "`(10 / x)`: possible division by zero (divisor: 0)"]
-- a recursive function isn't copied: the analysis knows nothing about `f`. No
-- call of `fun x -> ...` is known, so its body isn't reported, but `f 1` is
#guard check "let rec g f = f 1 in g (fun x -> x + 1)" = some [
  "`(f 1)`: calls a function the analysis knows nothing about",
  "`(g (fun x -> (x + 1)))`: the function called may fail",
  "`(g (fun x -> (x + 1)))`: may raise an exception that isn't caught (ctor)"]

-- exceptions (not proved yet): an exception that isn't caught is reported at its
-- top-level item
#guard check "raise E" = some ["`(raise E)`: may raise an exception that isn't caught (E)"]
#guard outcome "try raise (E 1) with E x -> x + 1" == some .unprovedSafe
#guard outcome "let f x = if x < 0 then raise Neg else x in try f 1 with Neg -> 0" ==
  some .unprovedSafe
-- each call has its copy: `f 1` doesn't raise `Neg`
#guard outcome "let f x = if x < 0 then raise Neg else x in f 1; try f (0 - 1) with Neg -> 0" ==
  some .unprovedSafe
-- the handler gets the argument of the exception
#guard check "try raise (E 0) with E x -> 10 / x" =
  some ["`(10 / x)`: possible division by zero (divisor: 0)"]

-- the elements of lists (not proved yet): the hint of `l` is `list of [1, 3]`
#guard outcome "let rec sum l = match l with [] -> 0 | x :: xs -> x + sum xs in sum [1; 2; 3]" ==
  some .unprovedSafe
#guard check "let rec sum l = match l with [] -> 0 | x :: xs -> 10 / x + sum xs in sum [1; 0]" =
  some ["`(10 / x)`: possible division by zero (divisor: [0, 1])",
    "`(sum (1 :: (0 :: [])))`: the function called may fail"]

-- the code of a span (`Span.text`): without the spaces and comments that end it, on one
-- line. A span that doesn't start at byte 0 counts its bytes from the start of the file.
#guard trimEnd "let y = (a + b)  (* c *)  in y" 8 26 == 15
#guard Span.text "let y = (a +\n  b)  (* c *)  in y" ⟨8, 28⟩ == "(a + b)"
-- `é` takes two bytes
#guard Span.text "é = x + 1 (* z *) ;;" ⟨5, 19⟩ == "x + 1"
