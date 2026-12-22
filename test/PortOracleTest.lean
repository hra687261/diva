import Diva.Cli.Commands

open Diva PortOracle

/-- The error of `e`, or `""`. -/
def errorOf (e : Except PortOracle.Error String) : String :=
  match e with
  | .error e => e.msg
  | .ok _ => ""

-- `rust`: the Rust file of an answer
#guard (rust "{\"rust\": \"fn main() {}\"}").toOption == some "fn main() {}"
#guard errorOf (rust "{\"code\": \"fn main() {}\"}") == "the answer has no string `rust`"
#guard errorOf (rust "fn main() {}") == "the answer is not only JSON"

/-- An oracle that gives `wrong` first, then `right` once the question has a previous
    answer, and a check that accepts only `right`. `consult` asks at most `rounds` times. -/
def scripted (rounds : Nat) : PortOracle.Outcome String :=
  let wrong := "{\"rust\": \"wrong\"}"
  let right := "{\"rust\": \"right\"}"
  let ask : Option (String × String) → String
    | none => "first"
    | some _ => "again"
  let oracle (q : String) : Id String := if q == "first" then wrong else right
  let check (text : String) : Id (Option (List String × String)) :=
    if text == "right" then none else some (["the results differ"], "error")
  consult (fun s => [s]) oracle check ask rounds

#guard (scripted 2).rust == some "right"
#guard (scripted 2).log.flatMap (·.lines fun s => [s]) == ["round 1: rejected", "  the results differ", "round 2: accepted"]
#guard (scripted 1).rust == none
#guard ((scripted 1).errors.map (·.msg fun s => [s])) == some "the results differ\nLean's errors:\nerror"
