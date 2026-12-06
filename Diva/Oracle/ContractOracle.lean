import Diva.Verify.Prove
import Diva.Oracle.Grammar
import Diva.Oracle.Answer
import Diva.Oracle.Splice
import Diva.Frontend.Lang
import Diva.Oracle.ProveOracle

/-!
# LLM contracts for `diva spec` (untrusted)

The user writes the contract of a function `f`. To prove it, `diva prove` needs the
contracts of the functions that `f` calls. Here an oracle (an LLM) writes them.

- `calledWithoutContract` lists the functions without a contract that need one: those called by a
  function with a contract, or by a function in that list. If no function has a
  contract, all the functions need one (`functions`).
- `prompt` is the question: the program, the functions that need a contract, and
  why the previous answer was rejected.
- `consult` asks for all the missing contracts, adds them to the source
  (`contractEdits`), and checks each one with Lean (`checkContracts`). It keeps each
  contract that Lean proves, and asks again for the others, at most `rounds` times. It
  rejects a `requires` that no value meets, when Lean proves it (`Prove.neverHolds`).

`changes` rejects an answer that changes the code or the user's contracts. So Lean
still proves the user's contracts. The new contracts only help.

TODO: allow for hints/suggestions, when generating intermediary-function contracts
is not enough to prove the program, the llm should give the user hints on what
to do. (similar things can be applied to other interactions with llms)
-/

namespace Diva.ContractOracle

export Prove (calledWithoutContract)

/-- The item `i` of the source without its contract. -/
def code : Src.Item → Src.Item
  | .decl b _ invs => .decl b none invs
  | i => i

/-- The functions of `items`: the declarations `let rec f x = ...` and `let f x = ...`. -/
def functions (items : List (ItemOf α S)) : List α :=
  items.filterMap fun
    | .decl (.recFn f _ _) _ _ | .decl (.val f (.lam ..)) _ _ => some f
    | _ => none

/-- No item of `items` has a contract. -/
def noContract (items : List (ItemOf α S)) : Bool :=
  items.all fun | .decl _ sp _ => sp.isNone | .expr _ _ => true

/-- The functions of `items` that need a contract: `calledWithoutContract`, or all the functions if no
    function has a contract. -/
def toSpecify (items : List Item) : List Var :=
  if noContract items then functions items else calledWithoutContract items

/-- `cs` maps function names to new contracts. The edits insert each contract before
    its function in C, after it otherwise. Error if a name of `cs` isn't a function
    without a contract. -/
def contractEdits (l : Lang) (src : String) (items : List (Src.Item × Loc))
    (cs : List (String × String)) : Except String (List Splice.Edit) :=
  cs.mapM fun (f, text) =>
    -- `i == code i`: the item `i` has no contract
    match items.find? fun (i, _) => i == code i && functions [i] == [f] with
    | some (_, loc) => match l with
      | .c => pure (Splice.before loc.span.start text)
      | _ => pure (Splice.after src loc.span.stop text)
    | none => throw s!"`{f}` isn't a function without a contract"

/-- The start of a question about a program in the language `l`: what DIVA does, and the
    syntax. For OCaml and C, a short text: the frontend's errors tell the LLM the rest. -/
def intro : Lang → String
  | .diva => s!"DIVA proves that functions in a small ML-like language meet their contracts.

{grammar}"
  | .ocaml => "DIVA proves that OCaml functions meet their contracts. It supports a small
part of OCaml: functions on integers, booleans and lists, with `if`, `match` and
`let rec`. A contract is a Gospel comment just after its function. It names the result
and the parameters:

  let abs x = if x < 0 then -x else x
  (*@ r = abs x
      requires x > -1000
      ensures r >= 0 && (r = x || r = -x) *)"
  | .c => "DIVA proves that C functions meet their contracts. It supports a small part of
C: functions on `int`s, with `if`, loops, calls and recursion, without pointers, arrays
or structs. A contract is an ACSL comment just before its function:

  /*@ requires x > -1000;
      ensures \\result >= 0 && (\\result == x || \\result == -x); */
  int abs(int x) { if (x < 0) return -x; return x; }"

/-- Where a contract goes in the language `l`: before its function in C, after it
    otherwise. -/
def place : Lang → String
  | .c => "before"
  | _ => "after"

/-- An example contract of `f x` in the language `l`. -/
def contractExample : Lang → String
  | .c => "/*@ ensures \\result > x; */"
  | _ => "(*@ r = f x ensures r > x *)"

/-- An example answer: `texts` under the key `key`, as JSON. -/
def example_ (key : String) (texts : List (String × String)) : String :=
  (Lean.Json.mkObj [(key, Lean.Json.mkObj (texts.map fun (f, t) => (f, Lean.Json.str t)))]).compress

/-- The question about `src`, in the language `l`. `need`: the functions that need a
    contract. `scratch`: the user wrote no contract. `previous`: the previous answer, and
    why it was rejected. -/
def prompt (l : Lang) (src : SourceMap) (need : List String) (scratch : Bool)
    (previous : Option (String × String)) : String :=
  let need := ", ".intercalate (need.map (s!"`{·}`"))
  let task := if scratch then
      s!"Write a contract for each of these functions: {need}. Each contract says what its
function computes, as precisely as you can."
    else
      s!"To prove the contracts of this program, DIVA needs a contract for each function
that they call. These functions have none: {need}."
  s!"{intro l}

{task}

{src.markdown}
{rejected previous}
Write a contract for each of these functions, so that every contract can be proved.
DIVA puts each contract {place l} its function. It keeps each contract that Lean proves.

Answer with JSON only, in this format, with the contract of each function:

  {example_ "contracts" [("f", contractExample l)]}"
where
  /-- The previous answer, and why it was rejected, if there is one. -/
  rejected : Option (String × String) → String
    | none => ""
    | some (answer, reason) => s!"
Your previous answer was rejected, at least in part:

```
{answer}
```

Why:

{reason}
"

/-- What `consult` gives: the rounds, the accepted program if there is one, and why
    the last answer was rejected otherwise. -/
structure Outcome where
  log : List String
  program : Option SourceMap
  errors : String := ""
  /-- All is done: each function got a contract, and Lean proves the program. -/
  complete : Bool := true

/-- Why `items'` is rejected before Lean runs: it changes the code or a contract of
    `items`. This can still happen: a contract can close its comment and add code. -/
def changes (items items' : List Src.Item) : Option String :=
  if items.map code != items'.map code then some "it changes the code"
  else (items.zip items').findSome? fun
    | (.decl b (some sp) _, .decl _ sp' _) =>
      if sp' != some sp then some s!"it changes the contract of `{b.name}`" else none
    | _ => none

/-- The texts of an answer, one per line, for the log. -/
def describe (texts : List (String × String)) : List String :=
  texts.map fun (f, t) => s!"  {f}: {t}"

/-- What Lean can't prove in the file of `diva prove`, one line per theorem with an error
    (`ProveOracle.withErrors`). `f_body` is the proof that `f` meets its contract, and
    `topi_wp` the proof that a top-level expression doesn't fail. `o` is the file. -/
def unproved (o : Prove.Output) (errors : String) : List String :=
  (ProveOracle.withErrors o errors).map describeThm
where
  /-- The message when Lean can't prove the theorem `t`. -/
  describeThm : Prove.Thm → String
    | .body f => s!"`{f}` may not meet its contract"
    | .topWp _ | .topSafe _ => "a top-level expression: a call may break a `requires`"
    | t => s!"`{t.text}`"

/-- Ask `oracle` until Lean accepts the program, at most `rounds` times.
    - `read`: reads a program, in the language of the file: its items as in the source,
      and after the frontend (`Reader.both`).
    - `ask`: the question, given the previous answer and why it was rejected.
    - `edit`: the texts of an answer, by function, and the program with them.
    - `changes`: why a program is rejected before Lean runs, from its items in the source.
    - `lean`: Lean's errors on a file, or `none`.
    - `blocks`: whether an error in this theorem rejects the answer, given the items after
      the frontend. By default, every error does. An error outside every theorem always
      does. -/
def consultWith [Monad m] (oracle : String → m String) (lean : String → m (Option String))
    (read : SourceMap → m (Except String (List Src.Item × List Item)))
    (ask : Option (String × String) → String)
    (edit : String → Except String (List (String × String) × SourceMap))
    (changes : List Src.Item → Option String) (rounds : Nat)
    (blocks : List Item → Prove.Thm → Bool := fun _ _ => true) : m Outcome :=
  go rounds 1 none []
where
  go : Nat → Nat → Option (String × String) → List String → m Outcome
    | 0, _, previous, log => return { log, program := none, errors := (previous.map (·.2)).getD "" }
    | k + 1, i, previous, log => do
      let answer ← oracle (ask previous)
      match edit answer with
      | .error msg =>
        let log := log ++ [s!"round {i}: the answer of the oracle is wrong: {msg}"]
        go k (i + 1) (some (answer, msg)) log
      | .ok (texts, prog) =>
        let log := log ++ [s!"round {i}: the oracle proposes"] ++ describe texts
        let reject (why line : String) := go k (i + 1) (some (answer, why)) (log ++ [line])
        match ← read prog with
        | .error msg => reject s!"DIVA can't read the program: {msg}" "rejected: DIVA can't read the program"
        | .ok (src', items') =>
          if let some why := changes src' then reject why s!"rejected: {why}"
          else match Prove.file items' with
            | .error msg => reject msg s!"rejected: {msg}"
            | .ok out =>
              match ← lean out.text with
              | none => return { log := log ++ ["accepted"], program := some prog }
              | some errors =>
                let thms := ProveOracle.withErrors out errors
                if !thms.isEmpty && !thms.any (blocks items') then
                  return { log := log ++ ["accepted"], program := some prog }
                -- what Lean can't prove in the theorems that reject the answer, then Lean's errors
                let what := (thms.filter (blocks items')).map unproved.describeThm
                let what := if what.isEmpty then unproved out errors else what
                let why := "\n".intercalate (what ++ ["Lean's errors:", errors])
                reject why ("\n".intercalate ("rejected by Lean" :: what.map ("  " ++ ·)))

/-- The functions that the function `f` of `items` calls, other than `f`. -/
def callees (items : List Item) (f : Var) : List Var :=
  items.flatMap fun
    | .decl b _ _ => if b.name == f then (Prove.declFreeNames b).filter (· != f) else []
    | .expr _ _ => []

/-- The items of `items` that define functions, in the same order as `functions`. -/
def functionItems (items : List (ItemOf α S)) : List (ItemOf α S) :=
  items.filter fun i => !(functions [i]).isEmpty

/-- The contract of the function `f` in `items`, if it has one. -/
def specOf (items : List Item) (f : Var) : Option Spec :=
  items.findSome? fun
    | .decl b sp _ => if b.name == f then sp else none
    | .expr _ _ => none

/-- The contract of `i` says nothing about the result: it has no `ensures`, or only
    `ensures true`. -/
def saysNothing : Src.Item → Bool
  | .decl _ (some sp) _ => sp.ensures.all (· == .bool true)
  | _ => false

/-- The number of line ends in `s`. -/
def lineEnds (s : String) : Nat := s.foldl (fun n c => if c == '\n' then n + 1 else n) 0
-- TODO: avoid having to do this

/-- Check the new contracts of `proposed` in `prog`, in one Lean run. Gives the rejected
    contracts with why, and Lean's errors. A contract is rejected if Lean can't prove its
    function, or proves that no value meets its `requires` (`Prove.neverHolds`). -/
def checkContracts [Monad m] (lean : String → m (Option String))
    (read : SourceMap → m (Except String (List Src.Item × List Item)))
    (changes : List Src.Item → Option String) (items : List Item) (prog : SourceMap)
    (proposed : List Var) : m (Except String (List (Var × String) × String)) := do
  let .ok (src', items') ← read prog | return .error "DIVA can't read the program"
  if let some why := changes src' then return .error why
  -- the function `f` in the program read again: the place of `f` among the functions is
  -- the same, but its `Var` is new
  let again (f : Var) : Var := (functions items')[(functions items).idxOf f]?.getD f
  let .ok out := Prove.file items' | return .error "DIVA can't write the Lean file"
  -- the theorems that no value meets a `requires` (`never0`, `never1`, ...), after the
  -- file of `diva prove`. Each one comes with its function, and its first and last lines,
  -- counted from 1.
  let proofText := out.text ++ "\n\n"
  let lastProofLine := lineEnds proofText
  let mut text := proofText
  -- the number of lines of `text`
  let mut lines := lastProofLine
  let mut nevers : List (Var × Nat × Nat) := []
  for (f, i) in proposed.zipIdx do
    if let some sp := specOf items' (again f) then
      if let some thm := Prove.neverHolds s!"never{i}" sp then
        let n := lineEnds thm
        nevers := nevers ++ [(f, lines + 1, lines + n)]
        text := text ++ thm ++ "\n"
        lines := lines + n + 1
  let allErrors := (← lean text).getD ""
  -- the errors in the file of `diva prove`
  let errors := ProveOracle.errorsUpTo allErrors lastProofLine
  let mut rejected : List (Var × String) := []
  if !errors.isEmpty then
    let thms := ProveOracle.withErrors out errors
    -- an error outside every theorem
    if thms.isEmpty then return .error s!"Lean's errors:\n{errors}"
    for f in proposed do
      if thms.contains (.body (again f)) then
        rejected := rejected ++ [(f, "Lean can't prove that the function meets it")]
  -- Lean proves the theorem `never...` of `f` if no error is in its lines
  let errorLines := ProveOracle.errorLines allErrors
  for (f, first, last) in nevers do
    let proved := !errorLines.any fun n => first ≤ n && n ≤ last
    if proved && !(rejected.map (·.1)).contains f then
      rejected := rejected ++ [(f, "no value meets its `requires`: Lean proves it")]
  return .ok (rejected, errors)

/-- Ask `oracle` for the missing contracts of `src` (`toSpecify`), at most `rounds` times.
    Each question asks for all the functions without an accepted contract, and shows the
    contracts accepted so far. Lean checks each contract of an answer (`checkContracts`).
    A contract is kept if Lean proves it, and if the contracts of the functions that its
    function calls are kept too: its proof relies on them. The others are asked again.
    Then Lean checks the whole program. It may still fail: a contract may rely on a
    function that has no contract, and the user's contracts rely on all of them.
    `src` is in the language `l`. `located` are the items of `src` in the source, with
    their positions, and `items` the items after the frontend. `read` is as in
    `consultWith`. -/
def consult [Monad m] (l : Lang) (oracle : String → m String)
    (lean : String → m (Option String))
    (read : SourceMap → m (Except String (List Src.Item × List Item)))
    (src : SourceMap) (located : List (Src.Item × Loc)) (items : List Item) (rounds : Nat) :
    m Outcome := do
  let plain := located.map (·.1)
  let scratch := noContract items
  let need := (functions items).filter (toSpecify items).contains
  -- `src` with the contracts `cs`, by function name
  let withContracts (cs : List (String × String)) : Except String SourceMap :=
    return Splice.applyTo src (← contractEdits l src.text located cs)
  let names (fs : List String) := ", ".intercalate (fs.map (s!"`{·}`"))
  -- the accepted contracts, by function
  let mut accepted : List (Var × String) := []
  let mut log : List String := []
  let mut previous : Option (String × String) := none
  for i in [1:rounds + 1] do
    let pending := need.filter fun f => !(accepted.map (·.1)).contains f
    if pending.isEmpty then break
    let texts := accepted.map fun (f, t) => (f.name, t)
    let current := (withContracts texts).toOption.getD src
    let answer ← oracle (prompt l current (pending.map (·.name)) scratch previous)
    -- the contracts of the answer, by function
    let proposal : Except String (List (Var × String)) := do
      let cs ← Answer.texts "contracts" answer
      if cs.isEmpty then throw "the answer has no contract"
      cs.mapM fun (g, t) => match pending.find? (·.name == g) with
        | some f => pure (f, t)
        | none => throw s!"`{g}` isn't one of the functions asked for"
    let .ok proposed := proposal
      | let msg := match proposal with | .error msg => msg | .ok _ => ""
        log := log ++ [s!"round {i}: the answer of the oracle is wrong: {msg}"]
        previous := some (answer, msg)
    log := log ++ [s!"round {i}: the oracle proposes"] ++
      describe (proposed.map fun (f, t) => (f.name, t))
    let .ok prog := withContracts (texts ++ proposed.map fun (f, t) => (f.name, t))
      | log := log ++ ["rejected: DIVA can't place the contracts"]
        previous := some (answer, "DIVA can't place the contracts")
    match ← checkContracts lean read (changes plain) items prog (proposed.map (·.1)) with
    | .error why =>
      log := log ++ [s!"rejected: {why}"]
      previous := some (answer, why)
    | .ok (rejected, errors) =>
      -- the contracts that Lean proves, then only those whose callees' contracts are kept
      let mut kept := (proposed.map (·.1)).filter fun f => !(rejected.map (·.1)).contains f
      let mut whys := rejected
      for _ in proposed do
        let has (g : Var) := kept.contains g || (accepted.map (·.1)).contains g
        let drop := kept.filterMap fun f =>
          (callees items f |>.find? fun g => pending.contains g && !has g).map (f, ·)
        kept := kept.filter fun f => !(drop.map (·.1)).contains f
        whys := whys ++ drop.map fun (f, g) =>
          (f, s!"it relies on the contract of `{g.name}`, which isn't proved")
      for (f, why) in whys do
        log := log ++ [s!"rejected `{f.name}`: {why}"]
      if !kept.isEmpty then
        log := log ++ [s!"accepted: {names (kept.map (·.name))}"]
      accepted := accepted ++ proposed.filter fun (f, _) => kept.contains f
      let reasons := whys.map fun (f, why) => s!"`{f.name}`: {why}"
      let leanErrors := if errors.isEmpty then [] else ["Lean's errors:", errors]
      previous := some (answer, "\n".intercalate (reasons ++ leanErrors))
  let missing := (need.filter fun f => !(accepted.map (·.1)).contains f).map (·.name)
  let errors := match previous with
    | some (_, why) => if why.isEmpty then s!"No contract was accepted for {names missing}." else why
    | none => ""
  if accepted.isEmpty then
    return { log := log ++ ["", s!"No contract was accepted for {names missing}."],
             program := none, errors, complete := false }
  let prog := (withContracts (accepted.map fun (f, t) => (f.name, t))).toOption.getD src
  -- the summary
  let proved := accepted.map (·.1.name)
  let some (src', items') := (← read prog).toOption
    | return { log, program := some prog, errors := "DIVA can't read the program",
               complete := false }
  let empty := ((functions src').zip (functionItems src')).filterMap fun (g, it) =>
    if proved.contains g && saysNothing it then some g else none
  log := log ++ ["",
    s!"{proved.length} of {need.length} functions have a proved contract: {names proved}."]
  if !empty.isEmpty then
    log := log ++ [s!"These contracts say nothing about the result (no `ensures`): {names empty}."]
  if !missing.isEmpty then
    log := log ++ [s!"No contract was accepted for {names missing}."]
  -- Lean checks the whole program
  match Prove.file items' with
  | .error msg => return { log, program := some prog, errors := msg, complete := false }
  | .ok out =>
    match ← lean out.text with
    | none =>
      return { log := log ++ ["Lean proves the whole program."], program := some prog,
               errors, complete := missing.isEmpty }
    | some errs =>
      let what := unproved out errs
      return { log := log ++ ["Lean can't prove the whole program:"] ++ what.map ("  " ++ ·),
               program := some prog, errors := errs, complete := false }

end Diva.ContractOracle
