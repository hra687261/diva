import Diva.Verify.Prove
import Diva.Oracle.Grammar
import Diva.Oracle.Answer
import Diva.Oracle.Splice
import Diva.Frontend.Lang
import Diva.Oracle.ProveOracle

/-!
# LLM contracts for `diva spec` (untrusted)

To prove the contract of `f`, `diva prove` needs contracts for the functions `f` calls.
An LLM writes them.

- `calledWithoutContract`: the functions that need one, called (maybe indirectly) by a
  top-level expression or by a function with a contract. All functions if none has a contract.
- `prompt`: the program, the functions that need a contract, and why the previous
  answer was rejected.
- `consult`: adds the contracts (`contractEdits`), and in C and Rust the loop invariants
  (`invariantEdits`), and checks them with Lean (`checkContracts`). It keeps the proved
  contracts and asks again for the others, at most `rounds` times. It rejects a
  `requires` that Lean proves no value meets (`Prove.neverHolds`).

Untrusted: `changes` rejects an answer that changes the code or the user's contracts, so
Lean still proves the user's contracts.

TODO: allow for hints/suggestions, when generating intermediary-function contracts
is not enough to prove the program, the llm should give the user hints on what
to do. (similar things can be applied to other interactions with llms)
-/

namespace Diva.ContractOracle

export Prove (calledWithoutContract)

/-- The item `i` without the positions of its loops without invariant
    (`ItemInfo.bareLoops`): an edit of the file before them moves them. -/
def unplaced : Src.Item → Src.Item
  | .decl b sp info => .decl b sp { info with bareLoops := [] }
  | .expr e info => .expr e { info with bareLoops := [] }

/-- The item `i` of the source without its contract, the invariants of its loops, and their
    positions (`unplaced`). -/
def code (i : Src.Item) : Src.Item :=
  match unplaced i with
  | .decl b _ info => .decl b none { info with invariants := [] }
  | .expr e info => .expr e { info with invariants := [] }

/-- The item `i` has a contract. -/
def hasContract : Item α S → Bool
  | .decl _ sp _ => sp.isSome
  | .expr _ _ => false

/-- The functions of `items`: the declarations `let rec f x = ...` and `let f x = ...`. -/
def functions (items : List (Item α S)) : List α :=
  items.filterMap fun
    | .decl (.recFn f _ _) _ _ | .decl (.recAnd f _ _) _ _ | .decl (.val f (.lam ..)) _ _ =>
      some f
    | _ => none

/-- No item of `items` has a contract. -/
def noContract (items : List (Item α S)) : Bool :=
  items.all fun | .decl _ sp _ => sp.isNone | .expr _ _ => true

/-- The functions of `items` that need a contract: `calledWithoutContract`, or all the functions if no
    function has a contract. -/
def toSpecify (items : List Item) : List Var :=
  if noContract items then functions items else calledWithoutContract items

/-- `cs` maps function names to new contracts. The edits insert each contract before
    its function in C, Rust and Go, after it otherwise. Error if a name of `cs` isn't a function
    without a contract. -/
def contractEdits (l : Lang) (src : String) (items : List (Src.Item × Loc))
    (cs : List (String × String)) : Except String (List Splice.Edit) :=
  cs.mapM fun (f, text) =>
    match items.find? fun (i, _) => !hasContract i && functions [i] == [f] with
    | some (_, loc) => match l with
      | .c | .rust | .go => pure (Splice.before loc.span.start text)
      | _ => pure (Splice.after src loc.span.stop text)
    | none => throw s!"`{f}` isn't a function without a contract"

/-- The loops without invariant of the item `i`: the byte where each one starts, in the
    order of the file (`ItemInfo.bareLoops`). -/
def loopsWithoutInvariant (i : Src.Item) : List Nat :=
  i.info.bareLoops.mergeSort

/-- `invs` maps function names to the invariants of their loops without invariant, one per
    loop, in the order of the file. The edits insert each one at its place: the byte of
    `ItemInfo.bareLoops`. -/
def invariantEdits (src : String) (items : List (Src.Item × Loc))
    (invs : List (String × List String)) : Except String (List Splice.Edit) := do
  let edits ← invs.mapM fun (f, texts) => do
    let some (i, l) := items.find? fun (i, _) => functions [i] == [f]
      | throw s!"`{f}` isn't a function"
    let starts := loopsWithoutInvariant i
    if texts.length != starts.length then
      throw s!"`{f}` has {starts.length} loops without an invariant, but the answer gives {texts.length} invariants"
    pure ((starts.zip texts).map fun (s, t) => Splice.beforeIndented src s t)
  return edits.flatten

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
  | .rust => "DIVA proves that Rust functions meet their contracts. It supports a small
part of Rust: functions on integers and booleans, with `if`, loops, calls and recursion.
A contract is a list of attributes of the crate `diva_contracts` just before its
function. `requires` names the parameters, and `ensures` names the result in a closure:

  #[diva_contracts::requires(x > -1000)]
  #[diva_contracts::ensures(|r| r >= 0 && (r == x || r == -x))]
  fn abs(x: i32) -> i32 { if x < 0 { -x } else { x } }"
  | .go => "DIVA proves that Go functions meet their contracts. It supports a small part
of Go: functions on integers and booleans, with `if`, loops, calls and recursion. A
contract is a list of comments `//@ requires e` and `//@ ensures e` just before its
function. In an `ensures`, `result` is the result of the function:

  //@ requires x > -1000
  //@ ensures result >= 0 && (result == x || result == -x)
  func abs(x int32) int32 { if x < 0 { return -x }; return x }"

/-- Where a contract goes in the language `l`: before its function in C, Rust and Go, after it
    otherwise. -/
def place : Lang → String
  | .c | .rust | .go => "before"
  | _ => "after"

/-- An example contract of `f x` in the language `l`. -/
def contractExample : Lang → String
  | .c => "/*@ ensures \\result > x; */"
  | .rust => "#[diva_contracts::ensures(|r| r > x)]"
  | .go => "//@ ensures result > x"
  | _ => "(*@ r = f x ensures r > x *)"

/-- An example answer: `texts` under the key `key`, as JSON. -/
def example_ (key : String) (texts : List (String × String)) : String :=
  (Lean.Json.mkObj [(key, Lean.Json.mkObj (texts.map fun (f, t) => (f, Lean.Json.str t)))]).compress

/-- An example of a loop invariant in the language `l`. Only C, Rust and Go have loop
    invariants. -/
def invariantExample : Lang → String
  | .rust => "diva_contracts::invariant!(0 <= i && i <= n);"
  | .go => "//@ invariant 0 <= i && i <= n"
  | _ => "/*@ loop invariant 0 <= i && i <= n; */"

/-- Where a loop invariant goes in the language `l`: in Rust, at the start of the body of
    its loop (`ItemInfo.bareLoops`), and in C and Go, just before its loop. -/
def invariantPlace : Lang → String
  | .rust => "at the start of the body of its loop"
  | _ => "just before its loop"

/-- The question about `src`, in the language `l`. `need`: the functions that need a
    contract. `loops`: the functions whose loops need an invariant, with the number of
    these loops. `scratch`: the user wrote no contract. `previous`: the previous answer,
    and why it was rejected. -/
def prompt (l : Lang) (src : SourceMap) (need : List String) (loops : List (String × Nat))
    (scratch : Bool) (previous : Option (String × String)) : String :=
  let names (fs : List String) := ", ".intercalate (fs.map (s!"`{·}`"))
  let contracts := if need.isEmpty then "" else if scratch then
      s!"Write a contract for each of these functions: {names need}. Each contract says what
its function computes, as precisely as you can. DIVA puts each contract {place l} its
function.
"
    else
      s!"To prove the contracts of this program, DIVA needs a contract for each function
that they call. These functions have none: {names need}. Write a contract for each one.
DIVA puts each contract {place l} its function.
"
  let counts := ", ".intercalate (loops.map fun (f, n) =>
    if n == 1 then s!"`{f}` has 1 loop" else s!"`{f}` has {n} loops")
  let invariants := if loops.isEmpty then "" else
      s!"
Lean can't prove these functions without loop invariants: {counts} without one. A loop
invariant holds before each iteration of its loop. Write one for each of these loops, in
the order of the file. DIVA puts each one {invariantPlace l}.
"
  -- the example answer: a contract, and invariants if loops need them
  let example_ := Lean.Json.mkObj (
    (if need.isEmpty then [] else
      [("contracts", Lean.Json.mkObj [("f", Lean.Json.str (contractExample l))])]) ++
    (if loops.isEmpty then [] else
      [("invariants", Lean.Json.mkObj [("f", Lean.Json.arr #[Lean.Json.str (invariantExample l)])])]))
  s!"{intro l}

{contracts}{invariants}
{src.markdown}
{rejected previous}
Every contract and invariant must be proved by Lean. DIVA keeps each one that Lean proves.

Answer with JSON only, in this format:

  {example_.compress}"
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

/-- Why `items'` is rejected before Lean runs: it changes the code, a contract or a loop
    invariant of `items`. This can still happen: a contract can close its comment and add
    code. -/
def changes (items items' : List Src.Item) : Option String :=
  if items.map code != items'.map code then some "it changes the code"
  else (items.zip items').findSome? fun (i, i') =>
    let invs' := i'.info.invariants
    if i.info.invariants.any fun (f, ts) => invs'.lookup f != some ts then
      some "it changes a loop invariant"
    else match i, i' with
      | .decl b (some sp) _, .decl _ sp' _ =>
        if sp' != some sp then some s!"it changes the contract of `{b.name}`" else none
      | _, _ => none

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

/-- Ask `oracle` until Lean accepts the program, at most `rounds` times. Each round:
    - `ask`: gives the question. It takes the previous answer and why it was rejected.
    - `edit`: parses the answer, and gives the program with the answer's texts inserted.
    - `read`: parses that program, into its items before and after the frontend.
    - `changes`: gives why that program is rejected before Lean runs (`none`: it isn't).
    - `lean`: checks the file of `prove` for that program, and gives Lean's errors.
    - `blocks`: says whether a theorem that Lean rejects also rejects the answer. By
      default, it does. An error outside every theorem always rejects it. -/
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
            | .error e => reject e.msg s!"rejected: {e.msg}"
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
def functionItems (items : List (Item α S)) : List (Item α S) :=
  items.filter fun i => !(functions [i]).isEmpty

/-- The contract of the function `f` in `items`, if it has one. -/
def specOf (items : List Item) (f : Var) : Option Spec :=
  items.findSome? fun
    | .decl b sp _ => if b.name == f then sp else none
    | .expr _ _ => none

/-- The contract of `i` says nothing about the result: it has no `ensures`, or only
    `ensures true`. -/
def saysNothing : Src.Item → Bool
  | .decl _ (some sp) _ => sp.ensures.all (·.term == .bool true)
  | _ => false


/-- What the oracle proposes for a function: its contract, and the invariants of its loops
    without invariant, in the order of the file. -/
structure Proposal where
  contract : Option String := none
  invariants : List String := []

/-- The proposals `ps`, one line per contract or invariant, for the log. -/
def describeProposals (ps : List (Var × Proposal)) : List String :=
  ps.flatMap fun (f, p) =>
    (p.contract.map fun c => s!"  {f.name}: {c}").toList ++
    p.invariants.zipIdx.map fun (t, i) => s!"  {f.name}, loop {i + 1}: {t}"

/-- The number of line ends in `s`. -/
def lineEnds (s : String) : Nat := s.foldl (fun n c => if c == '\n' then n + 1 else n) 0

/-- Check the new contracts and invariants of `proposed` in `prog`, in one Lean run.
    `withContract` are the functions of `proposed` with a new contract. Gives the rejected
    functions with why, and Lean's errors. A function is rejected if Lean can't prove it,
    or proves that no value meets its new `requires` (`Prove.neverHolds`). -/
def checkContracts [Monad m] (lean : String → m (Option String))
    (read : SourceMap → m (Except String (List Src.Item × List Item)))
    (changes : List Src.Item → Option String) (items : List Item) (prog : SourceMap)
    (proposed withContract : List Var) : m (Except String (List (Var × String) × String)) := do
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
  for (f, i) in withContract.zipIdx do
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
        rejected := rejected ++ [(f, "Lean can't prove that the function meets its contract")]
  -- Lean proves the theorem `never...` of `f` if no error is in its lines
  let errorLines := ProveOracle.errorLines allErrors
  for (f, first, last) in nevers do
    let proved := !errorLines.any fun n => first ≤ n && n ≤ last
    if proved && !(rejected.map (·.1)).contains f then
      rejected := rejected ++ [(f, "no value meets its `requires`: Lean proves it")]
  return .ok (rejected, errors)

/-- The functions of `items` whose proof Lean can't do now: those whose proof obligation
    (`f_body`) has an error. `lean` is as in `consultWith`. -/
def unprovedNow [Monad m] (lean : String → m (Option String)) (items : List Item) :
    m (List Var) := do
  let .ok out := Prove.file items | return functions items
  let some errors ← lean out.text | return []
  return ProveOracle.failing out errors

/-- The functions of `items` whose loops may need an invariant: those with loops without
    invariant (`loopsWithoutInvariant`) that have a contract or need one (`toSpecify`).
    `located` are the items in the source, with their positions. -/
def withLoopsToFill (located : List (Src.Item × Loc)) (items : List Item) : List Var :=
  let need := toSpecify items
  let fnItems := located.filter fun (i, _) => !(functions [i]).isEmpty
  ((functions items).zip (fnItems.zip (functionItems items))).filterMap fun (f, (i, l), it) =>
    if (loopsWithoutInvariant i).isEmpty then none
    else if need.contains f || hasContract it then some f else none

/-- Ask `oracle`, at most `rounds` times, for the missing contracts (`toSpecify`) and loop
    invariants (`withLoopsToFill`). A function is kept if Lean proves it and the contracts
    of its callees are kept. Then Lean checks the whole program. -/
def consult [Monad m] (l : Lang) (oracle : String → m String)
    (lean : String → m (Option String))
    (read : SourceMap → m (Except String (List Src.Item × List Item)))
    (src : SourceMap) (located : List (Src.Item × Loc)) (items : List Item) (rounds : Nat) :
    m Outcome := do
  let plain := located.map (·.1)
  let scratch := noContract items
  let need := (functions items).filter (toSpecify items).contains
  -- the functions whose loops need invariants. Lean runs only if a function with a
  -- contract has loops without invariant.
  let loopy := withLoopsToFill located items
  let failing ← if loopy.all need.contains then pure [] else unprovedNow lean items
  let needInv := loopy.filter fun f => need.contains f || failing.contains f
  let all := (functions items).filter fun f => need.contains f || needInv.contains f
  let names (fs : List String) := ", ".intercalate (fs.map (s!"`{·}`"))
  if all.isEmpty then
    return { log := ["Lean proves the program: it needs no new contract or loop invariant."],
             program := none }
  -- the number of loops without invariant of each function
  let fnLocated := located.filter fun (i, _) => !(functions [i]).isEmpty
  let loopCount (f : Var) : Nat := match fnLocated[(functions items).idxOf f]? with
    | some (i, _) => (loopsWithoutInvariant i).length
    | none => 0
  -- `src` with the proposals `ps`
  let withProposals (ps : List (Var × Proposal)) : Except String SourceMap := do
    let cs := ps.filterMap fun (f, p) => p.contract.map (f.name, ·)
    let is := ps.filterMap fun (f, p) =>
      if p.invariants.isEmpty then none else some (f.name, p.invariants)
    let edits := (← contractEdits l src.text located cs) ++ (← invariantEdits src.text located is)
    return Splice.applyTo src edits
  -- the accepted proposals, by function
  let mut accepted : List (Var × Proposal) := []
  let mut log : List String := []
  let mut previous : Option (String × String) := none
  for i in [1:rounds + 1] do
    let pending := all.filter fun f => !(accepted.map (·.1)).contains f
    if pending.isEmpty then break
    let current := (withProposals accepted).toOption.getD src
    let pendingNeed := (pending.filter need.contains).map (·.name)
    let pendingLoops := (pending.filter needInv.contains).map fun f => (f.name, loopCount f)
    let answer ← oracle (prompt l current pendingNeed pendingLoops scratch previous)
    -- what the answer proposes, by function
    let proposal : Except String (List (Var × Proposal)) := do
      let cs ← Answer.textsIfAny "contracts" answer
      let is ← Answer.lists "invariants" answer
      if cs.isEmpty && is.isEmpty then throw "the answer has no contract and no invariant"
      for (g, _) in cs do
        unless pendingNeed.contains g do throw s!"`{g}` isn't one of the functions that need a contract"
      for (g, _) in is do
        unless pendingLoops.any (·.1 == g) do throw s!"`{g}` isn't one of the functions whose loops need an invariant"
      -- a function that needs a contract is proposed only with one
      return pending.filterMap fun f =>
        let p : Proposal := { contract := cs.lookup f.name, invariants := (is.lookup f.name).getD [] }
        if p.contract.isNone && (need.contains f || p.invariants.isEmpty) then none else some (f, p)
    let .ok proposed := proposal
      | let msg := match proposal with | .error msg => msg | .ok _ => ""
        log := log ++ [s!"round {i}: the answer of the oracle is wrong: {msg}"]
        previous := some (answer, msg)
    log := log ++ [s!"round {i}: the oracle proposes"] ++ describeProposals proposed
    let prog ← match withProposals (accepted ++ proposed) with
      | .ok prog => pure prog
      | .error msg =>
        log := log ++ [s!"rejected: {msg}"]
        previous := some (answer, msg)
        continue
    let withContract := proposed.filterMap fun (f, p) => p.contract.map fun _ => f
    match ← checkContracts lean read (changes plain) items prog (proposed.map (·.1)) withContract with
    | .error why =>
      log := log ++ [s!"rejected: {why}"]
      previous := some (answer, why)
    | .ok (rejected, errors) =>
      -- the functions that Lean proves, then only those whose callees' contracts are kept
      let mut kept := (proposed.map (·.1)).filter fun f => !(rejected.map (·.1)).contains f
      let mut whys := rejected
      for _ in proposed do
        let has (g : Var) := kept.contains g || (accepted.map (·.1)).contains g
        let drop := kept.filterMap fun f =>
          (callees items f |>.find? fun g => pending.contains g && need.contains g && !has g).map (f, ·)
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
  let done := accepted.map (·.1)
  let missing := (need.filter fun f => !done.contains f).map (·.name)
  let missingInv := (needInv.filter fun f => !done.contains f).map (·.name)
  let errors := match previous with
    | some (_, why) =>
      if why.isEmpty then s!"No answer was accepted for {names (missing ++ missingInv)}." else why
    | none => ""
  if accepted.isEmpty then
    return { log := log ++ ["", s!"No answer was accepted for {names (all.map (·.name))}."],
             program := none, errors, complete := false }
  let prog := (withProposals accepted).toOption.getD src
  -- the summary
  let proved := (need.filter done.contains).map (·.name)
  let provedInv := (needInv.filter done.contains).map (·.name)
  let some (src', items') := (← read prog).toOption
    | return { log, program := some prog, errors := "DIVA can't read the program",
               complete := false }
  let empty := ((functions src').zip (functionItems src')).filterMap fun (g, it) =>
    if proved.contains g && saysNothing it then some g else none
  log := log ++ [""]
  if !need.isEmpty then
    log := log ++ [s!"{proved.length} of {need.length} functions have a proved contract: {names proved}."]
  if !needInv.isEmpty then
    log := log ++ [s!"{provedInv.length} of {needInv.length} functions have proved loop invariants: {names provedInv}."]
  if !empty.isEmpty then
    log := log ++ [s!"These contracts say nothing about the result (no `ensures`): {names empty}."]
  if !missing.isEmpty then
    log := log ++ [s!"No contract was accepted for {names missing}."]
  if !missingInv.isEmpty then
    log := log ++ [s!"No loop invariants were accepted for {names missingInv}."]
  -- Lean checks the whole program
  match Prove.file items' with
  | .error e => return { log, program := some prog, errors := e.msg, complete := false }
  | .ok out =>
    match ← lean out.text with
    | none =>
      return { log := log ++ ["Lean proves the whole program."], program := some prog,
               errors, complete := missing.isEmpty && missingInv.isEmpty }
    | some errs =>
      let what := unproved out errs
      return { log := log ++ ["Lean can't prove the whole program:"] ++ what.map ("  " ++ ·),
               program := some prog, errors := errs, complete := false }

end Diva.ContractOracle
