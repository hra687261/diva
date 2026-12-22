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

/-- The names `fs`, as `` `f`, `g` ``. -/
def names (fs : List String) : String := ", ".intercalate (fs.map (s!"`{·}`"))

/-- A type whose values have a text, for the errors and changes of an oracle. -/
class HasMsg (α : Type) where
  msg : α → String

/-- The functions that a question asks about. -/
inductive Asked where
  /-- The functions that need a contract. -/
  | contract
  /-- The functions whose loops need an invariant. -/
  | invariants
  /-- The stubs: the functions whose body is `assert false`. -/
  | stub
  deriving BEq

/-- The text of `a`. -/
def Asked.text : Asked → String
  | .contract => "the functions that need a contract"
  | .invariants => "the functions whose loops need an invariant"
  | .stub => "the functions whose body is `assert false`"

/-- Why an answer isn't in the format, or doesn't fit the program. -/
inductive Error where
  | answer (e : Answer.Error)
  /-- `f` has `loops` loops without an invariant, but the answer gives `texts` invariants. -/
  | invariantCount (f : String) (loops texts : Nat)
  | empty
  /-- The answer is about `f`, which isn't one of the functions `what`. -/
  | notAsked (f : String) (what : Asked)
  deriving BEq

/-- The text of `e`. -/
def Error.msg : Error → String
  | .answer e => e.msg
  | .invariantCount f loops texts =>
    s!"`{f}` has {loops} loops without an invariant, but the answer gives {texts} invariants"
  | .empty => "the answer has no contract and no invariant"
  | .notAsked f what => s!"`{f}` isn't one of {what.text}"

instance : HasMsg Error := ⟨Error.msg⟩

/-- What an answer changes, outside what it may write. -/
inductive Change where
  | code
  | invariant
  | contract (f : String)
  deriving BEq

/-- The text of `c`. -/
def Change.msg : Change → String
  | .code => "it changes the code"
  | .invariant => "it changes a loop invariant"
  | .contract f => s!"it changes the contract of `{f}`"

instance : HasMsg Change := ⟨Change.msg⟩

/-- The message when Lean can't prove the theorem `t`. -/
def describeThm : Prove.Thm → String
  | .body f => s!"`{f}` may not meet its contract"
  | .topWp _ | .topSafe _ => "a top-level expression: a call may break a `requires`"
  | t => s!"`{t.text}`"

/-- Why a proposal for one function is rejected. -/
inductive FnReject where
  | unproved
  | neverHolds
  /-- It relies on the contract of `g`, which isn't proved. -/
  | reliesOn (g : Var)
  deriving BEq

/-- The text of `r`. -/
def FnReject.msg : FnReject → String
  | .unproved => "Lean can't prove that the function meets its contract"
  | .neverHolds => "no value meets its `requires`: Lean proves it"
  | .reliesOn g => s!"it relies on the contract of `{g.name}`, which isn't proved"

/-- Why an answer is rejected. `E`: why it isn't in the format. `C`: what it changes. -/
inductive Reject (E C : Type) where
  | format (e : E)
  /-- The program can't be read, with the error if it is given. -/
  | unreadable (e : Option ReadError)
  | changes (c : C)
  | prove (e : Prove.Error)
  | noLeanFile
  /-- Lean's `errors`, outside every theorem. -/
  | leanErrors (errors : String)
  /-- Lean can't prove the theorems `thms`, with its `errors`. -/
  | lean (thms : List Prove.Thm) (errors : String)
  /-- The proposals of some functions are rejected, with Lean's `errors`. -/
  | functions (whys : List (Var × FnReject)) (errors : String)
  deriving BEq

variable {E C : Type} [HasMsg E] [HasMsg C]

/-- The text of `r`, for the question and the last error. -/
def Reject.msg : Reject E C → String
  | .format e => HasMsg.msg e
  | .unreadable none => "DIVA can't read the program"
  | .unreadable (some e) => s!"DIVA can't read the program: {e.msg}"
  | .changes c => HasMsg.msg c
  | .prove e => e.msg
  | .noLeanFile => "DIVA can't write the Lean file"
  | .leanErrors errors => s!"Lean's errors:\n{errors}"
  | .lean thms errors => "\n".intercalate (thms.map describeThm ++ ["Lean's errors:", errors])
  | .functions whys errors =>
    let leanErrors := if errors.isEmpty then [] else ["Lean's errors:", errors]
    "\n".intercalate (whys.map (fun (f, why) => s!"`{f.name}`: {why.msg}") ++ leanErrors)

/-- `r` says nothing: no function is rejected, and Lean gives no error. -/
def Reject.isEmpty : Reject E C → Bool
  | .functions whys errors => whys.isEmpty && errors.isEmpty
  | _ => false

/-- What the oracle proposes for a function: its contract, and the invariants of its loops
    without invariant, in the order of the file. -/
structure Proposal where
  contract : Option String := none
  invariants : List String := []
  deriving BEq

/-- A line of the summary of `consult`. -/
inductive Summary where
  /-- `fs` of the `n` functions that need a contract have a proved one. -/
  | contracts (n : Nat) (fs : List String)
  | invariants (n : Nat) (fs : List String)
  /-- The contracts of `fs` have no `ensures`. -/
  | saysNothing (fs : List String)
  | noContract (fs : List String)
  | noInvariants (fs : List String)
  | proved
  | notProved (thms : List Prove.Thm)
  deriving BEq

/-- The lines of `s`. -/
def Summary.lines : Summary → List String
  | .contracts n fs => [s!"{fs.length} of {n} functions have a proved contract: {names fs}."]
  | .invariants n fs => [s!"{fs.length} of {n} functions have proved loop invariants: {names fs}."]
  | .saysNothing fs => [s!"These contracts say nothing about the result (no `ensures`): {names fs}."]
  | .noContract fs => [s!"No contract was accepted for {names fs}."]
  | .noInvariants fs => [s!"No loop invariants were accepted for {names fs}."]
  | .proved => ["Lean proves the whole program."]
  | .notProved thms => "Lean can't prove the whole program:" :: thms.map (s!"  {describeThm ·}")

/-- A step of `consult`, for the log. `E` and `C` are those of `Reject`. -/
inductive Event (E C : Type) where
  /-- The answer of round `i` is wrong. -/
  | wrong (i : Nat) (e : E)
  /-- In round `i`, the oracle proposes the texts `texts`, by function name. -/
  | proposes (i : Nat) (texts : List (String × String))
  /-- In round `i`, the oracle proposes `ps`. -/
  | proposals (i : Nat) (ps : List (Var × Proposal))
  | rejected (r : Reject E C)
  | accepted
  | rejectedFn (f : Var) (why : FnReject)
  | acceptedFns (fs : List Var)
  /-- Lean proves the program without a new contract or loop invariant. -/
  | noneNeeded
  /-- No answer is accepted for `fs`. -/
  | noneAccepted (fs : List String)
  | summary (s : List Summary)
  deriving BEq

/-- The lines of `e`. -/
def Event.lines : Event E C → List String
  | .wrong i e => [s!"round {i}: the answer of the oracle is wrong: {HasMsg.msg e}"]
  | .proposes i texts => s!"round {i}: the oracle proposes" :: texts.map fun (f, t) => s!"  {f}: {t}"
  | .proposals i ps => s!"round {i}: the oracle proposes" :: ps.flatMap fun (f, p) =>
    (p.contract.map fun c => s!"  {f.name}: {c}").toList ++
    p.invariants.zipIdx.map fun (t, i) => s!"  {f.name}, loop {i + 1}: {t}"
  | .rejected (.unreadable _) => ["rejected: DIVA can't read the program"]
  | .rejected (.lean thms _) => ["\n".intercalate ("rejected by Lean" :: thms.map (s!"  {describeThm ·}"))]
  | .rejected r => [s!"rejected: {r.msg}"]
  | .accepted => ["accepted"]
  | .rejectedFn f why => [s!"rejected `{f.name}`: {why.msg}"]
  | .acceptedFns fs => [s!"accepted: {names (fs.map (·.name))}"]
  | .noneNeeded => ["Lean proves the program: it needs no new contract or loop invariant."]
  | .noneAccepted fs => ["", s!"No answer was accepted for {names fs}."]
  | .summary s => "" :: s.flatMap (·.lines)

/-- Why `consult` doesn't end with a proved program. -/
inductive Failure (E C : Type) where
  /-- The last answer is rejected. -/
  | rejected (r : Reject E C)
  | noneAccepted (fs : List String)
  /-- Lean's `errors` on the whole program. -/
  | lean (errors : String)
  deriving BEq

/-- The text of `f`. -/
def Failure.msg : Failure E C → String
  | .rejected r => r.msg
  | .noneAccepted fs => s!"No answer was accepted for {names fs}."
  | .lean errors => errors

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
    its function in C, Rust and Go, after it otherwise. A name that isn't a function
    without a contract gets no edit: `consult` rejects it before (`Error.notAsked`). -/
def contractEdits (l : Lang) (src : String) (items : List (Src.Item × Loc))
    (cs : List (String × String)) : List Splice.Edit :=
  cs.filterMap fun (f, text) =>
    (items.find? fun (i, _) => !hasContract i && functions [i] == [f]).map fun (_, loc) =>
      match l with
      | .c | .rust | .go => Splice.before loc.span.start text
      | _ => Splice.after src loc.span.stop text

/-- The loops without invariant of the item `i`: the byte where each one starts, in the
    order of the file (`ItemInfo.bareLoops`). -/
def loopsWithoutInvariant (i : Src.Item) : List Nat :=
  i.info.bareLoops.mergeSort

/-- `invs` maps function names to the invariants of their loops without invariant, one per
    loop, in the order of the file. The edits insert each one at its place: the byte of
    `ItemInfo.bareLoops`. A name that isn't a function gets no edit, as in `contractEdits`. -/
def invariantEdits (src : String) (items : List (Src.Item × Loc))
    (invs : List (String × List String)) : Except Error (List Splice.Edit) := do
  let edits ← invs.mapM fun (f, texts) => do
    let some (i, _) := items.find? fun (i, _) => functions [i] == [f] | pure []
    let starts := loopsWithoutInvariant i
    if texts.length != starts.length then
      throw (.invariantCount f starts.length texts.length)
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
    (scratch : Bool) (previous : Option (String × Reject Error Change)) : String :=
  let previous := previous.map fun (answer, why) => (answer, why.msg)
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
structure Outcome (E C : Type) where
  log : List (Event E C)
  program : Option SourceMap
  errors : Option (Failure E C) := none
  /-- All is done: each function got a contract, and Lean proves the program. -/
  complete : Bool := true

/-- Why `items'` is rejected before Lean runs: it changes the code, a contract or a loop
    invariant of `items`. This can still happen: a contract can close its comment and add
    code. -/
def changes (items items' : List Src.Item) : Option Change :=
  if items.map code != items'.map code then some .code
  else (items.zip items').findSome? fun (i, i') =>
    let invs' := i'.info.invariants
    if i.info.invariants.any fun (f, ts) => invs'.lookup f != some ts then
      some .invariant
    else match i, i' with
      | .decl b (some sp) _, .decl _ sp' _ =>
        if sp' != some sp then some (.contract b.name) else none
      | _, _ => none

/-- Ask `oracle` until Lean accepts the program, at most `rounds` times. Each round:
    - `ask`: gives the question. It takes the previous answer and why it was rejected.
    - `edit`: parses the answer, and gives the program with the answer's texts inserted.
    - `read`: parses that program, into its items before and after the frontend.
    - `changes`: gives why that program is rejected before Lean runs (`none`: it isn't).
    - `lean`: checks the file of `prove` for that program, and gives Lean's errors.
    - `blocks`: says whether a theorem that Lean rejects also rejects the answer. By
      default, it does. An error outside every theorem always rejects it. -/
def consultWith [Monad m] (oracle : String → m String) (lean : String → m (Option String))
    (read : SourceMap → m (Except ReadError (List Src.Item × List Item)))
    (ask : Option (String × Reject E C) → String)
    (edit : String → Except E (List (String × String) × SourceMap))
    (changes : List Src.Item → Option C) (rounds : Nat)
    (blocks : List Item → Prove.Thm → Bool := fun _ _ => true) : m (Outcome E C) :=
  go rounds 1 none []
where
  go : Nat → Nat → Option (String × Reject E C) → List (Event E C) → m (Outcome E C)
    | 0, _, previous, log =>
      return { log, program := none, errors := previous.map (.rejected ·.2) }
    | k + 1, i, previous, log => do
      let answer ← oracle (ask previous)
      match edit answer with
      | .error e => go k (i + 1) (some (answer, .format e)) (log ++ [.wrong i e])
      | .ok (texts, prog) =>
        let log := log ++ [.proposes i texts]
        let reject (why : Reject E C) := go k (i + 1) (some (answer, why)) (log ++ [.rejected why])
        match ← read prog with
        | .error e => reject (.unreadable (some e))
        | .ok (src', items') =>
          if let some c := changes src' then reject (.changes c)
          else match Prove.file items' with
            | .error e => reject (.prove e)
            | .ok out =>
              match ← lean out.text with
              | none => return { log := log ++ [.accepted], program := some prog }
              | some errors =>
                let thms := ProveOracle.withErrors out errors
                if !thms.isEmpty && !thms.any (blocks items') then
                  return { log := log ++ [.accepted], program := some prog }
                -- what Lean can't prove in the theorems that reject the answer, then Lean's errors
                let what := thms.filter (blocks items')
                reject (.lean (if what.isEmpty then thms else what) errors)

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



/-- The number of line ends in `s`. -/
def lineEnds (s : String) : Nat := s.foldl (fun n c => if c == '\n' then n + 1 else n) 0

/-- Check the new contracts and invariants of `proposed` in `prog`, in one Lean run.
    `withContract` are the functions of `proposed` with a new contract. Gives the rejected
    functions with why, and Lean's errors. A function is rejected if Lean can't prove it,
    or proves that no value meets its new `requires` (`Prove.neverHolds`). -/
def checkContracts [Monad m] (lean : String → m (Option String))
    (read : SourceMap → m (Except ReadError (List Src.Item × List Item)))
    (changes : List Src.Item → Option Change) (items : List Item) (prog : SourceMap)
    (proposed withContract : List Var) :
    m (Except (Reject Error Change) (List (Var × FnReject) × String)) := do
  let .ok (src', items') ← read prog | return .error (.unreadable none)
  if let some c := changes src' then return .error (.changes c)
  -- the function `f` in the program read again: the place of `f` among the functions is
  -- the same, but its `Var` is new
  let again (f : Var) : Var := (functions items')[(functions items).idxOf f]?.getD f
  let .ok out := Prove.file items' | return .error .noLeanFile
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
  let mut rejected : List (Var × FnReject) := []
  if !errors.isEmpty then
    let thms := ProveOracle.withErrors out errors
    -- an error outside every theorem
    if thms.isEmpty then return .error (.leanErrors errors)
    for f in proposed do
      if thms.contains (.body (again f)) then
        rejected := rejected ++ [(f, .unproved)]
  -- Lean proves the theorem `never...` of `f` if no error is in its lines
  let errorLines := ProveOracle.errorLines allErrors
  for (f, first, last) in nevers do
    let proved := !errorLines.any fun n => first ≤ n && n ≤ last
    if proved && !(rejected.map (·.1)).contains f then
      rejected := rejected ++ [(f, .neverHolds)]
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
  ((functions items).zip (fnItems.zip (functionItems items))).filterMap fun (f, (i, _), it) =>
    if (loopsWithoutInvariant i).isEmpty then none
    else if need.contains f || hasContract it then some f else none

/-- Ask `oracle`, at most `rounds` times, for the missing contracts (`toSpecify`) and loop
    invariants (`withLoopsToFill`). A function is kept if Lean proves it and the contracts
    of its callees are kept. Then Lean checks the whole program. -/
def consult [Monad m] (l : Lang) (oracle : String → m String)
    (lean : String → m (Option String))
    (read : SourceMap → m (Except ReadError (List Src.Item × List Item)))
    (src : SourceMap) (located : List (Src.Item × Loc)) (items : List Item) (rounds : Nat) :
    m (Outcome Error Change) := do
  let plain := located.map (·.1)
  let scratch := noContract items
  let need := (functions items).filter (toSpecify items).contains
  -- the functions whose loops need invariants. Lean runs only if a function with a
  -- contract has loops without invariant.
  let loopy := withLoopsToFill located items
  let failing ← if loopy.all need.contains then pure [] else unprovedNow lean items
  let needInv := loopy.filter fun f => need.contains f || failing.contains f
  let all := (functions items).filter fun f => need.contains f || needInv.contains f
  if all.isEmpty then
    return { log := [.noneNeeded], program := none }
  -- the number of loops without invariant of each function
  let fnLocated := located.filter fun (i, _) => !(functions [i]).isEmpty
  let loopCount (f : Var) : Nat := match fnLocated[(functions items).idxOf f]? with
    | some (i, _) => (loopsWithoutInvariant i).length
    | none => 0
  -- `src` with the proposals `ps`
  let withProposals (ps : List (Var × Proposal)) : Except Error SourceMap := do
    let cs := ps.filterMap fun (f, p) => p.contract.map (f.name, ·)
    let is := ps.filterMap fun (f, p) =>
      if p.invariants.isEmpty then none else some (f.name, p.invariants)
    let edits := contractEdits l src.text located cs ++ (← invariantEdits src.text located is)
    return Splice.applyTo src edits
  -- the accepted proposals, by function
  let mut accepted : List (Var × Proposal) := []
  let mut log : List (Event Error Change) := []
  let mut previous : Option (String × Reject Error Change) := none
  for i in [1:rounds + 1] do
    let pending := all.filter fun f => !(accepted.map (·.1)).contains f
    if pending.isEmpty then break
    let current := (withProposals accepted).toOption.getD src
    let pendingNeed := (pending.filter need.contains).map (·.name)
    let pendingLoops := (pending.filter needInv.contains).map fun f => (f.name, loopCount f)
    let answer ← oracle (prompt l current pendingNeed pendingLoops scratch previous)
    -- what the answer proposes, by function
    let proposal : Except Error (List (Var × Proposal)) := do
      let cs ← (Answer.textsIfAny "contracts" answer).mapError .answer
      let is ← (Answer.lists "invariants" answer).mapError .answer
      if cs.isEmpty && is.isEmpty then throw .empty
      for (g, _) in cs do
        unless pendingNeed.contains g do throw (.notAsked g .contract)
      for (g, _) in is do
        unless pendingLoops.any (·.1 == g) do throw (.notAsked g .invariants)
      -- a function that needs a contract is proposed only with one
      return pending.filterMap fun f =>
        let p : Proposal := { contract := cs.lookup f.name, invariants := (is.lookup f.name).getD [] }
        if p.contract.isNone && (need.contains f || p.invariants.isEmpty) then none else some (f, p)
    let proposed ← match proposal with
      | .ok ps => pure ps
      | .error e =>
        log := log ++ [.wrong i e]
        previous := some (answer, .format e)
        continue
    log := log ++ [.proposals i proposed]
    let prog ← match withProposals (accepted ++ proposed) with
      | .ok prog => pure prog
      | .error e =>
        log := log ++ [.rejected (.format e)]
        previous := some (answer, .format e)
        continue
    let withContract := proposed.filterMap fun (f, p) => p.contract.map fun _ => f
    match ← checkContracts lean read (changes plain) items prog (proposed.map (·.1)) withContract with
    | .error why =>
      log := log ++ [.rejected why]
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
        whys := whys ++ drop.map fun (f, g) => (f, .reliesOn g)
      for (f, why) in whys do
        log := log ++ [.rejectedFn f why]
      if !kept.isEmpty then
        log := log ++ [.acceptedFns kept]
      accepted := accepted ++ proposed.filter fun (f, _) => kept.contains f
      previous := some (answer, .functions whys errors)
  let done := accepted.map (·.1)
  let missing := (need.filter fun f => !done.contains f).map (·.name)
  let missingInv := (needInv.filter fun f => !done.contains f).map (·.name)
  let errors : Option (Failure Error Change) := previous.map fun (_, why) =>
    if why.isEmpty then .noneAccepted (missing ++ missingInv) else .rejected why
  if accepted.isEmpty then
    return { log := log ++ [.noneAccepted (all.map (·.name))],
             program := none, errors, complete := false }
  let prog := (withProposals accepted).toOption.getD src
  -- the summary
  let proved := (need.filter done.contains).map (·.name)
  let provedInv := (needInv.filter done.contains).map (·.name)
  let some (src', items') := (← read prog).toOption
    | return { log, program := some prog, errors := some (.rejected (.unreadable none)),
               complete := false }
  let empty := ((functions src').zip (functionItems src')).filterMap fun (g, it) =>
    if proved.contains g && saysNothing it then some g else none
  let summary : List Summary :=
    (if need.isEmpty then [] else [.contracts need.length proved]) ++
    (if needInv.isEmpty then [] else [.invariants needInv.length provedInv]) ++
    (if empty.isEmpty then [] else [.saysNothing empty]) ++
    (if missing.isEmpty then [] else [.noContract missing]) ++
    (if missingInv.isEmpty then [] else [.noInvariants missingInv])
  -- Lean checks the whole program
  match Prove.file items' with
  | .error e =>
    return { log := log ++ [.summary summary], program := some prog,
             errors := some (.rejected (.prove e)), complete := false }
  | .ok out =>
    match ← lean out.text with
    | none =>
      return { log := log ++ [.summary (summary ++ [.proved])], program := some prog,
               errors, complete := missing.isEmpty && missingInv.isEmpty }
    | some errs =>
      let thms := ProveOracle.withErrors out errs
      return { log := log ++ [.summary (summary ++ [.notProved thms])],
               program := some prog, errors := some (.lean errs), complete := false }

end Diva.ContractOracle
