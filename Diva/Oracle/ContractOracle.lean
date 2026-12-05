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
- `consult` asks for the contracts, adds them to the source (`contractEdits`), and
  checks the result with Lean. It asks again, at most `rounds` times.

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
    contract. `scratch`: no function has one yet. `previous`: the previous answer, and
    why it was rejected. -/
def prompt (l : Lang) (src : SourceMap) (need : List String) (scratch : Bool)
    (previous : Option (String × String)) : String :=
  let need := ", ".intercalate (need.map (s!"`{·}`"))
  let task := if scratch then
      s!"This program has no contract. Write a contract for each function: {need}. Each
contract says what the function computes, as precisely as you can."
    else
      s!"To prove the contracts of this program, DIVA needs a contract for each function
that they call. These functions have none: {need}."
  s!"{intro l}

{task}

{src.markdown}
{rejected previous}
Write a contract for each of these functions, so that every contract can be proved.
DIVA puts each contract {place l} its function.

Answer with JSON only, in this format, with the contract of each function:

  {example_ "contracts" [("f", contractExample l)]}"
where
  /-- The previous answer, and why it was rejected, if there is one. -/
  rejected : Option (String × String) → String
    | none => ""
    | some (answer, reason) => s!"
Your previous answer was rejected:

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
  (ProveOracle.withErrors o errors).map fun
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
    | 0, _, previous, log => return ⟨log, none, (previous.map (·.2)).getD ""⟩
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
              | none => return ⟨log ++ ["accepted"], some prog, ""⟩
              | some errors =>
                let thms := ProveOracle.withErrors out errors
                if !thms.isEmpty && !thms.any (blocks items') then
                  return ⟨log ++ ["accepted"], some prog, ""⟩
                -- what Lean can't prove, then Lean's errors
                let what := unproved out errors
                let why := "\n".intercalate (what ++ ["Lean's errors:", errors])
                reject why ("\n".intercalate ("rejected by Lean" :: what.map ("  " ++ ·)))

/-- Ask `oracle` for the missing contracts of `src` (`toSpecify`), until Lean accepts
    them. `src` is in the language `l`. `located` are the items of `src` in the source,
    with their positions, and `items` the items after the frontend. `read` is as in
    `consultWith`. -/
def consult [Monad m] (l : Lang) (oracle : String → m String)
    (lean : String → m (Option String))
    (read : SourceMap → m (Except String (List Src.Item × List Item)))
    (src : SourceMap) (located : List (Src.Item × Loc)) (items : List Item) (rounds : Nat) :
    m Outcome :=
  let plain := located.map (·.1)
  let edit (answer : String) := do
    let cs ← Answer.texts "contracts" answer
    return (cs, Splice.applyTo src (← contractEdits l src.text located cs))
  consultWith oracle lean read
    (prompt l src ((toSpecify items).map (·.name)) (noContract items)) edit
    (changes plain) rounds

end Diva.ContractOracle
