import Diva.Oracle.ContractOracle

/-!
# LLM code from contracts for `diva synth` (untrusted)

The user writes a stub `let f x = assert false` with a contract. An LLM writes the body.

- `stubs`: the stubs of a program. Each must have a contract.
- `consult`: puts each body in place of `assert false` (`bodyEdits`), and checks the
  result with Lean.
- `changes`: rejects an answer that changes anything else.

Untrusted: Lean proves the body meets the user's contract.
-/

namespace Diva.SynthOracle

open ContractOracle

/-- Why an answer isn't in the format, or doesn't fit the program. -/
inductive Error where
  | answer (e : Answer.Error)
  /-- The answer gives a body for `f`, which isn't one of the functions `what`. -/
  | notAsked (f : String) (what : Asked)
  deriving BEq

/-- The text of `e`. -/
def Error.msg : Error → String
  | .answer e => e.msg
  | .notAsked f what => s!"`{f}` isn't one of {what.text}"

instance : HasMsg Error := ⟨Error.msg⟩

/-- What an answer changes, outside what it may write. -/
inductive Change where
  /-- It changes the program outside the stubs, or a contract, or it leaves a stub. -/
  | outsideStubs
  deriving BEq

/-- The text of `c`. -/
def Change.msg : Change → String
  | .outsideStubs => "it changes the program outside the stubs, or a contract, or it leaves a stub"

instance : HasMsg Change := ⟨Change.msg⟩

/-- `e` is `assert false`, after the parameters of a function. -/
def isStubBody : Expr α → Bool
  | .lam _ b => isStubBody b
  | .assert (.bool false) => true
  | _ => false

/-- `b` is a stub: a function whose body is `assert false`, such as `let f x y = assert false`
    or `let rec f x = assert false`. -/
def isStub : Binding α → Bool
  | .val _ e@(.lam ..) | .recFn _ _ e | .recAnd _ _ e => isStubBody e
  | _ => false

/-- The stubs of `items`, with their contracts (`none` if a stub has none). -/
def stubs (items : List (Item α S)) : List (α × Option S) :=
  items.filterMap fun
    | .decl b sp _ => if isStub b then some (b.name, sp) else none
    | .expr _ _ => none

/-- The positions of the body of the function `e`, after its parameters. `l` are the
    positions of `e`. -/
def bodyLoc : Expr α → Loc → Loc
  | .lam _ b, l => bodyLoc b (l.kid 0)
  | _, l => l

/-- `bs` maps function names to new bodies. The edits replace `assert false` by the new
    body in each of these functions. Error if a function of `bs` isn't a stub. -/
def bodyEdits (src : String) (items : List (Src.Item × Loc)) (bs : List (String × String)) :
    Except Error (List Splice.Edit) :=
  bs.mapM fun (f, text) =>
    match items.find? fun (i, _) => (stubs [i]).map (·.1) == [f] with
    | some (.decl (.val _ e) _ _, l) | some (.decl (.recFn _ _ e) _ _, l)
    | some (.decl (.recAnd _ _ e) _ _, l) =>
      pure (Splice.replace src (bodyLoc e l).span text)
    | _ => throw (.notAsked f .stub)

/-- The answer `l` is right for the item `u` of the user: `l` is `u`, or, if `u` is a
    stub, `l` is a function of the same name and contract that isn't a stub. The positions
    of the loops without invariant don't count (`unplaced`). -/
def fits (u l : Src.Item) : Bool :=
  match u, l with
  | .decl b sp _, .decl b' sp' _ =>
    if isStub b then b'.name == b.name && sp' == sp && !isStub b' else unplaced u == unplaced l
  | _, _ => unplaced u == unplaced l

/-- Why `ls` is rejected before Lean runs: an item doesn't fit the user's item in `us`
    (`fits`). This can still happen: a body can add code after its function. -/
def changes (us ls : List Src.Item) : Option Change :=
  if us.length == ls.length && (us.zip ls).all fun (u, l) => fits u l then none
  else some .outsideStubs

/-- The body of a stub in the language `l`. -/
def stubBody : Lang → String
  | .c => "{ assert(0); }"
  | .rust => "todo!()"
  | .go => "{ panic(\"todo\") }"
  | _ => "assert false"

/-- An example body of `f x` in the language `l`. -/
def bodyExample : Lang → String
  | .c => "{ if (x < 0) return -x; return x; }"
  | .rust => "if x < 0 { -x } else { x }"
  | .go => "{ if x < 0 { return -x }; return x }"
  | _ => "if x < 0 then 0 - x else x"

/-- The question about `src`, in the language `l`. `fs`: its stubs. `previous`: the
    previous answer, and why it was rejected. -/
def prompt (l : Lang) (src : SourceMap) (fs : List String)
    (previous : Option (String × Reject Error Change)) :
    String :=
  -- in DIVA's language, the grammar says which rules `prove` supports
  let rules := match l with
    | .diva => "The code can use only the rules marked `prove` in the grammar above. "
    | _ => ""
  s!"{intro l}

In this program, these functions have no code yet: their body is `{stubBody l}`.
{", ".intercalate (fs.map (s!"`{·}`"))}. Write their code, so that each one meets its contract.

{src.markdown}
{ContractOracle.prompt.rejected (previous.map fun (answer, why) => (answer, why.msg))}
{rules}DIVA puts the body of each function in place of `{stubBody l}`.

Answer with JSON only, in this format, with the new body of each function:

  {example_ "bodies" [("f", bodyExample l)]}"

/-- Ask `oracle` for the bodies of the stubs of `src`, until Lean accepts them. `src` is
    in the language `l`. `located` are the items of `src` in the source, with their
    positions. `read` is as in `ContractOracle.consultWith`. -/
def consult [Monad m] (l : Lang) (oracle : String → m String)
    (lean : String → m (Option String))
    (read : SourceMap → m (Except ReadError (List Src.Item × List Item)))
    (src : SourceMap) (located : List (Src.Item × Loc)) (rounds : Nat) :
    m (ContractOracle.Outcome Error Change) :=
  let plain := located.map (·.1)
  let edit (answer : String) := do
    let bs ← (Answer.texts "bodies" answer).mapError .answer
    return (bs, Splice.applyTo src (← bodyEdits src.text located bs))
  -- only the proofs of the functions written by the oracle matter: the functions that are
  -- stubs in `src`, at the same place in the program that the oracle answers
  let isStubAt := plain.map fun i => !(stubs [i]).isEmpty
  let written (items : List Item) : List Var := (items.zip isStubAt).filterMap fun
    | (.decl b _ _, true) => some b.name
    | _ => none
  consultWith oracle lean read (prompt l src ((stubs plain).map (·.1))) edit (changes plain)
    rounds (blocks := fun items t => match t with
      | .body f => (written items).contains f
      | _ => false)

end Diva.SynthOracle
