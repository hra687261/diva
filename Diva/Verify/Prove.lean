import Diva.Frontend.Parser
import Diva.Verify.Cert
import Diva.Cli.Inline
import Diva.Cli.TypeHints

/-!
# Contract files (untrusted)

`diva prove` writes a Lean file. For each top-level function `f` with a contract,
the file has:
- `f_fn`: the function, with its contract, as a `RecFun`;
- `f_body`: the proof obligation of `f` (`RecFun.BodyOk`), proved by `simp` and
  `split_omega`. If that proof fails, the user writes one by hand in the file;
- `f_correct`: `f` meets its contract (`RecFun.Meets`), from the proof obligations.

For the `i`-th top-level expression `;; e` after these functions, the file has:
- `topi_wp`: the proof obligation of `e`, `wp` with the postcondition `True`. Each call
  in `e` must get arguments that satisfy `requires`;
- `topi_safe`: `e` runs without error (`Holds.of_wp`).

The parameters and the result of a function with a contract are integers, booleans or
lists: their kind comes from how the contract uses them (`kindOf`). A function
without a contract that a function with a contract calls gets the empty contract: no
`requires` and no `ensures`. Its proof says that it doesn't fail. The other functions
without a contract are written as values (`f_val`), because the functions defined
after them can call them.

The contracts also say what the types say (`typedSpec`): with the types that the
frontend gives (`ItemInfo`), each parameter of type `int` of C is in the range of `int`
in `requires`, and so is the result in `ensures`. The same goes for the parameters of
the loops. A caller can prove these `requires`: each value of type `int` comes from a
literal, a parameter, a call or an operation that checks for overflow.

A loop of C is a function `%loop` defined by `let rec` inside its function. If there is a
loop, the file starts with `loopContracts`, the contracts of the loops, by name
(`loopSpec`). A loop without a `loop invariant` gets the invariant `True`, with the
types of its parameters. The proof obligations `f_body` then use `loopContracts` instead
of `.none`.
A function without a contract whose loops have invariants gets the empty contract, so
that its loops are proved. A top-level expression whose loops have invariants (the body
of `main` in C) gets `topi_wp` even if no function has a contract.

Nothing here is trusted. Reading `f_fn` and the theorem `f_correct` in the file is
enough to know what is proved.
-/

namespace Diva.Prove

/-- `op` as a Lean operator on `Int`, or a Lean relation. -/
def binOp : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .eq => "=" | .ne => "≠" | .lt => "<" | .le => "≤" | .gt => ">" | .ge => "≥"

/-- The name `x` as a Lean name. A local of C may be named `x%2` (`C.fresh`): it is
    written `«x%2»`. -/
def leanName (x : String) : String :=
  if x.all fun c => c.isAlphanum || c == '_' || c == '\'' then x else "«" ++ x ++ "»"

/-- The Lean predicate (`Wp.lean`) that says that an integer is in the type `t`:
    `isSInt32`, `isUInt8`, ... for 8, 16, 32 and 64 bits, else `isSInt n` or `isUInt n`. -/
def intPred (t : IntType) : String :=
  let name := if t.signed then "isSInt" else "isUInt"
  match t.bits with
  | 8 | 16 | 32 | 64 => s!"{name}{t.bits}"
  | n => s!"({name} {n})"

mutual

/-- `t` as a Lean `Int`. `kinds` gives the kind of each name. -/
partial def intTerm (kinds : String → Kind) : Term → String
  | .int n => Cert.int n
  | .var x => leanName x
  | .length a => s!"(Diva.Value.length {intTerm kinds a})"
  | .binop op a b =>
    if op.isCmp then propTerm kinds (.binop op a b)
    else s!"({intTerm kinds a} {binOp op} {intTerm kinds b})"
  | t => propTerm kinds t

/-- `t` as a Lean `Prop`: a boolean `b` is `b = true`, and `=` on booleans is `↔`. -/
partial def propTerm (kinds : String → Kind) : Term → String
  | .bool b => if b then "True" else "False"
  | .var x => s!"({leanName x} = true)"
  | .and a b => s!"({propTerm kinds a} ∧ {propTerm kinds b})"
  | .or a b => s!"({propTerm kinds a} ∨ {propTerm kinds b})"
  | .not a => s!"(¬ {propTerm kinds a})"
  | .binop op a b =>
    let bools := match a.kind? <|> b.kind?, a, b with
      | some k, _, _ => k == .bool
      | none, .var x, _ => kinds x == .bool
      | none, _, _ => false
    if bools && op == .eq then s!"({propTerm kinds a} ↔ {propTerm kinds b})"
    else if bools && op == .ne then s!"(¬ ({propTerm kinds a} ↔ {propTerm kinds b}))"
    else s!"({intTerm kinds a} {binOp op} {intTerm kinds b})"
  | .inRange t a => s!"({intPred t} {intTerm kinds a})"
  | t => intTerm kinds t

end

/-- The clauses `ts` joined by `∧`, or `True` if there are none. -/
def conj (kinds : String → Kind) (ts : List Term) : String :=
  match ts with
  | [] => "True"
  | _ => " ∧ ".intercalate (ts.map (propTerm kinds))

/-- `i` with subscript digits: `12` gives `₁₂`. -/
def subscript (i : Nat) : String :=
  String.map (fun c => Char.ofNat (c.toNat - '0'.toNat + '₀'.toNat)) (toString i)

/-- The names `arg₀`, `arg₁`, ... of the arguments, one for each name of `xs`.
    (We use subcrtipts because to avoid name clashes) -/
def argNames (xs : List String) : List String :=
  (List.range xs.length).map (s!"arg{subscript ·}")

/-- The body `e` of a function gives `()` at each of its ends, as a `void` function of C. -/
def givesUnit : Expr → Bool
  | .unit | .assign .. => true
  | .letin _ _ b | .letrec _ _ _ b => givesUnit b
  | .ite _ t e => givesUnit t && givesUnit e
  | .matchList _ n _ _ c => givesUnit n && givesUnit c
  | _ => false

/-- The contract `sp` as a Lean term of type `FunSpec`. `xs` are the names of the
    parameters in `sp`. Every name of `sp` must be one of `xs`, or the result in
    `ensures`. The arguments and the result are `arg₀`, `arg₁`, ... and `res₀`: a name
    of the program can't be one of them, because the parser doesn't accept `₀`.
    `unitResult` says that the function gives `()` (`givesUnit`). -/
def funSpec (f : String) (xs : List String) (sp : Spec) (unitResult : Bool := false) :
    Except String String := do
  if xs.eraseDups.length != xs.length then
    throw s!"the contract of `{f}` uses the same name for two parameters"
  if xs.contains sp.result then
    throw s!"the contract of `{f}` uses `{sp.result}` for a parameter and for the result"
  let params := ", ".intercalate (xs.map (s!"`{·}`"))
  for t in sp.requires do
    for y in t.vars do
      if !xs.contains y then
        throw s!"the contract of `{f}` uses `{y}` in `requires`, which isn't a parameter ({params})"
  for t in sp.ensures do
    for y in t.vars do
      if !xs.contains y && y != sp.result then
        throw s!"the contract of `{f}` uses `{y}`, which isn't a parameter ({params}) or the result `{sp.result}`"
  let args := argNames xs
  let pattern := "[" ++ ", ".intercalate args ++ "]"
  -- the kind of each name: an `Int`, a `Bool`, or a list, which is the `Value` itself
  let kinds := kindOf (sp.requires ++ sp.ensures)
  let binder (x : String) : String := match kinds x with
    | .int => s!"({x} : Int)" | .bool => s!"({x} : Bool)" | .list => s!"({x} : Diva.Value)"
  let isValue (a x : String) : String := match kinds x with
    | .int => s!"{a} = .int {x}" | .bool => s!"{a} = .bool {x}"
    | .list => s!"{a} = {x} ∧ {x}.isProperList = true"
  let isArg := " ∧ ".intercalate ((args.zip xs).map fun (a, x) => isValue a x)
  let names := " ".intercalate (xs.map binder)
  -- a function that gives `()` (a `void` function of C), and whose `ensures` don't name the
  -- result: the post says nothing about it. Otherwise the result has the kind of its name.
  let post := if !unitResult || (sp.ensures.flatMap Term.vars).contains sp.result then
      s!"| {pattern}, res₀ => ∃ {names} {binder sp.result}, {isArg} ∧ {isValue "res₀" sp.result} ∧
        {conj kinds sp.ensures}"
    else
      let body := " ∧ ".intercalate ([isArg, conj kinds sp.ensures].filter (!·.isEmpty))
      if names.isEmpty then s!"| {pattern}, _ => {body}"
      else s!"| {pattern}, _ => ∃ {names}, {body}"
  return s!"\{
    pre := fun
      | {pattern} => ∃ {names}, {isArg} ∧ {conj kinds sp.requires}
      | _ => False
    post := fun
      {post}
      | _, _ => False }"

/-- The terms that say that the value of `x` has the type `ty`: `x` is in the machine
    integer type, such as `int` of C, or between `lo` and `hi` for the integers from `lo`
    to `hi`. None for the other types. -/
def typeTerms (x : String) : Ty → List Term
  | .machine t => [.inRange t (.var x)]
  | .range lo hi => [.binop .le (.int lo) (.var x), .binop .le (.var x) (.int hi)]
  | _ => []

/-- The contract `sp` of a function whose parameters are `xs`, with what their types say:
    the `requires` also say that each parameter has its type in `params`, and the
    `ensures` that the result has the type `result`. Every value of a C `int` is in the
    range of `int`, so a caller can prove these `requires`. -/
def typedSpec (sp : Spec) (xs : List String) (params : List Ty) (result : Option Ty) : Spec :=
  let paramTerms := (xs.zip params).flatMap fun (x, ty) => typeTerms x ty
  let resultTerms := match result with
    | some ty => typeTerms sp.result ty
    | none => []
  { sp with requires := paramTerms ++ sp.requires, ensures := resultTerms ++ sp.ensures }

/-- The contract of a loop of C, as a Lean term of type `Env → FunSpec`. The C frontend
    makes the loop a function `%loop` defined by `let rec`, whose parameters `lps` are the
    locals that the loop changes. The loop is in a function with the contract `sp`. `ρ`
    is the environment where `%loop` is defined: it gives the other names.
    - `pre`: the invariants `inv`, and the `requires` of `sp` that don't name a local
      that the loop changes.
    - `post`: the `ensures` of `sp`. The code after the loop is in the body of `%loop`,
      so the result of `%loop` is the result of the function.

    `unitResult` says that the function gives `()` (`givesUnit`). -/
def loopSpec (lps : List String) (sp : Spec) (inv : List Term) (unitResult : Bool) : String :=
  let kinds := kindOf (sp.requires ++ sp.ensures ++ inv)
  let requires := sp.requires.filter fun t => !t.vars.any lps.contains
  let binder (x : String) : String := match kinds x with
    | .int => s!"({leanName x} : Int)" | .bool => s!"({leanName x} : Bool)"
    | .list => s!"({leanName x} : Diva.Value)"
  -- `a` is the value of the name `x`
  let isValue (a x : String) : String := match kinds x with
    | .int => s!"{a} = .int {leanName x}" | .bool => s!"{a} = .bool {leanName x}"
    | .list => s!"{a} = {leanName x} ∧ {leanName x}.isProperList = true"
  -- the value of the name `x` in `ρ`
  let inEnv (x : String) : String := match kinds x with
    | .int => s!"ρ.lookup {Cert.str x} = some (.int {leanName x})"
    | .bool => s!"ρ.lookup {Cert.str x} = some (.bool {leanName x})"
    | .list => s!"ρ.lookup {Cert.str x} = some {leanName x} ∧ {leanName x}.isProperList = true"
  -- `∃ xs, parts`, without `∃` if there is no name
  let exists_ (xs parts : List String) : String :=
    let body := " ∧ ".intercalate parts
    if xs.isEmpty then body else s!"∃ {" ".intercalate (xs.map binder)}, {body}"
  -- `pre`: a loop that changes no local has the parameter `_`, and gets `()`
  let args := argNames lps
  let isArg := (args.zip lps).map fun (a, x) => if x == "_" then s!"{a} = .unit" else isValue a x
  let outerPre := ((requires ++ inv).flatMap Term.vars).eraseDups.filter (!lps.contains ·)
  let pre := exists_ (lps.filter (· != "_") ++ outerPre)
    (isArg ++ outerPre.map inEnv ++ [conj kinds (requires ++ inv)])
  -- `post`: as in `funSpec`, the result is named only if `ensures` names it
  let named := !unitResult || (sp.ensures.flatMap Term.vars).contains sp.result
  let outerPost := (sp.ensures.flatMap Term.vars).eraseDups.filter (· != sp.result)
  let post := if named then
      s!"fun _ res₀ => {exists_ (outerPost ++ [sp.result])
        (outerPost.map inEnv ++ [isValue "res₀" sp.result, conj kinds sp.ensures])}"
    else s!"fun _ _ => {exists_ outerPost (outerPost.map inEnv ++ [conj kinds sp.ensures])}"
  -- `ρ` is named only if it is read
  let env := if outerPre.isEmpty && outerPost.isEmpty then "_" else "ρ"
  s!"fun {env} => \{
      pre := fun
        | [{", ".intercalate args}] => {pre}
        | _ => False
      post := {post} }"

/-- The loops of C in `e`: each function `%loop` defined by `let rec`, with its first
    parameter and its body. -/
partial def cLoops : Expr → List (String × String × Expr)
  | .letrec g x b r =>
    (if g.startsWith "%loop" then [(g, x, b)] else []) ++ cLoops b ++ cLoops r
  | e => e.kids.flatMap cLoops

/-- The Lean definition `loopContracts` of the contracts of the loops of `items`, by the
    name of their function `%loop` (`loopSpec`), or `none` if there is no loop. A loop
    without a `loop invariant` gets the invariant `True`. A loop in a function without a
    contract, or in a top-level expression, uses the empty contract: no `requires` and no
    `ensures`. `name` is the name of the Lean definition. -/
def loopContractsDef (items : List Item) (name : String := "loopContracts") : Option String :=
  let loops := items.flatMap fun i =>
    -- the code of the item, its contract, and its body after its parameters
    let (e, sp, xs, inner) : Expr × Spec × List String × Expr := match i with
      | .decl (.val _ e) sp _ => (e, sp.getD {}, (splitLams e).1, (splitLams e).2)
      | .decl (.recFn _ x body) sp _ =>
        (body, sp.getD {}, x :: (splitLams body).1, (splitLams body).2)
      | .expr e _ => (e, {}, [], e)
    -- the contract, with the types of the parameters and of the result
    let sp := typedSpec sp xs i.info.params i.info.result
    (cLoops e).map fun (ln, x, lb) =>
      let lps := x :: (splitLams lb).1
      -- the invariant, and the types of the parameters of the loop
      let tys := (i.info.loops.lookup ln).getD []
      let inv := (lps.zip tys).flatMap (fun (y, ty) => typeTerms y ty) ++
        (i.invariants.lookup ln).getD []
      s!"  | {Cert.str ln} => some <| {loopSpec lps sp inv (givesUnit inner)}\n"
  if loops.isEmpty then none
  else some s!"/-- The contracts of the loops, by the name of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def {name} : Contracts := fun
{String.join loops}  | _ => none
"

/-- A theorem `thm` of `clauseChecks`, about the function `fn`. -/
structure Check where
  thm : String
  fn : String
  /-- The `ensures` checked, and its span if known. `none`: the body with no `ensures`. -/
  clause : Option (Term × Option Span)

/-- What `prove` knows while it goes through the top-level items. -/
structure State where
  /-- The text of the file so far. -/
  out : Array String := #[]
  /-- The names defined so far, innermost first, with their value as a Lean term.
      `none` if the value isn't known (it isn't a function). -/
  env : List (String × Option String) := []
  /-- The Lean names of the functions with a contract so far, innermost first. -/
  fns : List String := []
  /-- The Lean defs so far (`f_fn` and `f_val`), for `simp`. -/
  defs : List String := []
  /-- The Lean names used so far for functions. -/
  used : List String := []
  /-- How many top-level expressions `;; e` there were so far. -/
  exprs : Nat := 0
  /-- The contracts of the loops, as a Lean term of type `Contracts`:
      `loopContracts` (`loopContractsDef`), or `.none` if there is no loop. -/
  contracts : String := ".none"
  /-- The Lean defs for `simp`, to unfold the contracts of the loops. -/
  loopSimps : List String := []
  /-- The theorems of `clauseChecks` so far. -/
  checks : Array Check := #[]

/-- A Lean name for the function `f` that isn't used yet: `f`, `f'`, `f''`, ... -/
partial def fresh (used : List String) (f : String) : String :=
  if used.contains f then fresh used (f ++ "'") else f

/-- The environment `env` as a Lean term, or the first name whose value isn't known. -/
def envTerm (env : List (String × Option String)) : Except String String := do
  let entries ← env.mapM fun (y, v) => match v with
    | some v => pure s!"({Cert.str y}, {v})"
    | none => throw y
  return "[" ++ ", ".intercalate entries ++ "]"

/-- The proof of `Verified S Γ` for the functions `Γ` (their Lean names, innermost
    first), from their proof obligations `f_body`. -/
def verified : List String → String
  | [] => "trivial"
  | g :: Γ => s!"⟨{verified Γ}, {g}_body⟩"

/-- The Lean list of the functions `Γ` (their Lean names, innermost first). -/
def gamma (Γ : List String) : String :=
  "[" ++ ", ".intercalate (Γ.map (· ++ "_fn")) ++ "]"

/-- The lemmas of `simp` in the proofs: `defs`, the defs of `wp`, and `loopSimps`. -/
def simpsOf (defs loopSimps : List String) : String :=
  ", ".intercalate (defs ++
    ["wp", "BinOp.denote", "Value.isBool", "Value.isList", "Value.length", "Value.lengthNat",
     "Value.isProperList", "List.lookup", "callEnv", "RecFun.clos", "allocV", "getV", "setV",
     "lenV", "derefV", "assignV"] ++ loopSimps)

/-- The proof of a proof obligation that `diva prove` writes: `simp` with the defs `simps`,
    then `omega`. `xs` are the names of the parameters in the contract. `loops` says that
    the function has loops (`split_subst_omega`). -/
def defaultProof (xs : List String) (simps : String) (kinds : String → Kind := fun _ => .int)
    (loops : Bool := false) :
    String :=
  let (vs, hs) := match xs with
    | [_] => (["va"], ["hva"])
    | _ => ((argNames xs).map fun (a : String) => a.replace "arg" "va",
      (argNames xs).map fun (a : String) => a.replace "arg" "hva")
  -- a boolean or a list parameter: one case for each of its values
  -- (after `subst`, a list has the name of the argument: `va`)
  let cases := (xs.zip vs).filterMap fun (x, v) => match kinds x with
    | .int => none
    | .bool => some s!"\n  cases {x}"
    | .list => some s!"\n  cases {v}"
  -- `simp` also simplifies `hpre`, so that `omega` sees the bounds of the types, such as
  -- `isSInt32 a`. With cases, each case also puts a value in `hpre`.
  let simp := if cases.isEmpty then s!"simp [{simps}] at hpre ⊢"
    else s!"all_goals simp [{simps}] at *"
  -- a list parameter: the goals are about its tail too (`split_lists`)
  let last := if xs.any (kinds · == .list) then "split_lists"
    else if loops then "split_subst_omega" else "split_omega"
  s!"  intro {" ".intercalate vs} μ ⟨{", ".intercalate (xs ++ hs)}, hpre⟩
  subst {" ".intercalate hs}{String.join cases}
  {simp}
  all_goals {last}"

/-- The text for the function `f` with the contract `sp`: `f_fn`, `f_body` and
    `f_correct`. `n` is its Lean name. `empty` says that `f` has no contract in the
    program, and `sp` is the empty contract. `inferred` says that the analysis
    inferred `sp`. `x` is its first parameter, and `body` is what
    comes after it. `proofs` gives the proofs of some proof obligations (`f_body`), as
    tactics. The others get `defaultProof`. `loops` says that `f` has loops. Without
    `theorems`, only `f_fn`. -/
def withContract (proofs : List (String × String)) (st : State) (n f : String)
    (s : Option String) (x : String) (body : Expr) (env : String) (sp : Spec)
    (empty : Bool := false) (inferred : Bool := false) (loops : Bool := false)
    (info : ItemInfo := {}) (theorems : Bool := true) : Except String String := do
  if let some g := sp.name then
    if g != f then throw s!"the contract after `{f}` is about `{g}`"
  let (rest, inner) := splitLams body
  let code := x :: rest
  -- the names of the parameters in the contract: the ones of its header, if it has one
  let xs := if sp.params.isEmpty then code else sp.params
  if xs.length != code.length then
    throw s!"the contract of `{f}` has {xs.length} parameters, but `{f}` has {code.length}"
  -- the contract, with the types of the parameters and of the result
  let sp := typedSpec sp xs info.params info.result
  let spec ← funSpec f xs sp (unitResult := givesUnit inner)
  let simps := simpsOf ((n ++ "_fn") :: st.defs) st.loopSimps
  let kw := if s.isSome then "let rec" else "let"
  let proof := (proofs.lookup (n ++ "_body")).getD
    (defaultProof xs simps (kindOf (sp.requires ++ sp.ensures)) loops)
  let restField := if rest.isEmpty then ""
    else s!"\n  rest := [{", ".intercalate (rest.map Cert.str)}]"
  let what :=
    if empty then s!"without a contract: it gets the empty contract. Its proof
    says that `{f}` doesn't fail on integers"
    else if inferred then "with the contract that the analysis infers (`diva hints`)"
    else "with its contract"
  let fnDef := s!"/-- `{kw} {f} {" ".intercalate code} = ...`, {what}. -/
def {n}_fn : RecFun where
  name := {Cert.str f}
  f := {match s with | some s => s!"some {Cert.str s}" | none => "none"}
  x := {Cert.str x}{restField}
  body := {Cert.expr inner}
  ρ := {env}
  spec := {spec}
"
  if !theorems then return fnDef
  return fnDef ++ s!"
/-- The proof obligation of `{f}`. If the proof fails, write one by hand. -/
theorem {n}_body : {n}_fn.BodyOk {st.contracts} {gamma st.fns} := by
{proof}

/-- `{f}` meets its contract: every call of `{f}` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem {n}_correct : {n}_fn.Meets :=
  RecFun.meets_of_verified (S := {st.contracts}) (Γ := {gamma st.fns}) ⟨{verified st.fns}, {n}_body⟩
"

/-- When Lean can't prove `{n}_body`: theorems that check the contract `sp` of `f` part by
    part, with `RecFun.BodyOkPost`. `{n}_safe` checks the body with no `ensures`, and
    `{n}_ensures{i}` with only the `i`-th `ensures`. -/
def clauseChecks (st : State) (n f : String) (s : Option String) (x : String) (body : Expr)
    (sp : Spec) (info : ItemInfo) : Except String (String × List Check) := do
  let (rest, inner) := splitLams body
  let xs := if sp.params.isEmpty then x :: rest else sp.params
  let typed := typedSpec sp xs info.params info.result
  -- the types of the result come first in `ensures`, and have no span
  let nTypes := typed.ensures.length - sp.ensures.length
  let clauses := typed.ensures.zipIdx.map fun (t, i) =>
    (t, if i < nTypes then none else sp.ensuresSpans[i - nTypes]?)
  let b : Binding := if s.isSome then .recFn f x body else .val f (.lam x body)
  let kinds := kindOf (typed.requires ++ typed.ensures)
  let parts := (none, "safe") :: clauses.zipIdx.map fun (c, i) => (some c, s!"ensures{i + 1}")
  let mut texts : Array String := #[]
  let mut checks : Array Check := #[]
  for (c, suffix) in parts do
    let thm := s!"{n}_{suffix}"
    let sp' := { sp with ensures := (c.map (·.1)).toList }
    let spec ← funSpec f xs (typedSpec sp' xs info.params none) (unitResult := givesUnit inner)
    -- the loops of `f` check its `ensures`, so they get contracts with only `sp'.ensures`
    let loops := loopContractsDef [.decl b (some sp') { info with result := none }] (thm ++ "_loops")
    let (contracts, loopSimps) := match loops with
      | some _ => (thm ++ "_loops", [thm ++ "_loops", "wpFun", "Expr.isLam", "splitLams"])
      | none => (st.contracts, st.loopSimps)
    texts := texts ++ loops.toArray
    texts := texts.push s!"theorem {thm} : {n}_fn.BodyOkPost {contracts} {gamma st.fns} ({spec} : FunSpec).post := by
{defaultProof xs (simpsOf ((n ++ "_fn") :: st.defs) loopSimps) kinds loops.isSome}
"
    checks := checks.push { thm, fn := f, clause := c }
  return ("\n".intercalate texts.toList, checks.toList)

/-- The text for the top-level expression `e`, the `i`-th one: `topi_wp` and
    `topi_safe`. `e` runs in the environment `env`, and can call the functions with a
    contract defined so far. `loops` says that `e` has loops. -/
def topExpr (st : State) (i : Nat) (e : Expr) (env : String) (loops : Bool) : String :=
  let simps := simpsOf st.defs st.loopSimps
  s!"/-- The proof obligation of the top-level expression `{ppExpr e}`. Each call in it must
    get arguments that satisfy `requires`. If the proof fails, write one by hand. -/
theorem top{i}_wp (μ : Store) :
    wp {st.contracts} {gamma st.fns} {Cert.expr e} (fun _ _ => True) {env} μ := by
  simp [{simps}]
  all_goals {if loops then "split_subst_omega" else "split_omega"}

/-- The top-level expression `{ppExpr e}` runs without error. -/
theorem top{i}_safe (μ : Store) : Holds {Cert.expr e} (fun _ _ => True) {env} μ :=
  Holds.of_wp (S := {st.contracts}) (Γ := {gamma st.fns}) {verified st.fns} (top{i}_wp μ)
"

/-- The free names of the top-level declaration `b`. In `let rec f x = e`, `f` and `x`
    are bound in `e`. -/
def declFreeNames : Binding → List String
  | .val _ e => freeNames [] e
  | .recFn f x e => freeNames [f, x] e

/-- The functions of `items` without a contract that are called by a function with a
    contract or with loop invariants, or by a function of this list. -/
def calledWithoutContract (items : List Item) : List String :=
  let decls := items.filterMap fun
    | .decl b sp info => some (b, sp.isSome || !info.invariants.isEmpty)
    | .expr _ _ => none
  -- `called`: the functions found so far. Each step adds the ones that they call.
  let step (called : List String) : List String :=
    called ++ (decls.flatMap fun (b, has) =>
      if has || called.contains b.name then
        (declFreeNames b).filter fun y =>
          !called.contains y && decls.any fun (c, hasC) => c.name == y && !hasC
      else []).eraseDups
  (decls.foldl (fun called _ => step called) []).eraseDups

/-- `st` with `text`, and with the `clauseChecks` of `f` if `diagnose` has `n`. -/
def withChecks (diagnose : List String) (st : State) (n f : String) (s : Option String)
    (x : String) (body : Expr) (sp : Spec) (info : ItemInfo) (text : String) :
    Except String State := do
  let st' := { st with out := st.out.push text }
  if !diagnose.contains n then return st'
  let (checksText, cs) ← clauseChecks st n f s x body sp info
  return { st' with out := st'.out.push checksText, checks := st'.checks ++ cs.toArray }

/-- `prove` on one top-level item. `called` are the functions without a contract that
    a function with a contract calls. `file` computes them with `calledWithoutContract`.
    Each one gets the empty contract: integer parameters and result, with no
    `requires` and no `ensures`. So does a function without a contract that has loop
    invariants. Its proof says that it doesn't fail, and that the invariants hold. `inferred` are
    the functions whose contract the analysis inferred (`SpecOfHints`). `diagnose`: see
    `fileWithChecks`. -/
def item (proofs : List (String × String)) (called inferred diagnose : List String)
    (st : State) : Item → Except String State
  | .expr e info =>
    let i := st.exprs + 1
    let st' := { st with env := ("_", none) :: st.env, exprs := i }
    -- an expression without loop invariants before the functions with a contract, or
    -- an expression after a name that isn't a function, gets no proof obligation. Nor does
    -- an expression in a file of `clauseChecks`.
    match st.fns.isEmpty && info.invariants.isEmpty || !diagnose.isEmpty, envTerm st.env with
    | false, .ok env =>
      return { st' with out := st'.out.push (topExpr st i e env (!(cLoops e).isEmpty)) }
    | _, _ => return st'
  | .decl b sp info => do
    let f := b.name
    -- the function: its name if it can call itself, its parameter, and its body
    let fn : Option (Option String × String × Expr) := match b with
      | .recFn f x body => some (some f, x, body)
      | .val _ (.lam x body) => some (none, x, body)
      | .val _ _ => none
    match fn, sp with
    | none, some _ => throw s!"`{f}` has a contract but isn't a function"
    | none, none => return { st with env := (f, none) :: st.env }
    | some (s, x, body), sp =>
      let n := fresh st.used f
      let st := { st with used := n :: st.used }
      match envTerm st.env, sp with
      | .error y, some _ =>
        let before := if y == "_" then "an expression `;; ...` comes before it"
          else s!"`{y}`, defined before it, isn't a function"
        throw s!"`{f}` has a contract, but {before}: not supported yet"
      | .error _, none => return { st with env := (f, none) :: st.env }
      | .ok env, some sp =>
        let text ← withContract proofs st n f s x body env sp (inferred := inferred.contains f)
          (loops := !(cLoops body).isEmpty) (info := info) (theorems := diagnose.isEmpty)
        let st ← withChecks diagnose st n f s x body sp info text
        return { st with env := (f, some s!"{n}_fn.clos") :: st.env,
                         fns := n :: st.fns, defs := (n ++ "_fn") :: st.defs }
      | .ok env, none =>
        if called.contains f || !info.invariants.isEmpty then
          let text ← withContract proofs st n f s x body env {} (empty := true)
            (loops := !(cLoops body).isEmpty) (info := info)
            (theorems := diagnose.isEmpty)
          let st ← withChecks diagnose st n f s x body {} info text
          return { st with env := (f, some s!"{n}_fn.clos") :: st.env,
                           fns := n :: st.fns, defs := (n ++ "_fn") :: st.defs }
        let sStr := match s with | some s => s!"(some {Cert.str s})" | none => "none"
        let text := s!"/-- `{f}`, which has no contract. -/
def {n}_val : Value := .clos {sStr} {Cert.str x} {Cert.expr body} {env}
"
        return { st with out := st.out.push text, env := (f, some s!"{n}_val") :: st.env,
                         defs := (n ++ "_val") :: st.defs }

/-- The Lean file for the program whose top-level items are `items`, or why there is
    none. `proofs` gives the proofs of some proof obligations, as tactics. `inferred` are
    the functions whose contract the analysis inferred. With `diagnose`, the Lean names of
    some functions, the file has instead the `clauseChecks` of these functions, and no
    other theorem. -/
def fileWithChecks (items : List Item) (proofs : List (String × String) := [])
    (inferred : List String := []) (diagnose : List String := []) :
    Except String (String × List Check) := do
  -- the join points of C are copied at their calls: `wp` doesn't go through local functions
  let copy (e : Expr) : Expr := (Inline.expand true [] none [] e default).expr
  let items := items.map fun
    | .decl (.val f e) sp info => .decl (.val f (copy e)) sp info
    | .decl (.recFn f x e) sp info => .decl (.recFn f x (copy e)) sp info
    | .expr e info => .expr (copy e) info
  -- the contracts of the loops, if a loop has an invariant
  let loopDef := loopContractsDef items
  let init : State := match loopDef with
    | some d => { out := #[d], contracts := "loopContracts",
                  loopSimps := ["loopContracts", "wpFun", "Expr.isLam", "splitLams"] }
    | none => {}
  let st ← items.foldlM (item proofs (calledWithoutContract items) inferred diagnose) init
  if st.fns.isEmpty && items.all (·.invariants.isEmpty) then
    throw "no function has a contract: write one in a `(*@ ... *)` comment after an OCaml function, or in a `/*@ ... */` comment before a C function"
  return (s!"import Diva.Verify.Wp

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

" ++ "\n".intercalate st.out.toList, st.checks.toList)

/-- `fileWithChecks` without checks. -/
def file (items : List Item) (proofs : List (String × String) := [])
    (inferred : List String := []) : Except String String :=
  (fileWithChecks items proofs inferred).map (·.1)

end Diva.Prove
