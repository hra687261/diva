import Diva.Frontend.Resolve
import Diva.Verify.Cert
import Diva.Verify.Vc
import Diva.Transform.Inline
import Diva.Frontend.Lang

/-!
# Contract files (trusted)

`diva prove` writes a Lean file. For each top-level function `f` with a contract:
- `f_spec`: the contract of `f`, as a `FunSpec`;
- `f_fn`: `f` and its contract, as a `RecFun`;
- `f_gives`: the result of `f` is an integer or a boolean, as `f_spec` says, for the calls
  of `f` in a proof by `vc`;
- `f_body`: its proof obligation (`RecFun.BodyOk`), proved by `vc` (`Vc.vc_body`) if
  `vc` covers `f`, else by hand in the file;
- `f_correct`: `f` meets its contract (`RecFun.Meets`).

For the `i`-th top-level expression `;; e`:
- `topi_wp`: its proof obligation. Each call in `e` must satisfy its `requires`;
- `topi_safe`: `e` runs without error.

Functions without a contract get the empty contract (no `requires`, no `ensures`) if a
function with a contract calls them, or if they have loops with invariants. The others
are written as values (`f_val`). Loop contracts are in `loopContracts`.

Trusted: the printing of the program and of the contracts into Lean. The theorems are
about the printed program and contracts, so a wrong printing gives theorems about another
program.

Not trusted: the proofs. Lean checks them.
-/

namespace Diva.Prove

/-- `op` as a Lean operator on `Int`, or a Lean relation. -/
def binOp : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .eq => "=" | .ne => "≠" | .lt => "<" | .le => "≤" | .gt => ">" | .ge => "≥"

/-- `i` with subscript digits: `12` gives `₁₂`. -/
def subscript (i : Nat) : String :=
  String.map (fun c => Char.ofNat (c.toNat - '0'.toNat + '₀'.toNat)) (toString i)

/-- The name `x` as a Lean name: its name in the source, then its id in subscript digits,
    such as `n₇`. A name that DIVA reserves (`Var.reserved`) has a negative id, which the
    Lean name leaves out: `result`. No other name is `result`, since the names of the
    program end with their id, and the names that the file adds are `arg0`, `res`, ...
    Other characters than letters, digits, `_`, `'` need `«»`. -/
def leanName (x : Var) : String :=
  let s := if x.id < 0 then x.name else x.name ++ subscript x.id.toNat
  if x.name.all fun c => c.isAlphanum || c == '_' || c == '\'' then s else "«" ++ s ++ "»"

/-- The Lean name `n` (`leanName`), followed by `s`. If `n` is quoted (`«%r»`), `s` goes inside
    the quotes: `«%r_0»`. -/
def nameWith (n s : String) : String :=
  if n.endsWith "»" then (n.dropEnd 1).toString ++ s ++ "»" else n ++ s

/-- The name of the function `f` at the start of the Lean names of its declarations, such
    as `f₇` in `f₇_fn`. A function `g` of the OCaml module `Lib` stays dotted: `Lib.g₇_fn`
    is `g₇_fn` in the namespace `Lib`. The Rust function `a::g` is `a.g₇_fn`. -/
def declName (f : Var) : String :=
  let plain (s : String) := !s.isEmpty && s.all fun c => c.isAlphanum || c == '_' || c == '\''
  let name := f.name.replace "::" "."
  if f.id ≥ 0 && (name.splitOn ".").all plain then name ++ subscript f.id.toNat else leanName f

/-- The Lean predicate (`Wp.lean`) that says that an integer is in the type `t`:
    `isSInt32`, `isUInt8`, ... for 8, 16, 32 and 64 bits, else `isSInt n` or `isUInt n`. -/
def intPred (t : IntType) : String :=
  let name := if t.signed then "isSInt" else "isUInt"
  match t.bits with
  | 8 | 16 | 32 | 64 => s!"{name}{t.bits}"
  | n => s!"({name} {n})"

/-- For a field `x.i.j` of a record name `x`: the Lean name `x_i_j` of the field (see
    `kindNames`), and its kind. `none` if `x` isn't a record with these fields. -/
def fieldName (kinds : Var → Kind) : Term → Option (String × Kind)
  | .var x => some (leanName x, kinds x)
  | .field t i => do
    let (n, .record fs) ← fieldName kinds t | none
    let (k, _) ← fs[i]?
    return (nameWith n s!"_{i}", k)
  | _ => none

/-- The fields in `t` that aren't fields of a record name (`fieldName`). -/
def badFields (kinds : Var → Kind) : Term → List Term
  | t@(.field a _) => if (fieldName kinds t).isSome then [] else t :: badFields kinds a
  | .binop _ a b | .and a b | .or a b => badFields kinds a ++ badFields kinds b
  | .not a | .length a | .inRange _ a => badFields kinds a
  | .int _ | .bool _ | .var _ => []

mutual

/-- `t` as a Lean `Int`. `kinds` gives the kind of each name. `sub` gives the text of
    some names instead of their Lean name. -/
partial def intTerm (kinds : Var → Kind) (sub : Var → Option String) : Term → String
  | .int n => Cert.int n
  | .var x => (sub x).getD (leanName x)
  | .length a => s!"(Diva.Value.length {intTerm kinds sub a})"
  | t@(.field ..) => match fieldName kinds t with
    | some (n, _) => n
    -- not a field of a record name: `funSpec` rejects the contract before
    | none => "False"
  | .binop op a b =>
    if op.isCmp then propTerm kinds sub (.binop op a b)
    else s!"({intTerm kinds sub a} {binOp op} {intTerm kinds sub b})"
  | t => propTerm kinds sub t

/-- `t` as a Lean `Prop`: a boolean `b` is `b = true`, and `=` on booleans is `↔`. -/
partial def propTerm (kinds : Var → Kind) (sub : Var → Option String) : Term → String
  | .bool b => if b then "True" else "False"
  | .var x => s!"({(sub x).getD (leanName x)} = true)"
  | .and a b => s!"({propTerm kinds sub a} ∧ {propTerm kinds sub b})"
  | .or a b => s!"({propTerm kinds sub a} ∨ {propTerm kinds sub b})"
  | .not a => s!"(¬ {propTerm kinds sub a})"
  | .binop op a b =>
    let bools := match a.kind? <|> b.kind?, a, b with
      | some k, _, _ => k == .bool
      | none, .var x, _ => kinds x == .bool
      | none, t@(.field ..), _ => (fieldName kinds t).map (·.2) == some .bool
      | none, _, _ => false
    if bools && op == .eq then s!"({propTerm kinds sub a} ↔ {propTerm kinds sub b})"
    else if bools && op == .ne then s!"(¬ ({propTerm kinds sub a} ↔ {propTerm kinds sub b}))"
    else s!"({intTerm kinds sub a} {binOp op} {intTerm kinds sub b})"
  | .inRange t a => s!"({intPred t} {intTerm kinds sub a})"
  | t@(.field ..) => match fieldName kinds t with
    | some (n, .bool) => s!"({n} = true)"
    | _ => intTerm kinds sub t
  | t => intTerm kinds sub t

end

/-- The clauses `ts` joined by `∧`, or `True` if there are none. -/
def conj (kinds : Var → Kind) (ts : List Term) (sub : Var → Option String := fun _ => none) :
    String :=
  match ts with
  | [] => "True"
  | _ => " ∧ ".intercalate (ts.map (propTerm kinds sub))

/-! ## The Lean names of a value

A name of a contract is one Lean name, of its kind. A record is one Lean name per field:
the record `p` of two integers is `.record [.int p_0, .int p_1]`.
-/

/-- The Lean names of a value of the kind `k`, named `n`, with their kinds: `n` itself, or
    one name per field of a record, which is never a record. -/
def kindNames (n : String) : Kind → List (String × Kind)
  | .record fs => fields 0 fs
  | k => [(n, k)]
where
  fields (i : Nat) : List (Kind × Option IntType) → List (String × Kind)
    | [] => []
    | (k, _) :: fs => kindNames (nameWith n s!"_{i}") k ++ fields (i + 1) fs

/-- The Lean names of a value of the kind `k`, named `n`, with their types: `(n : Int)`,
    or one binder per field of a record. -/
def kindBinders (n : String) (k : Kind) : List String :=
  (kindNames n k).map fun (m, k) => match k with
    | .bool => s!"({m} : Bool)"
    | .list _ | .record _ => s!"({m} : Diva.Value)"
    | .int => s!"({m} : Int)"

/-- The value of the kind `k`, named `n`, as a Lean `Diva.Value`: `.int n`, ... A list is
    the `Value` itself. -/
def kindValue (n : String) : Kind → String
  | .int => s!".int {n}"
  | .bool => s!".bool {n}"
  | .list _ => n
  | .record fs => s!".record [{", ".intercalate (fields 0 fs)}]"
where
  fields (i : Nat) : List (Kind × Option IntType) → List String
    | [] => []
    | (k, _) :: fs => kindValue (nameWith n s!"_{i}") k :: fields (i + 1) fs

/-- What the type of the list `m` says: it is a list, and if `elem` is `int`, each element
    is an integer. One fact, in parentheses if it has two parts. -/
def listFacts (m : String) (elem : Option Kind) : String :=
  if elem == some .int then s!"({m}.isProperList = true ∧ {m}.allInts = true)"
  else s!"{m}.isProperList = true"

/-- What the type of a record `n` of the kind `k` says about its fields: each integer
    field is in its machine type, and each list field is a list. Nothing for the other
    kinds. -/
def recordFacts (n : String) : Kind → List String
  | .record fs => fields 0 fs
  | _ => []
where
  fields (i : Nat) : List (Kind × Option IntType) → List String
    | [] => []
    | (k, t) :: fs =>
      let m := nameWith n s!"_{i}"
      let here := match k, t with
        | .int, some t => [s!"{intPred t} {m}"]
        | .list e, _ => [listFacts m e]
        | _, _ => []
      here ++ recordFacts m k ++ fields (i + 1) fs

/-- The Lean names that bind the name `x` of the kind `k`. -/
def binder (k : Kind) (x : Var) : String := " ".intercalate (kindBinders (leanName x) k)

/-- `a` is the value of the name `x` of the kind `k`, as a list of facts. -/
def isValue (k : Kind) (a : String) (x : Var) : List String := match k with
  | .list e => [s!"{a} = {leanName x}", listFacts (leanName x) e]
  | k => [s!"{a} = {kindValue (leanName x) k}"]

/-- The names `arg0`, `arg1`, ... of the arguments, one for each name of `xs`. -/
def argNames (xs : List Var) : List String :=
  (List.range xs.length).map (s!"arg{·}")

/-- The name `f` of the function in the call `f a₁ ... aₙ`, after its first argument. -/
def calledName : Expr → Option Var
  | .var f => some f
  | .app g _ => calledName g
  | _ => none

/-- The body `e` of a function gives `()` at each of its ends, as a `void` function of C.
    `loops` are the functions defined by `let rec` around `e`: a call of one of them gives
    `()` if each end of its body does, and the other ends are checked. -/
partial def givesUnit (e : Expr) (loops : List Var := []) : Bool :=
  match e with
  | .unit | .assign .. => true
  | .letin _ _ b => givesUnit b loops
  | .letrec f _ b r => givesUnit (splitLams b).2 (f :: loops) && givesUnit r (f :: loops)
  | .ite _ t e => givesUnit t loops && givesUnit e loops
  | .matchList _ n _ _ c => givesUnit n loops && givesUnit c loops
  | .app g _ => (calledName g).any loops.contains
  | _ => false

/-- A global variable: a top-level `let x = ref v`, whose name is `var`. It is the ref at the
    address `loc`, which holds an integer. `ty` is the type of that integer, if known. -/
structure Global where
  var : Var
  loc : Nat
  ty : Option Ty

/-- What `scan` knows before a top-level item. -/
structure Scan where
  /-- The global variables defined before the item. -/
  globals : List Global := []
  /-- The store before the item, if it is known: the items before it are values, not
      top-level expressions. -/
  store : Option Store := some []
  /-- The value of the item, if it isn't a function and the interpreter computes it. -/
  value : Option Value := none
  /-- The names defined before the item, with the global variables that they may write
      (`writes`). -/
  fnWrites : List (Var × List Var) := []

/-- The number of nodes of `e`. It is enough fuel for the interpreter, without calls. -/
partial def size (e : Expr) : Nat := 1 + (e.kids.map size).sum

/-- The names `x` of the writes `x := e` in `e`, and what the functions of `fns` that `e`
    names write. -/
partial def writes (fns : List (Var × List Var)) (e : Expr) : List Var :=
  let here := match e with
    | .assign (.var x) _ => [x]
    | .var f => (fns.lookup f).getD []
    | _ => []
  (here ++ e.kids.flatMap (writes fns)).eraseDups

/-- `v` as a Lean term, for an integer, a boolean, `()` or a ref. -/
def valueTerm : Value → Option String
  | .int n => some s!"(.int {Cert.int n})"
  | .bool b => some s!"(.bool {b})"
  | .unit => some ".unit"
  | .ref l => some s!"(.ref {l})"
  | _ => none

/-- What is known before each item of `items`. The interpreter runs the values that aren't
    functions, in order. A value that is a ref holding an integer is a global variable. -/
def scan (items : List Item) : List Scan := Id.run do
  let mut out := #[]
  let mut cur : Scan := {}
  -- the values of the names so far that the interpreter computed
  let mut vals : Env := []
  -- what the names so far write
  let mut fns : List (Var × List Var) := []
  for i in items do
    let r : Option (Value × Store) := match i, cur.store with
      | .decl (.val _ e) _ _, some μ =>
        if e matches .lam .. then none
        else match eval (size e) vals μ e with
          | .ok v μ' => some (v, μ')
          | _ => none
      | _, _ => none
    out := out.push { cur with value := r.map (·.1), fnWrites := fns }
    if let .decl b _ _ := i then
      fns := (b.name, writes fns b.expr) :: fns
    match i, r with
    | .decl b _ info, some (v, μ') =>
      vals := (b.name, v) :: vals
      let ty := match info.result with | some (.ref t) => some t | _ => none
      let gs := match v with
        | .ref l => if let some [.int _] := μ'[l]? then cur.globals ++ [⟨b.name, l, ty⟩]
          else cur.globals
        | _ => cur.globals
      cur := { globals := gs, store := some μ' }
    -- a function doesn't change the store. Otherwise, the store isn't known.
    | .decl (.val _ (.lam ..)) _ _, none | .decl (.recFn ..) _ _, none
    | .decl (.recAnd ..) _ _, none => pure ()
    | _, _ => cur := { cur with store := none }
  return out.toList

/-- The terms that say that the value of `x` has the type `ty`: `x` is in the machine
    integer type, such as `int` of C, or between `lo` and `hi` for the integers from `lo`
    to `hi`. None for the other types. -/
def typeTerms (x : Var) : Ty → List Term
  | .machine t => [.inRange t (.var x)]
  | .range lo hi => [.binop .le (.int lo) (.var x), .binop .le (.var x) (.int hi)]
  | _ => []

/-! ## Formula terms as Lean text -/

mutual

/-- The term `t` of a formula as a Lean `Int`. The `i`-th numbered integer is `t{i}`. -/
def formulaTerm : Formula.Term → String
  | .var x => leanName x
  | .tmp i => s!"t{i}"
  | .lit n => s!"({n} : Int)"
  | .add a b => s!"({formulaTerm a} + {formulaTerm b})"
  | .sub a b => s!"({formulaTerm a} - {formulaTerm b})"
  | .mul a b => s!"({formulaTerm a} * {formulaTerm b})"
  | .div a b => s!"(Int.tdiv {formulaTerm a} {formulaTerm b})"
  | .mod a b => s!"(Int.tmod {formulaTerm a} {formulaTerm b})"
  | .len v => s!"(Value.length {formulaVTerm v})"

/-- The value term `v` of a formula as a Lean `Value`. The `i`-th numbered value is `t{i}`. -/
def formulaVTerm : Formula.VTerm → String
  | .var x => leanName x
  | .tmp i => s!"t{i}"
  | .int t => s!"(Value.int {formulaTerm t})"
  | .nil => "Value.nil"
  | .cons a b => s!"(Value.cons {formulaVTerm a} {formulaVTerm b})"
  | .ref l => s!"(Value.ref {l})"
  | .unit => "Value.unit"
  | .bool t => s!"(Value.bool (decide ({formulaTerm t} ≠ 0)))"

end

/-- The outcome of the operation `o` on values, as a Lean `Outcome`. -/
def vopOutcome : Formula.VOp → String
  | .ctor c v => s!"(Outcome.ok (Value.ctor {Cert.var c} {formulaVTerm v}))"
  | .const c => s!"(Outcome.ok (Value.ctor {Cert.var c} Value.unit))"
  | .payload c v => s!"(payloadV {Cert.var c} {formulaVTerm v})"
  | .record l => s!"(Outcome.ok (Value.record (Value.elems {formulaVTerm l})))"
  | .field i v => s!"(fieldV {formulaVTerm v} {i})"
  | .setField i v w => s!"(setFieldV {formulaVTerm v} {i} {formulaVTerm w})"

mutual

/-- The outcome of the operation `o` in the store `s`, as a Lean `Outcome`. -/
def opOutcome (s : Formula.STerm) : Formula.Op → String
  | .ref v => s!"(refV {formulaSTerm s} {formulaVTerm v}).1"
  | .deref r => s!"(derefV {formulaSTerm s} {formulaVTerm r})"
  | .assign r v => s!"(assignV {formulaSTerm s} {formulaVTerm r} {formulaVTerm v}).1"
  | .alloc n v => s!"(allocV {formulaSTerm s} {formulaVTerm n} {formulaVTerm v}).1"
  | .get a i => s!"(getV {formulaSTerm s} {formulaVTerm a} {formulaVTerm i})"
  | .set a i v =>
    s!"(setV {formulaSTerm s} {formulaVTerm a} {formulaVTerm i} {formulaVTerm v}).1"
  | .len a => s!"(lenV {formulaSTerm s} {formulaVTerm a})"

/-- The store term `s` of a formula as a Lean `Store`. The store at the start is `μ`. -/
def formulaSTerm : Formula.STerm → String
  | .init => "μ"
  | .after s (.ref v) => s!"({formulaSTerm s} ++ [[{formulaVTerm v}]])"
  | .after s (.assign r v) =>
    s!"(assignV {formulaSTerm s} {formulaVTerm r} {formulaVTerm v}).2"
  | .after s (.alloc n v) =>
    s!"(allocV {formulaSTerm s} {formulaVTerm n} {formulaVTerm v}).2"
  | .after s (.set a i v) =>
    s!"(setV {formulaSTerm s} {formulaVTerm a} {formulaVTerm i} {formulaVTerm v}).2"
  -- the operations that read the store leave it as it is
  | .after s (.deref _) | .after s (.get _ _) | .after s (.len _) => formulaSTerm s
  | .tmp i => s!"t{i}"

end

/-- A store that a contract reads, as `prove` prints it: the store `μ` before the call, the
    store `μ'` after it, or a store term of a formula. -/
inductive StoreRef where
  | before
  | after
  | term (s : Formula.STerm)

/-- The store `s` as Lean text. -/
def StoreRef.print : StoreRef → String
  | .before => "μ"
  | .after => "μ'"
  | .term s => formulaSTerm s

/-- A value that a contract reads, as `prove` prints it: the argument `argi` of its
    `FunSpec`, its result `res`, or a value term of a formula. -/
inductive ValRef where
  | arg (i : Nat)
  | res
  | term (t : Formula.VTerm)

/-- The value `v` as Lean text. -/
def ValRef.print : ValRef → String
  | .arg i => s!"arg{i}"
  | .res => "res"
  | .term t => formulaVTerm t

/-- What a contract says about the global variables `gs`, for the store `μ`: for each global
    at the location `l`, `μ[l]? = some [.int x]`, where `x` is the Lean name of the global.
    Also gives the terms that say that the values of the globals have their types, for the
    globals whose type is known. -/
def globalCells (gs : List Global) (μ : StoreRef) : List String × List Term :=
  let cells := gs.map fun g => s!"{μ.print}[{g.loc}]? = some [.int {leanName g.var}]"
  let types := gs.flatMap fun g => (g.ty.map (typeTerms g.var)).getD []
  (cells, types)

/-- The globals of `gs` that aren't in `writes` keep their values: `μ'[l]? = μ[l]?` for the
    store `μ` before a call and `μ'` after it. -/
def frame (gs : List Global) (writes : List Var) (μ : StoreRef := .before)
    (μ' : StoreRef := .after) : List String :=
  (gs.filter (!writes.contains ·.var)).map fun g => s!"{μ'.print}[{g.loc}]? = {μ.print}[{g.loc}]?"

/-- The contract `sp` of the function `f` with parameters `xs`. `unitResult`: `f` gives `()`.
    `writes`: the global variables that `f` may write. -/
structure StSpec where
  f : Var
  xs : List Var
  sp : Spec
  unitResult : Bool := false
  writes : List Var := []

/-- The errors in the contract `c`, with the global variables `gs`: a name that is neither a
    parameter, the result nor a global that holds an integer, or a field that the type of a
    record doesn't have. -/
def StSpec.check (c : StSpec) (gs : List Global) : Except String Unit := do
  let gvars := gs.map (·.var)
  for y in (c.sp.requiresTerms ++ c.sp.ensuresTerms).flatMap Term.vars do
    if !c.xs.contains y && !gvars.contains y && y != c.sp.result then
      throw s!"the contract of `{c.f}` uses `{y}`, which isn't a parameter or a global variable that holds an integer"
  for t in (c.sp.requiresTerms ++ c.sp.ensuresTerms).flatMap (badFields c.sp.kindOf) do
    throw s!"the contract of `{c.f}` reads a field of `{t.vars.headD c.sp.result}` that its type doesn't have"

/-- The parts that `pre` and `post` of the contract `c` share: the kinds of its names, the
    binders `∃ ys, parts`, the arguments `args`, and the facts of the record types. -/
structure StSpec.Parts where
  kinds : Var → Kind
  exists_ : List Var → List String → String
  isArg : List ValRef → List String
  facts : List Var → List String
  xs' : List Var

/-- The kind of a result whose contract gives it the kind `k`. -/
def resKindOf (k : Kind) : Vc.ResKind :=
  if k == .int then .int else if k == .bool then .bool else .value

/-- `k` as a Lean term. -/
def resKindTerm : Vc.ResKind → String
  | .int => ".int"
  | .bool => ".bool"
  | .value => ".value"

/-- The kind of the result of the function of `c`, for a call in the store mode: an integer
    or a boolean if its contract says so, else a value. -/
def StSpec.resKind (c : StSpec) : Vc.ResKind :=
  if c.unitResult then .value else resKindOf (c.sp.kindOf [] c.sp.result)

/-- The parts of the contract `c`. -/
def StSpec.parts (c : StSpec) : StSpec.Parts :=
  let kinds := c.sp.kindOf
  let binder (x : Var) : String := binder (kinds x) x
  -- `∃ ys, parts`, without `∃` if there is no name
  let exists_ (ys : List Var) (parts : List String) : String :=
    let body := " ∧ ".intercalate (parts.filter (!·.isEmpty))
    if ys.isEmpty then body else s!"∃ {" ".intercalate (ys.map binder)}, {body}"
  -- a function without parameters (`f(void)` in C) has the parameter `_`, and gets `()`
  let isArg (args : List ValRef) := (args.zip c.xs).flatMap fun (a, x) =>
    if x.anonymous then [s!"{a.print} = .unit"] else isValue (kinds x) a.print x
  -- what the types of the records say about their fields
  let facts (xs : List Var) : List String := xs.flatMap fun x => recordFacts (leanName x) (kinds x)
  { kinds, exists_, isArg, facts, xs' := c.xs.filter (!·.anonymous) }

/-- The body of `pre` of the contract `c`, on the arguments `args` and the store `μ`. -/
def StSpec.printPre (c : StSpec) (gs : List Global) (args : List ValRef) (μ : StoreRef) :
    String :=
  let p := c.parts
  let (cells, gtypes) := globalCells gs μ
  p.exists_ (p.xs' ++ gs.map (·.var))
    (cells ++ p.isArg args ++ p.facts p.xs' ++ [conj p.kinds (gtypes ++ c.sp.requiresTerms)])

/-- The facts of `post` of `c` before the one on the result: the global variables in the
    store `μ'`, those that keep their values from `μ`, and the arguments. -/
def StSpec.postBefore (c : StSpec) (gs : List Global) (args : List ValRef) (μ μ' : StoreRef) :
    List String :=
  (globalCells gs μ').1 ++ frame gs c.writes μ μ' ++ c.parts.isArg args

/-- The result of `c` is named: `c` doesn't give `()`, or its `ensures` name the result. -/
def StSpec.resNamed (c : StSpec) : Bool :=
  !c.unitResult || (c.sp.ensuresTerms.flatMap Term.vars).contains c.sp.result

/-- The body of `post` of the contract `c`, on the arguments `args`, the store `μ` before the
    call, the result `res` and the store `μ'` after it. -/
def StSpec.printPost (c : StSpec) (gs : List Global) (args : List ValRef) (μ : StoreRef)
    (res : ValRef) (μ' : StoreRef) : String :=
  let p := c.parts
  let ensures := conj p.kinds ((globalCells gs μ').2 ++ c.sp.ensuresTerms)
  let before := c.postBefore gs args μ μ'
  if c.resNamed then
    p.exists_ (p.xs' ++ [c.sp.result] ++ gs.map (·.var))
      (before ++ isValue (p.kinds c.sp.result) res.print c.sp.result ++
        p.facts (p.xs' ++ [c.sp.result]) ++ [ensures])
  else p.exists_ (p.xs' ++ gs.map (·.var)) (before ++ p.facts p.xs' ++ [ensures])

/-- The pattern of `obtain` that gives `r` and `hr : res = .int r` from `post` of `c`, with
    `_` for each name and fact that `printPost` puts before them. -/
def StSpec.givesPattern (c : StSpec) (gs : List Global) : String :=
  let p := c.parts
  let names (ys : List Var) : Nat := (ys.flatMap fun y => kindNames (leanName y) (p.kinds y)).length
  let args := (List.range c.xs.length).map ValRef.arg
  let skip (n : Nat) : List String := List.replicate n "_"
  let before := (c.postBefore gs args .before .after).filter (!·.isEmpty)
  s!"⟨{", ".intercalate (skip (names p.xs') ++ ["r"] ++ skip (names (gs.map (·.var))) ++
    skip before.length ++ ["hr", "_"])}⟩"

/-- The lemma `f_gives`: the result of the function of `c` is an integer or a boolean, as its
    `post` says. Empty for another result. -/
def givesLemma (c : StSpec) (gs : List Global) : String :=
  let n := declName c.f
  let (k, what) := match c.resKind with
    | .int => (".int", "an integer")
    | .bool => (".bool", "a boolean")
    | .value => ("", "")
  if k.isEmpty then "" else s!"
/-- The result of `{c.f}` is {what}. -/
theorem {n}_gives : {n}_spec.Gives {k} := by
  intro vs μ v μ' h
  simp only [{n}_spec] at h
  split at h
  · obtain {c.givesPattern gs} := h
    exact ⟨r, hr⟩
  · exact h.elim
"

/-- The contract `sp` of `f`, with parameters `xs`, as a Lean `FunSpec`. The arguments are
    `arg0`, `arg1`, ... and the result `res`. With global variables `gs`, `pre` and `post`
    say that the store holds them (before and after the call), and `post` that those not
    in `writes` keep their values (`frame`). `unitResult`: `f` gives `()`. -/
def funSpec (f : Var) (xs : List Var) (sp : Spec) (unitResult : Bool := false)
    (gs : List Global := []) (writes : List Var := []) : Except String String := do
  let c : StSpec := { f, xs, sp, unitResult, writes }
  c.check gs
  let args := (List.range xs.length).map ValRef.arg
  let pattern := "[" ++ ", ".intercalate (args.map (·.print)) ++ "]"
  -- the stores and the result are named only if they are read
  let (μ, μ') := if gs.isEmpty then ("_", "_") else ("μ", "μ'")
  let μpost := if (frame gs writes).isEmpty then "_" else "μ"
  let res := if c.resNamed then "res" else "_"
  return s!"\{
    pre := fun
      | {pattern}, {μ} => {c.printPre gs args .before}
      | _, _ => False
    post := fun
      | {pattern}, {μpost}, {res}, {μ'} => {c.printPost gs args .before .res .after}
      | _, _, _, _ => False }"

/-- The theorem `name`, which says that no value meets the `requires` of `sp`:
    `∀ x, ¬ requires`. If Lean proves it, no call can meet the `requires`, and the
    contract proves nothing. `none` if `sp` has no `requires`. -/
def neverHolds (name : String) (sp : Spec) : Option String := do
  if sp.requiresTerms.isEmpty then none
  let kinds := sp.kindOf
  let binder (x : Var) : String := binder (kinds x) x
  let xs := (sp.requiresTerms.flatMap Term.vars).eraseDups
  let forall_ := if xs.isEmpty then "" else s!"∀ {" ".intercalate (xs.map binder)}, "
  return s!"theorem {name} : {forall_}¬ ({conj kinds sp.requiresTerms}) := by
  intros
  omega
"

/-- The contract `sp` of a function whose parameters are `xs`, with what their types
    `params` and `result` say: the `requires` say that each parameter has its type, the
    `ensures` that the result has its type, and `kinds` gives their kinds. Every value of
    a C `int` is in the range of `int`, so a caller can prove these `requires`. -/
def typedSpec (sp : Spec) (xs : List Var) (params : List Ty) (result : Option Ty) : Spec :=
  let paramTerms := (xs.zip params).flatMap fun (x, ty) => typeTerms x ty
  let resultTerms := match result with
    | some ty => typeTerms sp.result ty
    | none => []
  let clause (term : Term) : Clause := { term }
  let typed := xs.zip params ++ (result.map (sp.result, ·)).toList
  let kinds := typed.filterMap fun (x, ty) => ty.kind?.map (x, ·)
  { sp with requires := paramTerms.map clause ++ sp.requires,
            ensures := resultTerms.map clause ++ sp.ensures, kinds := kinds ++ sp.kinds }

/-- What the contract of a C loop reads (`loopSpec`). -/
structure LoopParts where
  /-- The `requires` of the function that name neither a parameter of the loop nor a global
      variable. -/
  requires : List Term
  /-- The names outside the loop that the precondition reads. -/
  outerPre : List Var
  /-- The names outside the loop that the postcondition reads. -/
  outerPost : List Var
  /-- The postcondition names the result. -/
  named : Bool

/-- The `LoopParts` of the loop with the parameters `lps`, inside a function with contract
    `sp`, with the invariants `inv` and the global variables `gvars`. -/
def loopParts (lps : List Var) (sp : Spec) (inv : List Term) (unitResult : Bool)
    (gvars : List Var) : LoopParts :=
  let requires := sp.requiresTerms.filter fun t => !t.vars.any (lps ++ gvars).contains
  let outerPre := ((requires ++ inv).flatMap Term.vars).eraseDups.filter
    fun y => !lps.contains y && !gvars.contains y
  -- as in `funSpec`, the result is named only if `ensures` names it
  let named := !unitResult || (sp.ensuresTerms.flatMap Term.vars).contains sp.result
  let outerPost := (sp.ensuresTerms.flatMap Term.vars).eraseDups.filter
    fun y => y != sp.result && !gvars.contains y
  { requires, outerPre, outerPost, named }

/-- The contract of a C loop, as a Lean `Env → FunSpec`. The loop is a function `%loop`
    whose parameters `lps` are the locals it changes, inside a function with contract `sp`.
    The `Env` gives the other names.
    - `pre`: the invariants `inv`, and the `requires` of `sp` that name neither `lps` nor
      a global variable.
    - `post`: the `ensures` of `sp`, since the code after the loop is in `%loop`.

    Globals `gs`, `writes` and `unitResult` are as in `funSpec`. -/
def loopSpec (lps : List Var) (sp : Spec) (inv : List Term) (unitResult : Bool)
    (gs : List Global := []) (writes : List Var := []) : String :=
  let kinds := sp.kindOf inv
  let gvars := gs.map (·.var)
  let (cellsPre, gtypes) := globalCells gs .before
  let (cellsPost, _) := globalCells gs .after
  let { requires, outerPre, outerPost, named } := loopParts lps sp inv unitResult gvars
  let binder (x : Var) : String := binder (kinds x) x
  -- `a` is the value of the name `x`
  let isValue (a : String) (x : Var) : List String := isValue (kinds x) a x
  -- the value of the name `x` in `ρ`
  let inEnv (x : Var) : String := match kinds x with
    | .list e => s!"ρ.lookup {Cert.var x} = some {leanName x} ∧ {listFacts (leanName x) e}"
    | k => s!"ρ.lookup {Cert.var x} = some ({kindValue (leanName x) k})"
  -- what the types of the records say about their fields
  let facts (xs : List Var) : List String := xs.flatMap fun x => recordFacts (leanName x) (kinds x)
  -- `∃ xs, parts`, without `∃` if there is no name
  let exists_ (xs : List Var) (parts : List String) : String :=
    let body := " ∧ ".intercalate parts
    if xs.isEmpty then body else s!"∃ {" ".intercalate (xs.map binder)}, {body}"
  -- `pre`: a loop that changes no local has the parameter `_`, and gets `()`
  let args := argNames lps
  let isArg := (args.zip lps).flatMap fun (a, x) =>
    if x.anonymous then [s!"{a} = .unit"] else isValue a x
  let pre := exists_ (lps.filter (!·.anonymous) ++ outerPre ++ gvars)
    (cellsPre ++ isArg ++ outerPre.map inEnv ++ facts (lps ++ outerPre) ++
      [conj kinds (requires ++ inv ++ gtypes)])
  -- the stores are named only if they are read
  let fr := frame gs writes
  let (μ, μ') := if gs.isEmpty then ("_", "_") else ("μ", "μ'")
  let μpost := if fr.isEmpty then "_" else "μ"
  let post := if named then
      s!"fun _ {μpost} res {μ'} => {exists_ (outerPost ++ [sp.result] ++ gvars)
        (cellsPost ++ fr ++ outerPost.map inEnv ++ isValue "res" sp.result ++
          facts (outerPost ++ [sp.result]) ++ [conj kinds (gtypes ++ sp.ensuresTerms)])}"
    else s!"fun _ {μpost} _ {μ'} => {exists_ (outerPost ++ gvars)
      (cellsPost ++ fr ++ outerPost.map inEnv ++ facts outerPost ++
        [conj kinds (gtypes ++ sp.ensuresTerms)])}"
  -- `ρ` is named only if it is read
  let env := if outerPre.isEmpty && outerPost.isEmpty then "_" else "ρ"
  s!"fun {env} => \{
      pre := fun
        | [{", ".intercalate args}], {μ} => {pre}
        | _, _ => False
      post := {post} }"

/-- The loops of C in `e`: each function of `loops` defined by `let rec`, with its first
    parameter and its body. -/
partial def cLoops (loops : List Var) : Expr → List (Var × Var × Expr)
  | .letrec g x b r =>
    (if loops.contains g then [(g, x, b)] else []) ++ cLoops loops b ++ cLoops loops r
  | e => e.kids.flatMap (cLoops loops)

/-- The functions `%loop` of the loops of C in the item `i` (`ItemInfo.loops`). -/
def loopFns (i : Item) : List Var := i.info.loops.map (·.1)

/-- The parameters of the loop `(ln, x, lb)` of a function with the contract `sp` (with
    types) and the information `info`, its contract with the kinds of these parameters, and
    its invariants with their types. -/
def loopInputs (sp : Spec) (info : ItemInfo) (ln x : Var) (lb : Expr) :
    List Var × Spec × List Term :=
  let lps := x :: (splitLams lb).1
  -- the invariant, and the types of the parameters of the loop
  let tys := (info.loops.lookup ln).getD []
  let inv := (lps.zip tys).flatMap (fun (y, ty) => typeTerms y ty) ++
    (info.invariants.lookup ln).getD []
  let kinds := (lps.zip tys).filterMap fun (y, ty) => ty.kind?.map (y, ·)
  (lps, { sp with kinds := kinds ++ sp.kinds }, inv)

/-- The Lean definition `loopContracts` of the contracts of the loops of `items`, by the
    id of their function `%loop` (`loopSpec`), or `none` if there is no loop. A loop
    without a `loop invariant` gets the invariant `True`. A loop in a function without a
    contract, or in a top-level expression, uses the empty contract: no `requires` and no
    `ensures`. `name` is the name of the Lean definition. `gss` gives the global variables
    before each item, and `fnss` the names before each item with what they write. -/
def loopContractsDef (items : List Item) (name : String := "loopContracts")
    (gss : List (List Global) := []) (fnss : List (List (Var × List Var)) := []) :
    Option String :=
  let loops := items.zipIdx.flatMap fun (i, k) =>
    -- the code of the item, its contract, and its body after its parameters
    let (e, sp, xs, inner) : Expr × Spec × List Var × Expr := match i with
      | .decl (.val _ e) sp _ => (e, sp.getD Spec.empty, (splitLams e).1, (splitLams e).2)
      | .decl (.recFn _ x body) sp _ | .decl (.recAnd _ x body) sp _ =>
        (body, sp.getD Spec.empty, x :: (splitLams body).1, (splitLams body).2)
      | .expr e _ => (e, Spec.empty, [], e)
    -- the contract, with the types of the parameters and of the result
    let sp := typedSpec sp xs i.info.params i.info.result
    (cLoops (loopFns i) e).map fun (ln, x, lb) =>
      let (lps, sp, inv) := loopInputs sp i.info ln x lb
      let gs := gss[k]?.getD []
      let ws := writes (fnss[k]?.getD []) lb
      s!"  | {ln.id} => some <| {loopSpec lps sp inv (givesUnit inner) gs ws}\n"
  if loops.isEmpty then none
  else some s!"/-- The contracts of the loops, by the id of their function `%loop`: the
    invariant (`True` if the loop has none), then the `ensures` of the function around
    the loop. -/
def {name} : Contracts := fun f => match f.id with
{String.join loops}  | _ => none
"

/-- A theorem of the file of `diva prove`. `Thm.text` gives its name in the file. -/
inductive Thm where
  /-- `f_body`: the proof obligation of the function `f`. -/
  | body (f : Var)
  /-- `f_correct`: `f` meets its contract. -/
  | correct (f : Var)
  /-- `f_safe` (`clauseChecks`): the body of `f` checked with no `ensures`. -/
  | safe (f : Var)
  /-- `f_ensuresi` (`clauseChecks`): the body of `f` checked with only its `i`-th `ensures`. -/
  | ensures (f : Var) (i : Nat)
  /-- `topi_wp`: the proof obligation of the `i`-th top-level expression. -/
  | topWp (i : Nat)
  /-- `topi_safe`: the `i`-th top-level expression runs without error. -/
  | topSafe (i : Nat)
  deriving DecidableEq, Repr

/-- The name of the theorem in the Lean file. -/
def Thm.text : Thm → String
  | .body f => s!"{declName f}_body"
  | .correct f => s!"{declName f}_correct"
  | .safe f => s!"{declName f}_safe"
  | .ensures f i => s!"{declName f}_ensures{i}"
  | .topWp i => s!"top{i}_wp"
  | .topSafe i => s!"top{i}_safe"

/-- A theorem `thm` of `clauseChecks`, about the function `fn`. -/
structure Check where
  thm : Thm
  fn : Var
  /-- The `ensures` checked. `none`: the body with no `ensures`. -/
  clause : Option Clause

/-- A top-level function that gets a `RecFun` (`f_fn`). -/
structure Fn where
  /-- The Lean name of `f` (`declName`). -/
  n : String
  f : Var
  /-- `f` can call itself: it is defined by `let rec`. -/
  recursive : Bool
  /-- The first parameter of `f`. -/
  x : Var
  /-- The body of `f`, after `x`. -/
  body : Expr
  sp : Spec
  /-- `f` has no contract in the program, and `sp` is the empty contract. -/
  empty : Bool := false
  /-- The analysis inferred `sp`. -/
  inferred : Bool := false
  info : ItemInfo := {}

/-- What `prove` knows while it goes through the top-level items. -/
structure State where
  /-- The text of the file so far. -/
  out : Array String := #[]
  /-- The names defined so far, innermost first, with their value as a Lean term.
      `none` if the value isn't known (it isn't a function). -/
  env : List (Var × Option String) := []
  /-- The functions with a `RecFun` so far, by group (`let rec ... and ...`), innermost first. -/
  groups : List (List Var) := []
  /-- How many top-level expressions `;; e` there were so far. -/
  exprs : Nat := 0
  /-- The contracts of the loops, as a Lean term of type `Contracts`:
      `loopContracts` (`loopContractsDef`), or `.none` if there is no loop. -/
  contracts : String := ".none"
  /-- The theorems of the file so far. -/
  thms : Array Thm := #[]
  /-- The theorems of `clauseChecks` so far. -/
  checks : Array Check := #[]
  /-- The global variables before the current item (`scan`). -/
  globals : List Global := []
  /-- The names before the current item, with what they write (`scan`). -/
  fnWrites : List (Var × List Var) := []
  /-- The functions so far, with their contract. A proof by `vc` reads their contracts at
      their calls. -/
  stSpecs : List (Var × StSpec) := []
  /-- The top-level names defined so far as integers, with their value. -/
  consts : List (Var × Int) := []

/-- The environment `env` as a Lean term, or the first name whose value isn't known. -/
def envTerm (env : List (Var × Option String)) : Except Var String := do
  let entries ← env.mapM fun (y, v) => match v with
    | some v => pure s!"({Cert.var y}, {v})"
    | none => throw y
  return "[" ++ ", ".intercalate entries ++ "]"

/-- The functions with a `RecFun` so far, innermost first. -/
def State.fns (st : State) : List Var := st.groups.flatten

/-- The Lean list of the functions `Γ` (innermost first). -/
def gamma (Γ : List Var) : String :=
  "[" ++ ", ".intercalate (Γ.map (declName · ++ "_fn")) ++ "]"

/-- The proof of `Verified S Γ` for the groups `gs`, from their theorems `f_body`. -/
def verified : List (List Var) → String
  | [] => ".nil"
  | [g] :: gs => s!"(.cons {verified gs} {(Thm.body g).text})"
  | g :: gs =>
    let bodies := ", ".intercalate (g.map (fun f => (Thm.body f).text) ++ ["trivial"])
    s!"(.group {gamma g} {gamma gs.flatten} {verified gs} ⟨{bodies}⟩)"

/-- The names of the arguments in a proof, `va` or `va0`, `va1`, ..., and of their equations
    `hva` or `hva0`, `hva1`, ..., one for each parameter of `xs`. -/
def argVars (xs : List Var) : List String × List String :=
  match xs with
  | [_] => (["va"], ["hva"])
  | _ => ((List.range xs.length).map (s!"va{·}"), (List.range xs.length).map (s!"hva{·}"))

/-- The proof of a proof obligation that `vc` doesn't cover. It fails, with a message. -/
def unsupported : String := "  vc_unsupported"

/-- The definition `f_fn` of `fn`, defined in `env`. `group`: the Lean name of its group. -/
def fnDef (st : State) (fn : Fn) (env : String) (group : Option String := none) :
    Except String String := do
  let (rest, inner) := splitLams fn.body
  let xs := fn.x :: rest
  -- the contract, with the types of the parameters and of the result
  let sp := typedSpec fn.sp xs fn.info.params fn.info.result
  let spec ← funSpec fn.f xs sp (unitResult := givesUnit inner) (gs := st.globals)
    (writes := writes st.fnWrites fn.body)
  let kw := if fn.recursive then "let rec" else "let"
  let restField := if rest.isEmpty then ""
    else s!"\n  rest := [{", ".intercalate (rest.map Cert.var)}]"
  let groupField := match group with
    | some g => s!"\n  group := {g}"
    | none => ""
  let what :=
    if fn.empty then s!"without a contract: it gets the empty contract. Its proof
    says that `{fn.f}` doesn't fail on integers"
    else if fn.inferred then "with the contract that the analysis infers (`diva hints`)"
    else "with its contract"
  return s!"/-- The contract of `{fn.f}`. -/
def {fn.n}_spec : FunSpec := {spec}

/-- `{kw} {fn.f} {" ".intercalate (xs.map (·.name))} = ...`, {what}. -/
def {fn.n}_fn : RecFun where
  name := {Cert.var fn.f}
  recursive := {fn.recursive}
  x := {Cert.var fn.x}{restField}
  body := {Cert.expr inner}
  ρ := {env}
  spec := {fn.n}_spec{groupField}
"

/-! ## Proofs by `vc`

For a function in what `vc` covers, the proof obligation is the formula of `vc` (`Vc.lean`).
The file gives the formula simplified (`Formula.simplify`) and written out, and the kernel
checks that `vc` and `simplify` compute it (`decide +kernel`). The file also gives the formula as a Lean `Prop`, which the kernel checks
(`kernel_show`). Then `omega` proves it, without unfolding `wp`.
-/


mutual

/-- The term `t` of a formula as a Lean term of type `Formula.Term`. -/
def termExpr : Formula.Term → String
  | .var x => s!"(.var {Cert.var x})"
  | .tmp i => s!"(.tmp {i})"
  | .lit n => s!"(.lit {Cert.int n})"
  | .add a b => s!"(.add {termExpr a} {termExpr b})"
  | .sub a b => s!"(.sub {termExpr a} {termExpr b})"
  | .mul a b => s!"(.mul {termExpr a} {termExpr b})"
  | .div a b => s!"(.div {termExpr a} {termExpr b})"
  | .mod a b => s!"(.mod {termExpr a} {termExpr b})"
  | .len v => s!"(.len {vtermExpr v})"

/-- The value term `v` of a formula as a Lean term of type `Formula.VTerm`. -/
def vtermExpr : Formula.VTerm → String
  | .var x => s!"(.var {Cert.var x})"
  | .tmp i => s!"(.tmp {i})"
  | .int t => s!"(.int {termExpr t})"
  | .nil => ".nil"
  | .cons a b => s!"(.cons {vtermExpr a} {vtermExpr b})"
  | .ref l => s!"(.ref {l})"
  | .unit => ".unit"
  | .bool t => s!"(.bool {termExpr t})"

end

/-- The operation `o` of a formula as a Lean term of type `Formula.Op`. -/
def opExpr : Formula.Op → String
  | .ref v => s!"(.ref {vtermExpr v})"
  | .deref r => s!"(.deref {vtermExpr r})"
  | .assign r v => s!"(.assign {vtermExpr r} {vtermExpr v})"
  | .alloc n v => s!"(.alloc {vtermExpr n} {vtermExpr v})"
  | .get a i => s!"(.get {vtermExpr a} {vtermExpr i})"
  | .set a i v => s!"(.set {vtermExpr a} {vtermExpr i} {vtermExpr v})"
  | .len a => s!"(.len {vtermExpr a})"

/-- The operation `o` on values as a Lean term of type `Formula.VOp`. -/
def vopExpr : Formula.VOp → String
  | .ctor c v => s!"(.ctor {Cert.var c} {vtermExpr v})"
  | .const c => s!"(.const {Cert.var c})"
  | .payload c v => s!"(.payload {Cert.var c} {vtermExpr v})"
  | .record l => s!"(.record {vtermExpr l})"
  | .field i v => s!"(.field {i} {vtermExpr v})"
  | .setField i v w => s!"(.setField {i} {vtermExpr v} {vtermExpr w})"

/-- The store term `s` of a formula as a Lean term of type `Formula.STerm`. -/
def stermExpr : Formula.STerm → String
  | .init => ".init"
  | .tmp i => s!"(.tmp {i})"
  | .after s o => s!"(.after {stermExpr s} {opExpr o})"

/-- The formula `p` as a Lean term of type `Formula`. -/
def formulaExpr : Formula → String
  | .tt => ".tt"
  | .ff => ".ff"
  | .bvar x => s!"(.bvar {Cert.var x})"
  | .eq a b => s!"(.eq {termExpr a} {termExpr b})"
  | .le a b => s!"(.le {termExpr a} {termExpr b})"
  | .lt a b => s!"(.lt {termExpr a} {termExpr b})"
  | .isList v => s!"(.isList {vtermExpr v})"
  | .isInt v => s!"(.isInt {vtermExpr v})"
  | .ok s o => s!"(.ok {stermExpr s} {opExpr o})"
  | .gives s o v => s!"(.gives {stermExpr s} {opExpr o} {vtermExpr v})"
  | .isCtor v => s!"(.isCtor {vtermExpr v})"
  | .vok o => s!"(.vok {vopExpr o})"
  | .vgives o v => s!"(.vgives {vopExpr o} {vtermExpr v})"
  | .veq a b => s!"(.veq {vtermExpr a} {vtermExpr b})"
  | .not p => s!"(.not {formulaExpr p})"
  | .and p q => s!"(.and {formulaExpr p} {formulaExpr q})"
  | .or p q => s!"(.or {formulaExpr p} {formulaExpr q})"
  | .imp p q => s!"(.imp {formulaExpr p} {formulaExpr q})"
  | .iff p q => s!"(.iff {formulaExpr p} {formulaExpr q})"
  | .allInt x p => s!"(.allInt {Cert.var x} {formulaExpr p})"
  | .exInt x p => s!"(.exInt {Cert.var x} {formulaExpr p})"
  | .allBool x p => s!"(.allBool {Cert.var x} {formulaExpr p})"
  | .exBool x p => s!"(.exBool {Cert.var x} {formulaExpr p})"

  | .appS k ss ts =>
    s!"(.appS {k} [{", ".intercalate (ss.map stermExpr)}] [{", ".intercalate (ts.map vtermExpr)}])"
  | .seq a b => s!"(.seq {stermExpr a} {stermExpr b})"

  | .forallInt h p => s!"(.forallInt {formulaExpr h} {formulaExpr p})"
  | .forallVal h p => s!"(.forallVal {formulaExpr h} {formulaExpr p})"
  | .forallStore h p => s!"(.forallStore {formulaExpr h} {formulaExpr p})"

/-- The formula `p` as a Lean `Prop`, as `Vc.vc_body` reads it. `k` numbered integers are
    bound around `p`. `spred j ss ts` is the text of the predicate `j` of `spreds` on the
    stores `ss` and the terms `ts`. `none` for the formulas that `vc` doesn't give. -/
def formulaProp (spred : Nat → List Formula.STerm → List Formula.VTerm → Option String)
    (k : Nat) : Formula → Option String
  | .tt => "True"
  | .ff => "False"
  | .eq a b => s!"({formulaTerm a} = {formulaTerm b})"
  | .le a b => s!"({formulaTerm a} ≤ {formulaTerm b})"
  | .lt a b => s!"({formulaTerm a} < {formulaTerm b})"
  | .isList v => s!"(Value.isProperList {formulaVTerm v} = true)"
  | .isInt v => s!"(Value.isInt {formulaVTerm v} = true)"
  | .ok s o => s!"(Outcome.isOk {opOutcome s o} = true)"
  | .gives s o v => s!"({opOutcome s o} = .ok {formulaVTerm v})"
  | .isCtor v => s!"(Value.isCtor {formulaVTerm v} = true)"
  | .vok o => s!"(Outcome.isOk {vopOutcome o} = true)"
  | .vgives o v => s!"({vopOutcome o} = .ok {formulaVTerm v})"
  | .veq a b => s!"({formulaVTerm a} = {formulaVTerm b})"
  | .not p => return s!"(¬ {← formulaProp spred k p})"
  | .and p q => return s!"({← formulaProp spred k p} ∧ {← formulaProp spred k q})"
  | .or p q => return s!"({← formulaProp spred k p} ∨ {← formulaProp spred k q})"
  | .imp p q => return s!"({← formulaProp spred k p} → {← formulaProp spred k q})"
  | .iff p q => return s!"({← formulaProp spred k p} ↔ {← formulaProp spred k q})"
  | .forallInt h p => do
    let h ← formulaProp spred (k + 1) h
    return s!"(∀ t{k} : Int, {h} → {← formulaProp spred (k + 1) p})"
  | .forallVal h p => do
    let h ← formulaProp spred (k + 1) h
    return s!"(∀ t{k} : Value, {h} → {← formulaProp spred (k + 1) p})"

  | .appS j ss ts =>
    spred j ss ts
  | .seq a b => s!"({formulaSTerm a} = {formulaSTerm b})"
  | .forallStore h p => do
    let h ← formulaProp spred (k + 1) h
    return s!"(∀ t{k} : Store, {h} → {← formulaProp spred (k + 1) p})"
  | _ => none

/-- The parameters and the contract with types of `fn`, if `fn` is a function on integers:
    its parameters and its result are integers, and there are no global variables. With
    `lists`, a parameter can also be a list. With `units`, a parameter can be `_` (`()`),
    and the result `()`. With `bools`, a parameter or the result can be a boolean. With
    `globals`, there can be global variables. -/
def intSig (st : State) (fn : Fn) (lists units bools globals records : Bool := false) :
    Option (List Var × Spec) := do
  let (rest, inner) := splitLams fn.body
  let xs := fn.x :: rest
  let sp := typedSpec fn.sp xs fn.info.params fn.info.result
  let kinds := sp.kindOf
  let ok (k : Kind) : Bool := k == .int || bools && k == .bool
  let ints := xs.all fun x =>
    units && x.anonymous ||
      (ok (kinds x) || lists && (kinds x).isList || records && (kinds x).isRecord) && !x.anonymous
  let void := givesUnit inner
  let okRes := ok (kinds sp.result) || records && (kinds sp.result).isRecord
  guard (ints && (okRes && !void || units && void) && (globals || st.globals.isEmpty))
  return (xs, sp)

/-- Lean patterns for the lists of `n` integers that aren't `n` long. -/
def otherLengths (n : Nat) : String :=
  let shorter := (List.range n).map fun k => "[" ++ ", ".intercalate (List.replicate k "_") ++ "]"
  let longer := String.join (List.replicate (n + 1) "_ :: ") ++ "_"
  " | ".intercalate (shorter ++ [longer])

/-- A loop, for a proof by `vc` (`loopSt`). -/
structure Loop where
  /-- The function `%loop` of the loop. -/
  ln : Var
  /-- The names outside the loop that its contract reads. -/
  ys : List Var
  /-- The parameters of the loop. -/
  lps : List Var
  /-- What each parameter holds: an integer or a record. -/
  ks : List Vc.ParamKind
  /-- The name of the result in the `ensures`. -/
  result : Var
  kinds : Var → Kind
  /-- The precondition: the `requires` that the loop keeps, and the invariants. -/
  pre : List Term
  /-- The postcondition: the `ensures` of the function around the loop. -/
  post : List Term
  /-- The names outside the loop that the precondition reads. -/
  outerPre : List Var
  /-- The names outside the loop that the postcondition reads. -/
  outerPost : List Var
  /-- The global variables. -/
  globals : List Global := []
  /-- The kind of the result. -/
  res : Vc.ResKind := .value

/-- The loop `(ln, x, lb)` of a function with the global variables `gs` and the contract `sp`
    (with types). Its parameters are integers, records or `_`. The names outside the loop
    that its contract reads are integers. `inner`: the body of the function. -/
def loopSt (sp : Spec) (info : ItemInfo) (inner : Expr) (gs : List Global) (ln x : Var)
    (lb : Expr) : Option Loop := do
  let (lps, lsp, inv) := loopInputs sp info ln x lb
  let p := loopParts lps lsp inv (givesUnit inner) (gs.map (·.var))
  let kinds := lsp.kindOf inv
  let ys := (p.outerPre ++ p.outerPost).eraseDups
  guard (ys.all (fun y => kinds y == .int && !y.anonymous) &&
    lps.all fun y => y.anonymous || kinds y == .int || (kinds y).isRecord)
  let ks := lps.map fun y => if !y.anonymous && kinds y == .int then .int else .val
  let res := if p.named then resKindOf (kinds lsp.result) else .value
  return { ln, ys, lps, ks, result := lsp.result, kinds, pre := p.requires ++ inv,
           post := lsp.ensuresTerms, outerPre := p.outerPre, outerPost := p.outerPost,
           globals := gs, res }

/-- The kinds `ks` of the parameters of a function, as a Lean term. -/
def kindsTerm (ks : List Vc.ParamKind) : String :=
  "[" ++ ", ".intercalate (ks.map fun | .int => ".int" | .val => ".val") ++ "]"

/-- The functions `locals` defined by `let rec`, as a Lean term: for each one, its name, the
    number of its contract, the outer names that it reads, the kinds of its parameters, and
    the kind of its result. -/
def localsTerm (locals : List (Var × Vc.LocalFn)) : String :=
  "[" ++ ", ".intercalate (locals.map fun (ln, l) =>
    s!"({Cert.var ln}, ⟨{l.spec}, [{", ".intercalate (l.outer.map Cert.var)}], {kindsTerm l.kinds}, {resKindTerm l.res}⟩)") ++ "]"

/-- The Lean name of the contract of the loop `l`. -/
def Loop.name (l : Loop) : String := s!"loop{l.ln.id}"

/-- The contracts of the loops, as the elements of `lspecs`. -/
def lspecsTerm (loops : List Loop) : String :=
  ", ".intercalate (loops.map fun l => s!"{l.name}_sspec")

/-- The definitions to unfold for the contracts on the store of the loops: `loopN_sspec`,
    `contracts`, where they are read, and the lemmas for the arguments, the result and the
    names outside the loop. -/
def loopStSimps (contracts : String) (loops : List Loop) : String :=
  if loops.isEmpty then "" else
    String.join (loops.map (s!", {·.name}_sspec")) ++
      s!", Vc.StoreSpec.ofContract, Vc.splitEnv, {contracts}" ++
      ", List.dropLast_cons₂, List.dropLast_singleton, List.getLast?_cons_cons, " ++
      "List.getLast?_singleton, Option.getD_some, List.lookup, Var.mk_beq_mk, " ++
      "beq_self_eq_true, Bool.and_self"

/-- The proof of `LocalSpecsOk` for the loops. -/
def localsOk (loops : List Loop) : String :=
  if loops.isEmpty then "trivial" else "(by exact ⟨" ++ ", ".intercalate
    (loops.map (s!"⟨by decide, _, rfl, {·.name}_link⟩") ++ ["trivial"]) ++ "⟩)"

/-- `loopN_sspec`, the contract of the loop `l` in `contracts` as a `Vc.StoreSpec`, and
    `loopN_link`. `owner`: the function around the loop. -/
def loopStDef (contracts owner : String) (l : Loop) : String :=
  let c := s!"{contracts} {Cert.var l.ln}"
  let ys := "[" ++ ", ".intercalate (l.ys.map Cert.var) ++ "]"
  -- the contract reads the environment only at `l.ys`, whose values are `o0`, `o1`, ...
  let os := (List.range l.ys.length).map (s!"o{·}")
  let hos := (List.range l.ys.length).map (s!"ho{·}")
  let env := if l.ys.isEmpty then "fun _ _ _ => rfl" else s!"fun E os h => by
    match os, h with
    | [{", ".intercalate os}], ⟨{", ".intercalate (hos ++ ["_"])}⟩ =>
      simp only [{", ".intercalate hos}, List.map, List.zip, List.zipWith, List.lookup, Var.mk_beq_mk]
      rfl
    | {" | ".intercalate ((otherLengths l.ys.length).splitOn " | " |>.map (· ++ ", h"))} =>
      exact absurd (Vc.Lookups.length h) (by simp)"
  let args := argNames l.lps
  -- the parameters have their kinds: `⟨_, hI⟩` for an integer, from its equation `hI`
  let holds := (args.zip l.ks).map fun
    | (a, .int) => s!"⟨_, h{a}⟩"
    | (_, .val) => "trivial"
  -- the names that `pre` binds (one per field of a record), then the cells of the globals
  let names := (l.lps.filter (!·.anonymous)).flatMap fun y => kindNames (leanName y) (l.kinds y)
  let unders := List.replicate (names.length + l.outerPre.length + 2 * l.globals.length) "_"
  -- the result has the kind `l.res`, as `post` says
  let gives := if l.res == .value then "exact fun _ => trivial" else
    "intro _ vs μ v μ' h\n    simp only [Vc.ResKind.Fits] at h ⊢\n    grind"
  s!"/-- The contract on the store of a loop of {owner}, for the proof by `vc`: the contract
    in `{contracts}`. -/
def {l.name}_sspec : Vc.StoreSpec := Vc.StoreSpec.ofContract {c} {ys}

/-- `{l.name}_sspec` says what the contract of the loop says. -/
theorem {l.name}_link :
    {l.name}_sspec.LocalLink {c} {ys} {kindsTerm l.ks} {resKindTerm l.res} := by
  refine Vc.StoreSpec.ofContract_link rfl ({env}) (fun _ vs _ h => ?_) ?_
  · match vs with
    | [{", ".intercalate args}] =>
      obtain ⟨{", ".intercalate (unders ++ args.map (s!"h{·}") ++ ["_"])}⟩ := h
      exact ⟨{", ".intercalate (holds ++ ["trivial"])}⟩
    | {otherLengths args.length} => exact h.elim
  · {gives}

"

/-- The contract of the loop `l` (`loopStDef`). `f`: the function around the loop, `none` in
    a top-level expression. -/
def loopSpecDef (contracts : String) (f : Option Var) (l : Loop) : String :=
  loopStDef contracts (match f with | some f => s!"`{f}`" | none => "a top-level expression") l

/-- The functions `fs` of `Γ` that a formula calls, as a Lean term. -/
def fsTerm (fs : List (Var × Option Nat)) : String :=
  ", ".intercalate (fs.map fun (g, o) =>
    s!"({Cert.var g}, {match o with | some k => s!"some {k}" | none => "none"})")

/-- Type predicates and list lengths, unfolded for `omega`. -/
def typePreds : String :=
  "isSInt, isUInt, isSInt8, isSInt16, isSInt32, isSInt64, isUInt8, isUInt16, " ++
    "isUInt32, isUInt64, Value.length, Value.lengthNat"

/-- With global variables: the functions of `fns`, with their number of parameters if
    `called` has them. -/
def stFuns (st : State) (fns called : List Var) : List (Var × Option Nat) :=
  fns.map fun g => (g, if called.contains g then (st.stSpecs.lookup g).map (·.xs.length) else none)

/-- With global variables: the proof of `NamesOk` for `fs`. -/
def stNamesOk (fs : List (Var × Option Nat)) : String :=
  ", ".intercalate ((fs.map fun (_, o) =>
    if o.isSome then "rfl, ⟨rfl, rfl⟩" else "rfl, trivial") ++ ["trivial"])

/-- With global variables: the kind of the result of each function of `fs`. A function that
    the formula doesn't call gives a value. -/
def stVals (st : State) (fs : List (Var × Option Nat)) : List Vc.ResKind :=
  fs.map fun (g, o) => if o.isSome then ((st.stSpecs.lookup g).map (·.resKind)).getD .value
    else .value

/-- `vals` as a Lean term. -/
def valsTerm (vals : List Vc.ResKind) : String :=
  "[" ++ ", ".intercalate (vals.map resKindTerm) ++ "]"

/-- The proof of `GivesOk` for the functions `fs` and the kinds `vals`: `f_gives` for an
    integer or a boolean result. -/
def givesOk (fs : List (Var × Option Nat)) (vals : List Vc.ResKind) : String :=
  if fs.isEmpty then "(by trivial)" else
  "(by exact ⟨" ++ ", ".intercalate (((fs.zip vals).map fun ((g, _), k) =>
    if k == .value then "trivial" else s!"{declName g}_gives") ++ ["trivial"]) ++ "⟩)"

/-- The contracts `f_spec` of the functions of `fs` that the formula calls, for `simp`. -/
def calleeSpecs (fs : List (Var × Option Nat)) : String :=
  String.join (fs.filterMap fun (g, o) => o.map fun _ => s!", {declName g}_spec")

/-- The lemmas that match a contract with its arguments and its result, for `simp`: the
    equations `.int x = .int t` give `x`, and the facts of the lists are computed. -/
def contractSimps : String :=
  ", Value.int.injEq, Value.bool.injEq, Option.some.injEq, exists_and_left, exists_eq_left, " ++
    "exists_eq_left', true_implies, Value.isProperList, Value.allInts, Bool.and_eq_true"

/-- The predicate `j + 1` of `spreds` on the stores `ss` and the values `vs`: the precondition
    (`j` even) or the postcondition (`j` odd) of the function `fns[j / 2]`, then of the loops
    `loops`. The contract of a function is `f_spec` itself. -/
def calleeSpred (st : State) (fns : List Var) (j : Nat) (ss : List Formula.STerm)
    (vs : List Formula.VTerm) (loops : List Loop := []) : Option String := do
  if fns.length ≤ j / 2 then
    let l ← loops[j / 2 - fns.length]?
    let vs := "[" ++ ", ".intercalate (vs.map formulaVTerm) ++ "]"
    let ss := " ".intercalate (ss.map fun s => s!"({formulaSTerm s})")
    return s!"({l.name}_sspec.{if j % 2 == 0 then "pre" else "post"} {ss} {vs})"
  let g ← fns[j / 2]?
  let _ ← st.stSpecs.lookup g
  let args (vs : List Formula.VTerm) := "[" ++ ", ".intercalate (vs.map formulaVTerm) ++ "]"
  let spec := s!"{declName g}_spec"
  if j % 2 == 0 then
    let [μ] := ss | none
    some s!"({spec}.pre {args vs} ({formulaSTerm μ}))"
  else
    let [μ, μ'] := ss | none
    let res := formulaVTerm (vs.getLast?.getD .unit)
    some s!"({spec}.post {args vs.dropLast} ({formulaSTerm μ}) {res} ({formulaSTerm μ'}))"

/-- What `vc` reads for the body `e` of a function or of a top-level expression. -/
structure VcCtx where
  /-- The loops of `e`. Their contracts come after those of the functions. -/
  loops : List Loop
  /-- The loops, as `vc` sees them. -/
  locals : List (Var × Vc.LocalFn)
  /-- The functions with a contract, with their number of parameters if `e` calls them. -/
  fs : List (Var × Option Nat)
  /-- The kind of the result of each function of `fs`. -/
  vals : List Vc.ResKind
  /-- The functions of `fs`, as `gen` reads them. -/
  tfs : List (Var × Option Vc.Callable)

/-- The `VcCtx` of the body `e`, whose parameters are `xs`, in the formula `σ`. `fns`: the
    functions with a contract. `none` if `vc` doesn't cover `e`. -/
def vcCtx (st : State) (fns xs : List Var) (sp : Spec) (info : ItemInfo) (e : Expr)
    (σ : List (Var × Vc.SVal)) : Option VcCtx := do
  let loops ← (cLoops (info.loops.map (·.1)) e).mapM fun (ln, x, lb) =>
    loopSt sp info e st.globals ln x lb
  let locals := loops.zipIdx.map fun (l, k) => (l.ln,
    { spec := fns.length + k, outer := l.ys, kinds := l.ks, res := l.res : Vc.LocalFn })
  let fs := stFuns st fns (freeNames xs e)
  let vals := stVals st fs
  let tfs := Vc.topFuns 0 fs vals
  guard (Vc.gen locals tfs σ 0 .init e).isSome
  return ⟨loops, locals, fs, vals, tfs⟩

/-- The predicate `j` of `spreds` on the stores `ss` and the values `vs`: `post0 ss vs` for
    the postcondition `0`, else the contract of a function of `fns` or of a loop. -/
def VcCtx.spred (c : VcCtx) (st : State) (fns : List Var)
    (post0 : List Formula.STerm → List Formula.VTerm → Option String) (j : Nat)
    (ss : List Formula.STerm) (vs : List Formula.VTerm) : Option String :=
  match j with
  | 0 => post0 ss vs
  | j + 1 => calleeSpred st fns j ss vs c.loops

/-- The arguments of `Vc.vc_body` and `Vc.vc_body_unit` for the functions and the loops. -/
def VcCtx.funArgs (c : VcCtx) : String :=
  s!"[{fsTerm c.fs}] {valsTerm c.vals} [{lspecsTerm c.loops}] {localsTerm c.locals}"

/-- The arguments of `Vc.vc_body` and `Vc.vc_body_unit` from the formula `f` to the proof of
    `LocalSpecsOk`. Without functions `NamesOk` is `True`. -/
def VcCtx.proofArgs (c : VcCtx) (f : Formula) : String :=
  let namesOk := if c.fs.isEmpty then "(by trivial)" else s!"(by exact ⟨{stNamesOk c.fs}⟩)"
  s!"{formulaExpr f}
    (by decide +kernel) rfl rfl rfl rfl {namesOk} {givesOk c.fs c.vals} {localsOk c.loops}"

/-- The lemmas for `simp` after `kernel_show`: the types, the contracts of the loops and of
    the functions, and the lemmas on the contracts. -/
def VcCtx.simps (c : VcCtx) (st : State) : String :=
  s!"{typePreds}{loopStSimps st.contracts c.loops}{calleeSpecs c.fs}{contractSimps}"

/-- The proof of `f_body` by `Vc.vc_body`. `fns`: the functions with a contract. Also
    gives the definitions that the proof needs before the theorem (the contracts of the
    loops). -/
def vcProof (st : State) (fn : Fn) (fns : List Var) : Option (String × String) := do
  let inner := (splitLams fn.body).2
  let (xs, sp) ← intSig st fn (lists := true) (units := true) (bools := true) (globals := true)
    (records := true)
  let gs := st.globals
  let kinds := sp.kindOf
  let isList (x : Var) : Bool := (kinds x).isList
  let isRecord (x : Var) : Bool := (kinds x).isRecord
  -- a `void` function: its result is `()`, and `ensures` doesn't name it
  let void := givesUnit inner
  let ints := xs.filter fun x => !isList x && !isRecord x && !x.anonymous && kinds x != .bool
  -- the top-level integers that the body reads: integer names whose value the proof gives
  let consts := ((freeNames xs inner).filterMap fun y => (st.consts.lookup y).map (y, ·)).eraseDups
  let ints := ints ++ consts.map (·.1)
  -- a list or a record parameter is a value in the formula
  let lists := xs.filter isList ++ xs.filter isRecord
  let bools := xs.filter (kinds · == .bool)
  let σ := Vc.params ints lists bools (gs.map fun g => (g.var, g.loc))
  let c ← vcCtx st fns xs sp fn.info inner σ
  let intRes := kinds sp.result == .int
  let f := Formula.simplify <|
    if void then Vc.vc c.locals c.tfs σ 0 inner fun st _ => Vc.stPost [] st
    else Vc.vc c.locals c.tfs σ 0 inner Vc.resultPost intRes
  -- a boolean parameter `b` is the `Bool` `b_b` in the proof, and the `Int` `b` in the formula
  let boolName (b : Var) : String := nameWith (leanName b) "_b"
  let boolSub (y : Var) : Option String := if bools.contains y then some (boolName y) else none
  -- the result `r`: its names (`r`, or `r_0`, `r_1`, ... for the fields of a record), and
  -- what its type says
  let r := leanName sp.result
  let resFields := if void then [] else (kindNames r (kinds sp.result)).map (·.1)
  let resFacts := recordFacts r (kinds sp.result)
  -- the postcondition on the store `s` at the end, as in `funSpec`
  let ws := writes st.fnWrites fn.body
  let (cellsPost, gtypes) := globalCells gs .after
  let fr := frame gs ws
  let postSt (s : StoreRef) : String :=
    let (cells, _) := globalCells gs s
    (if gs.isEmpty then "" else s!"∃ {" ".intercalate (gs.map fun g => binder (kinds g.var) g.var)}, ") ++
      " ∧ ".intercalate (cells ++ frame gs ws .before s ++ [conj kinds (gtypes ++ sp.ensuresTerms) boolSub])
  -- the postcondition on the result value `t` and the store `s`, as in `funSpec`
  let postV (t : String) (s : StoreRef) : String :=
    s!"∃ {binder (kinds sp.result) sp.result}, " ++ " ∧ ".intercalate
      ([s!"{t} = {kindValue r (kinds sp.result)}"] ++ resFacts ++ [postSt s])
  -- the postcondition, the predicate `0` of `spreds`
  let post0 (ss : List Formula.STerm) (vs : List Formula.VTerm) : Option String :=
    match ss, vs with
    | [s], [v] => some s!"({postV (formulaVTerm v) (.term s)})"
    | [s], [] => some s!"({postSt (.term s)})"
    | _, _ => none
  let goal ← formulaProp (c.spred st fns post0) 0 f
  -- the argument of a record parameter `p` is named `p`, and its equation `p = .record ...` stays
  let (vs, hs) := argVars xs
  let vs := (xs.zip vs).map fun (x, v) => if isRecord x then leanName x else v
  -- a record parameter has a name for each field
  let names := (xs.filter (!·.anonymous)).flatMap fun x =>
    if bools.contains x then [boolName x]
    else if isRecord x then (kindNames (leanName x) (kinds x)).map (·.1) else [leanName x]
  -- the facts of the types of the fields, such as `isSInt32 p_0`, named `hr0`, `hr1`, ...
  let hrs := ((xs.filter isRecord).flatMap fun x => recordFacts (leanName x) (kinds x)).zipIdx.map
    (s!"hr{·.2}")
  -- a list parameter `l` also has its fact `l.isProperList = true` (`listFacts`), named `hl0`, `hl1`, ...
  let listFacts := (xs.zip hs).map fun (x, h) => if isList x then [h, "hl" ++ h.drop 3] else [h]
  -- an integer parameter: its argument is `.int n`, and `subst` removes the argument. A list
  -- parameter: `subst` removes the argument, and keeps the name of the list.
  let substs := (xs.zip (vs.zip hs)).filterMap fun (x, v, h) =>
    if isRecord x then none else some (if isList x then v else h)
  -- the facts of the types of the fields of a record result, named `hq0`, `hq1`, ...
  let hqs := (List.range resFacts.length).map (s!"hq{·}")
  -- `post` gives the `post` of the contract: the arguments are the parameters, and the result
  -- is `hres : v = .int r`
  let rfls := ", ".intercalate (((xs.zip hs).flatMap fun (x, h) =>
    if isList x then ["rfl", "hl" ++ h.drop 3] else if isRecord x then [h] else ["rfl"]) ++
    (if void then [] else ["hres"]) ++ hrs ++ hqs)
  -- with global variables: the values `w0`, `w1`, ... of the globals at the end, and the facts
  -- `hc0`, `hc1`, ... on their cells and `hf0`, `hf1`, ... on those that the body doesn't write
  let wNames := (List.range gs.length).map (s!"w{·}")
  let hcs := (List.range cellsPost.length).map (s!"hc{·}")
  let hfs := (List.range fr.length).map (s!"hf{·}")
  let hK := (names ++ resFields ++ wNames).foldr (fun n acc => s!".intro {n} ({acc})")
    s!"⟨{", ".intercalate (hcs ++ hfs ++ [rfls, "h"])}⟩"
  let hPost := match (if void then [] else resFields ++ ["hres"] ++ hqs) ++ wNames ++ hcs ++ hfs with
    | [] => "h"
    | ns => s!"⟨{", ".intercalate (ns ++ ["h"])}⟩"
  let (lemma, postArg, intArg) := if void then
      ("vc_body_unit", s!"(fun μ' : Store => {postSt .after})", "")
    else
      let v := nameWith r "_v"
      ("vc_body", s!"(fun ({v} : Value) (μ' : Store) => {postV v .after})", s!" {intRes}")
  -- the global variables and their addresses, and their equations `hg0`, `hg1`, ... in `pre`
  let gsArg := ", ".intercalate (gs.map fun g => s!"({Cert.var g.var}, {g.loc})")
  let hgs := (List.range gs.length).map (s!"hg{·}")
  -- the `Int` of a boolean parameter is `1` or `0`. A top-level integer is its value.
  let lets := String.join (bools.map fun b =>
    s!"let {leanName b} : Int := (if {boolName b} then 1 else 0); ") ++
    String.join (consts.map fun (c, k) => s!"let {leanName c} : Int := ({k}); ")
  let cases := String.join (bools.map (s!"\n  all_goals cases {boolName ·}"))
  let boolSimps := if bools.isEmpty && kinds sp.result != .bool then "" else
    ", ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq"
  return (String.join (c.loops.map (loopSpecDef st.contracts (some fn.f))), s!"  intro {" ".intercalate vs} μ ⟨{", ".intercalate (names ++ gs.map (leanName ·.var) ++ hgs ++ listFacts.flatten ++ hrs)}, hpre⟩{
    if substs.isEmpty then "" else s!"\n  subst {" ".intercalate substs}"}
  apply Vc.{lemma} [{", ".intercalate (ints.map Cert.var)}] [{", ".intercalate (lists.map Cert.var)}] [{", ".intercalate (bools.map Cert.var)}] [{gsArg}]
    {postArg}
    {c.funArgs}{intArg}
    {c.proofArgs f}
    (fun _ _ {hPost} => {hK})
  kernel_show ({lets}{goal}){cases}
  all_goals try simp only [{c.simps st}{boolSimps}] at {" ".intercalate ("hpre" :: hrs)} ⊢
  all_goals split_omega")

/-- The store `μ` as a Lean term, if each of its values is an integer, a boolean, `()` or a
    ref. -/
def storeTerm (μ : Store) : Option String := do
  let cells ← μ.mapM fun vs => do
    let ts ← vs.mapM valueTerm
    pure ("[" ++ ", ".intercalate ts ++ "]")
  pure ("[" ++ ", ".intercalate cells ++ "]")

/-- The proof of `topi_wp` by `Vc.vc_body_unit`, and the definitions that it needs before
    the theorem (the contracts of the loops). `e` runs from the store `μ₀` if it is given. -/
def vcTop (st : State) (fns : List Var) (e : Expr) (info : ItemInfo) (μ₀ : Option Store) :
    Option (String × String) := do
  let gs := st.globals
  -- the store at the start, if the theorem is on a given store
  let start ← μ₀.mapM storeTerm
  let sp := typedSpec Spec.empty [] info.params info.result
  let σ := Vc.params [] [] [] (gs.map fun g => (g.var, g.loc))
  let c ← vcCtx st fns [] sp info e σ
  let f := Formula.simplify (Vc.vc c.locals c.tfs σ 0 e fun st _ => Vc.stPost [] st)
  -- the postcondition, the predicate `0` of `spreds`, is `True`
  let goal ← formulaProp (c.spred st fns fun _ _ => some "True") 0 f
  let gsArg := ", ".intercalate (gs.map fun g => s!"({Cert.var g.var}, {g.loc})")
  let (gen, subst) := match start with
    | some μt => (s!"  generalize hμ : ({μt} : Store) = μ\n", "\n  subst hμ")
    | none => ("", "")
  return (String.join (c.loops.map (loopSpecDef st.contracts none)),
    s!"{gen}  apply Vc.vc_body_unit [] [] [] [{gsArg}] (fun _ => True) {c.funArgs}
    {c.proofArgs f} (fun _ _ _ => trivial)
  kernel_show {goal}{subst}
  try simp only [{c.simps st}]
  all_goals split_omega")

/-- The theorem `f_body` of `fn`. Its calls assume the contracts of the groups `gs`, the
    first of which has `fn`. `proofs`: tactics by function, else `vcProof`, else
    `unsupported`. -/
def bodyTheorem (proofs : List (Var × String)) (st : State) (fn : Fn) (gs : List (List Var)) :
    String :=
  let (defs, proof) : String × String := match proofs.lookup fn.f with
    | some p => ("", p)
    | none => (vcProof st fn gs.flatten).getD ("", unsupported)
  defs ++ s!"/-- The proof obligation of `{fn.f}`. If the proof fails, write one by hand. -/
theorem {(Thm.body fn.f).text} : {fn.n}_fn.BodyOk {st.contracts} {gamma gs.flatten} := by
{proof}
"

/-- The theorem `f_correct` of `fn`, from the theorems `f_body` of the groups `gs`. -/
def correctTheorem (st : State) (fn : Fn) (gs : List (List Var)) : String :=
  s!"/-- `{fn.f}` meets its contract: every call of `{fn.f}` on arguments that satisfy
    `requires` gives a result that satisfies `ensures`. -/
theorem {(Thm.correct fn.f).text} : {fn.n}_fn.Meets :=
  RecFun.meets_of_verified (S := {st.contracts}) (Γ := {gamma gs.flatten}) {verified gs} (by simp)
"

/-- When Lean can't prove `f_body` for the function `fn`: theorems that check its contract
    part by part, with `RecFun.BodyOkPost`. `f_safe` checks the body with no `ensures`,
    and `f_ensuresi` with only the `i`-th `ensures`. `gs`: as in `bodyTheorem`. -/
def clauseChecks (st : State) (fn : Fn) (gs : List (List Var)) :
    Except String (String × List Check) := do
  let (f, x, body, sp, info) := (fn.f, fn.x, fn.body, fn.sp, fn.info)
  let (rest, inner) := splitLams body
  let xs := x :: rest
  let typed := typedSpec sp xs info.params info.result
  let b : Binding := if fn.recursive then .recFn f x body else .val f (.lam x body)
  let parts := (none, Thm.safe f) :: typed.ensures.zipIdx.map fun (c, i) => (some c, Thm.ensures f (i + 1))
  let mut texts : Array String := #[]
  let mut checks : Array Check := #[]
  for (c, thm) in parts do
    let sp' := { sp with ensures := c.toList }
    -- no type terms for the result: `sp'` has only the `ensures` `c`
    let spec ← funSpec f xs { typedSpec sp' xs info.params none with kinds := typed.kinds }
      (unitResult := givesUnit inner)
      (gs := st.globals) (writes := writes st.fnWrites body)
    -- the loops of `f` check its `ensures`, so they get contracts with only `sp'.ensures`
    let loops := loopContractsDef [.decl b (some sp') { info with result := none }] (thm.text ++ "_loops")
      [st.globals] [st.fnWrites]
    let contracts := if loops.isSome then thm.text ++ "_loops" else st.contracts
    texts := texts ++ loops.toArray
    -- the proof by `vc` of `fn` with the contract `sp'`. The result keeps its kind. The
    -- contracts of its loops go in the namespace `thm`, so each part has its own.
    let resKinds := typed.kinds.filter (·.1 == sp.result)
    let fn' := { fn with sp := { sp' with kinds := resKinds ++ sp'.kinds },
                         info := { info with result := none } }
    let stmt := s!"theorem {thm.text} : {fn.n}_fn.BodyOkPost {contracts} {gamma gs.flatten} ({spec} : FunSpec).post := by"
    match vcProof { st with contracts } fn' gs.flatten with
    | some (defs, proof) =>
      texts := texts.push s!"namespace {thm.text}\n\n{defs}end {thm.text}\n\nopen {thm.text} in\n{stmt}\n{proof}\n"
    | none =>
      texts := texts.push s!"{stmt}\n{unsupported}\n"
    checks := checks.push { thm, fn := f, clause := c }
  return ("\n".intercalate texts.toList, checks.toList)

/-- The text for the top-level expression `e`, the `i`-th one: `topi_wp` and
    `topi_safe`. `e` runs in the environment `env`, and can call the functions with a
    contract defined so far. `e` runs from the store `start` if known. Otherwise `e` assumes and keeps `topi_globals μ`: `μ` holds the globals. `proof`:
    from `vcTop`. -/
def topExpr (st : State) (i : Nat) (e : Expr) (env : String)
    (start : Option Store := none) (proof : Option String := none) : String :=
  let wpName := (Thm.topWp i).text
  let safeName := (Thm.topSafe i).text
  let doc (more : String) := s!"/-- The proof obligation of the top-level expression `{ppExpr e}`. Each call in it must
    get arguments that satisfy `requires`.{more} If the proof fails, write one by hand. -/"
  let verified := s!"(S := {st.contracts}) (Γ := {gamma st.fns}) {verified st.groups}"
  match st.globals.isEmpty, start.bind storeTerm with
  | true, _ =>
    s!"{doc ""}
theorem {wpName} (μ : Store) :
    wp {st.contracts} {gamma st.fns} {Cert.expr e} (fun _ _ => True) {env} μ := by
{proof.getD unsupported}

/-- The top-level expression `{ppExpr e}` runs without error. -/
theorem {safeName} (μ : Store) : Holds {Cert.expr e} (fun _ _ => True) {env} μ :=
  Holds.of_wp {verified} ({wpName} μ)
"
  | false, some μ₀ =>
    s!"{doc " It runs from the store
    that the global variables make."}
theorem {wpName} :
    wp {st.contracts} {gamma st.fns} {Cert.expr e} (fun _ _ => True) {env} {μ₀} := by
{proof.getD unsupported}

/-- The top-level expression `{ppExpr e}` runs without error. -/
theorem {safeName} : Holds {Cert.expr e} (fun _ _ => True) {env} {μ₀} :=
  Holds.of_wp {verified} {wpName}
"
  | false, none =>
    let gvars := st.globals.map (·.var)
    let (cells, gtypes) := globalCells st.globals .before
    let binders := " ".intercalate (gvars.map (s!"({leanName ·} : Int)"))
    let globals := s!"top{i}_globals"
    s!"/-- The global variables hold integers of their types in the store `μ`. -/
def {globals} (μ : Store) : Prop :=
  ∃ {binders}, {" ∧ ".intercalate (cells ++ [conj (fun _ => .int) gtypes])}

{doc ""}
theorem {wpName} (μ : Store) (hμ : {globals} μ) :
    wp {st.contracts} {gamma st.fns} {Cert.expr e} (fun _ μ' => {globals} μ') {env} μ := by
{unsupported}

/-- The top-level expression `{ppExpr e}` runs without error, and keeps the global
    variables. -/
theorem {safeName} (μ : Store) (hμ : {globals} μ) :
    Holds {Cert.expr e} (fun _ μ' => {globals} μ') {env} μ :=
  Holds.of_wp {verified} ({wpName} μ hμ)
"

/-- The free names of the top-level declaration `b`. In `let rec f x = e`, `f` and `x`
    are bound in `e`. -/
def declFreeNames : Binding → List Var
  | .val _ e => freeNames [] e
  | .recFn f x e | .recAnd f x e => freeNames [f, x] e

/-- The functions of `items` without a contract that are called by a top-level expression, by a
    function with a contract or with loop invariants, or by a function of this list. -/
def calledWithoutContract (items : List Item) : List Var :=
  let decls := items.filterMap fun
    | .decl b sp info => some (b, sp.isSome || !info.invariants.isEmpty)
    | .expr _ _ => none
  let tops := items.flatMap fun
    | .expr e _ => freeNames [] e
    | .decl .. => []
  let noContract (y : Var) : Bool := decls.any fun (c, hasC) => c.name == y && !hasC
  -- `called`: the functions found so far. Each step adds the ones that they call.
  let step (called : List Var) : List Var :=
    called ++ ((tops ++ decls.flatMap fun (b, has) =>
      if has || called.contains b.name then declFreeNames b else []).filter fun y =>
        !called.contains y && noContract y).eraseDups
  (decls.foldl (fun called _ => step called) []).eraseDups

/-- The theorems of the group `fns`: all the `f_body`, then all the `f_correct`. With
    `diagnose`, only the `clauseChecks` of its functions. -/
def withTheorems (proofs : List (Var × String)) (diagnose : List Var) (st : State)
    (fns : List Fn) : Except String State := do
  if fns.isEmpty then return st
  let gs := fns.map (·.f) :: st.groups
  let mut st := { st with groups := gs }
  if diagnose.isEmpty then
    let bodies := fns.map fun fn => bodyTheorem proofs st fn gs
    let corrects := fns.map fun fn => correctTheorem st fn gs
    let thms := fns.map (fun fn => Thm.body fn.f) ++ fns.map (fun fn => Thm.correct fn.f)
    return { st with out := st.out ++ (bodies ++ corrects).toArray, thms := st.thms ++ thms.toArray }
  for fn in fns do
    if diagnose.contains fn.f then
      let (text, cs) ← clauseChecks st fn gs
      st := { st with out := st.out.push text, checks := st.checks ++ cs.toArray,
                      thms := st.thms ++ (cs.map (·.thm)).toArray }
  return st

/-- The Lean definition of `b`, in the environment `before`. Gives its value as a Lean term,
    and its `Fn` if it gets a `RecFun`. `gname`: the Lean name of its group. A function of
    `called` (called by a top-level expression or by a function with a contract) gets the empty
    contract. `inferred`: the contracts inferred by the analysis. -/
def define (called inferred : List Var) (st : State) (gname : Option String)
    (before : List (Var × Option String)) (b : Binding) (sp : Option Spec) (info : ItemInfo)
    (sc : Scan) : Except String (State × Option String × Option Fn) := do
  let f := b.name
  let n := declName f
  -- `f` gets a `RecFun`
  let withFn (fn : Fn) (env : String) : Except String (State × Option String × Option Fn) := do
    let text ← fnDef st fn env gname
    let (rest, inner) := splitLams fn.body
    -- its contract, for the calls in `vcProof`
    let xs := fn.x :: rest
    let sp := typedSpec fn.sp xs fn.info.params fn.info.result
    let c : StSpec :=
      { f := fn.f, xs, sp, unitResult := givesUnit inner, writes := writes st.fnWrites fn.body }
    let (stSpecs, gives) :=
      match c.check st.globals with
      | .ok () => ((fn.f, c) :: st.stSpecs, givesLemma c st.globals)
      | .error _ => (st.stSpecs, "")
    return ({ st with out := st.out.push (text ++ gives), stSpecs },
      some s!"{n}_fn.clos", some fn)
  -- the function: whether it can call itself, its parameter, and its body
  let fnInfo : Option (Bool × Var × Expr) := match b with
    | .recFn _ x body | .recAnd _ x body => some (true, x, body)
    | .val _ (.lam x body) => some (false, x, body)
    | .val _ _ => none
  match fnInfo, sp with
  | none, some _ => throw s!"`{f}` has a contract but isn't a function"
  | none, none => return (st, sc.value.bind valueTerm, none)
  | some (recursive, x, body), sp =>
    match envTerm before, sp with
    | .error y, some _ =>
      let before := if y.anonymous then "an expression `;; ...` comes before it"
        else s!"`{y}`, defined before it, isn't a function"
      throw s!"`{f}` has a contract, but {before}: not supported yet"
    | .error _, none => return (st, none, none)
    | .ok env, some sp =>
      withFn { n, f, recursive, x, body, sp, inferred := inferred.contains f, info }
        env
    | .ok env, none =>
      if called.contains f || !info.invariants.isEmpty then
        withFn { n, f, recursive, x, body, sp := Spec.empty, empty := true, info } env
      else
        -- the group of the closure: the group of `let rec ... and ...`, or the function
        -- itself if it is recursive
        let group : String := match gname, recursive with
          | some g, _ => g
          | none, true => s!"[({Cert.var f}, {Cert.var x}, {Cert.expr body})]"
          | none, false => "[]"
        let text := s!"/-- `{f}`, which has no contract. -/
def {n}_val : Value := .clos {group} {Cert.var x} {Cert.expr body} {env}
"
        return ({ st with out := st.out.push text },
          some s!"{n}_val", none)

/-- `prove` on one top-level item, outside a group. `called`, `inferred`: see `define`. -/
def item (proofs : List (Var × String)) (called inferred : List Var) (diagnose : List Var)
    (st : State) : Item × Scan → Except String State
  | (.expr e info, sc) =>
    let st := { st with globals := sc.globals, fnWrites := sc.fnWrites }
    let i := st.exprs + 1
    let st' := { st with env := (Var.wild, none) :: st.env, exprs := i }
    -- an expression without loop invariants before the functions with a contract, or
    -- an expression after a name that isn't a function, gets no proof obligation. Nor does
    -- an expression in a file of `clauseChecks`.
    match st.fns.isEmpty && info.invariants.isEmpty || !diagnose.isEmpty, envTerm st.env with
    | false, .ok env =>
      -- without global variables, the theorem is on any store
      let vt := if st.globals.isEmpty then vcTop st st.fns e info none
        else sc.store.bind (vcTop st st.fns e info ∘ some)
      let proof := vt.map (·.2)
      -- the contracts of the loops of `e`
      let loopSpecs := (vt.map (·.1)).toList.filter (!·.isEmpty)
      let text := topExpr st i e env sc.store proof
      return { st' with out := (st'.out ++ loopSpecs.toArray).push text,
                         thms := st'.thms ++ #[.topWp i, .topSafe i] }
    | _, _ => return st'
  | (.decl b sp info, sc) => do
    let st := { st with globals := sc.globals, fnWrites := sc.fnWrites }
    let (st, v, fn) ← define called inferred st none st.env b sp info sc
    let st ← withTheorems proofs diagnose st fn.toList
    let consts := match sc.value with
      | some (.int k) => (b.name, k) :: st.consts
      | _ => st.consts
    return { st with env := (b.name, v) :: st.env, consts }

/-- `prove` on a group `let rec ... and ...`: `f_group`, the definitions, then the theorems. -/
def group (proofs : List (Var × String)) (called inferred : List Var) (diagnose : List Var)
    (st : State) (items : List (Item × Scan)) : Except String State := do
  let fs : Group := items.filterMap fun
    | (.decl (.recAnd f x b) _ _, _) | (.decl (.recFn f x b) _ _, _) => some (f, x, b)
    | _ => none
  let some (f₀, _, _) := fs.head? | return st
  let gname := declName f₀ ++ "_group"
  let names := " and ".intercalate (fs.map fun (f, _, _) => toString f)
  let text := s!"/-- The functions of `let rec {names}`: the name, the parameter and the
    body of each one. -/
def {gname} : Group := [
  {",\n  ".intercalate (fs.map fun (f, x, b) => s!"({Cert.var f}, {Cert.var x}, {Cert.expr b})")}]
"
  let before := st.env
  let mut st := { st with out := st.out.push text }
  -- the values of the functions, and their `Fn`s, in order
  let mut vals : List (Var × Option String) := []
  let mut fns : List Fn := []
  for (i, sc) in items do
    if let .decl b sp info := i then
      st := { st with globals := sc.globals, fnWrites := sc.fnWrites }
      let (st', v, fn) ← define called inferred st (some gname) before b sp info sc
      st := st'
      vals := vals ++ [(b.name, v)]
      fns := fns ++ fn.toList
  st ← withTheorems proofs diagnose st fns
  return { st with env := vals ++ before }

/-- A top-level item, or the items of a group `let rec ... and ...`, with their `Scan`. -/
inductive Block where
  | one : Item × Scan → Block
  | group : List (Item × Scan) → Block

/-- `items` split into blocks. A group is a run of `.recAnd`, then the `.recFn` that ends it. -/
partial def blocks (items : List (Item × Scan)) : List Block :=
  match items with
  | [] => []
  | (.decl (.recAnd ..) _ _, _) :: _ =>
    let n := (items.takeWhile fun
      | (.decl (.recAnd ..) _ _, _) => true
      | _ => false).length + 1
    .group (items.take n) :: blocks (items.drop n)
  | i :: rest => .one i :: blocks rest

/-- The Lean file that `diva prove` writes: its text, its theorems, and the theorems of
    `clauseChecks` in it. -/
structure Output where
  text : String
  thms : List Thm
  checks : List Check

/-- The Lean file for the program whose top-level items are `items`, or why there is
    none. `proofs` gives the proofs of the proof obligations of some functions, as tactics.
    `inferred` are the functions whose contract the analysis inferred. With `diagnose`, some
    functions, the file has instead the `clauseChecks` of these functions, and no other
    theorem. `l` is the language of the program, for the error without contracts. -/
def fileWithChecks (items : List Item) (proofs : List (Var × String) := [])
    (inferred : List Var := []) (diagnose : List Var := [])
    (l : Lang := .diva) : Except String Output := do
  -- the join points of C are copied at their calls: `wp` doesn't go through local functions
  let copy (e : Expr) : Expr := (Inline.expand .all [] [] none [] e default).expr
  let items := items.map fun
    | .decl (.val f e) sp info => .decl (.val f (copy e)) sp info
    | .decl (.recFn f x e) sp info => .decl (.recFn f x (copy e)) sp info
    | .decl (.recAnd f x e) sp info => .decl (.recAnd f x (copy e)) sp info
    | .expr e info => .expr (copy e) info
  -- the contracts of the loops, if a loop has an invariant
  let scans := scan items
  let loopDef := loopContractsDef items (gss := scans.map (·.globals))
    (fnss := scans.map (·.fnWrites))
  let init : State := match loopDef with
    | some d => { out := #[d], contracts := "loopContracts" }
    | none => {}
  let called := calledWithoutContract items
  let step (st : State) : Block → Except String State
    | .one i => item proofs called inferred diagnose st i
    | .group is => group proofs called inferred diagnose st is
  let st ← (blocks (items.zip scans)).foldlM step init
  -- the empty contracts that `calledWithoutContract` gives don't count
  let written := items.any fun | .decl _ sp _ => sp.isSome | .expr .. => false
  if !written && items.all (·.invariants.isEmpty) then
    throw s!"no function has a contract: write one {l.contractPlace}"
  let text := s!"import Diva.Verify.Vc

/-! Written by `diva prove`. For each function `f` with a contract, `f_fn` is the
function, and the theorem `f_correct` states that `f` meets its contract. `f_body` is
the proof obligation of `f`. If its proof fails, write one by hand. -/

open Diva

" ++ "\n".intercalate st.out.toList
  return { text, thms := st.thms.toList, checks := st.checks.toList }

/-- `fileWithChecks` without checks. -/
def file (items : List Item) (proofs : List (Var × String) := [])
    (inferred : List Var := []) (l : Lang := .diva) : Except String Output :=
  fileWithChecks items proofs inferred (l := l)

/-- The theorems of the file `o` whose names are in `names`, such as the names that Lean's
    errors give. Lean gives text: this reads the names back into theorems (`Thm.text`). -/
def Output.named (o : Output) (names : List String) : List Thm :=
  o.thms.filter fun t => names.contains t.text

end Diva.Prove
