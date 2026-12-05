import Diva.Frontend.Loc

/-!
# From the parsed items to one expression

`Item.toExpr` turns the top-level items of a program into one expression, for
`run`, `check` and `opt`. The `requires` of each contract become `assert`s at the
start of the function's body.
-/

namespace Diva

/-- `not e`, as the parser reads it. -/
def notExpr (e : Expr) : Expr := .ite e (.bool false) (.bool true)

/-- The term `t` of a contract as an expression. `ren` renames the names of the
    contract's header to the parameters of the code. `a && b` is `if a then b else false`,
    as the parser reads `&&`, and `a || b` is `if a then true else b`. `length l` is the
    primitive `List.length l`. A global variable `x` of `refs` is `!x`. -/
def Term.toExpr (ren : List (String × String)) (refs : List String := []) : Term → Expr
  | .int n => .int n
  | .bool b => .bool b
  | .var x => match ren.lookup x with
    | some y => .var y
    | none => if refs.contains x then .deref (.var x) else .var x
  | .binop op a b => .binop op (a.toExpr ren refs) (b.toExpr ren refs)
  | .and a b => .ite (a.toExpr ren refs) (b.toExpr ren refs) (.bool false)
  | .or a b => .ite (a.toExpr ren refs) (.bool true) (b.toExpr ren refs)
  | .not a => notExpr (a.toExpr ren refs)
  | .length a => .listLen (a.toExpr ren refs)
  | .inRange t a =>
    let e := a.toExpr ren refs
    .ite (.binop .le (.int t.min) e) (.binop .le e (.int t.max)) (.bool false)

/-- The name of the `let` that checks a `requires` at the start of a function's body:
    `let %requires = assert t in body`. `check` recognises the check by this name, and
    reports it at the call that breaks it (`Report.diagnose`). -/
def requiresMark : String := "%requires"

/-- The condition `e` of a `requires` check, as the contract writes it: `Term.toExpr`
    backwards. `if a then b else false` is `a && b`, and `if a then true else b` is
    `a || b`. `clean` removes the `#n` suffixes of the names. -/
def condText (clean : String → String) : Expr → String
  | .int n => toString n
  | .bool b => toString b
  | .var x => clean x
  | .binop op a b => s!"{inner a (condText clean a)} {ppBinOp op} {inner b (condText clean b)}"
  | .ite a (.bool false) (.bool true) => s!"not {inner a (condText clean a)}"
  | .ite a b (.bool false) => s!"{logic a (condText clean a)} && {logic b (condText clean b)}"
  | .ite a (.bool true) b => s!"{logic a (condText clean a)} || {logic b (condText clean b)}"
  | .listLen a => s!"length {inner a (condText clean a)}"
  | e => clean (ppExpr e)
where
  /-- The text `s` of `e`, inside a larger condition: in parentheses, unless `e` is a
      number, a boolean or a name. -/
  inner (e : Expr) (s : String) : String :=
    match e with
    | .int _ | .bool _ | .var _ => s
    | _ => s!"({s})"
  /-- The text `s` of `e`, as a side of `&&` or `||`: in parentheses if `e` is itself an
      `&&`, an `||` or a `not` (an `if`). -/
  logic (e : Expr) (s : String) : String :=
    match e with
    | .ite .. => s!"({s})"
    | _ => s

/-- `e` with `k` applied inside its leading `fun`s: `fun x -> fun y -> b` gives
    `fun x -> fun y -> k b`. -/
def insideLams (k : Expr → Expr) : Expr → Expr
  | .lam x b => .lam x (insideLams k b)
  | e => k e

/-- The parameters of the leading `fun`s of `e`. -/
def lamParams : Expr → List String
  | .lam x b => x :: lamParams b
  | _ => []

/-- The declaration `b`, where the `requires` of its contract `sp` are checked at the
    start of its body, once all its parameters are given: `requires t` becomes
    `let %requires = assert t in` (`requiresMark`). So in the body, after the checks, the
    precondition holds. A call that breaks the precondition fails, as in Eiffel or SPARK.
    `ensures` isn't checked. `refs` are the global variables (`Item.toExpr`). -/
def Binding.withRequires (b : Binding) (spec : Option Spec) (refs : List String := []) :
    Binding :=
  match spec with
  | none => b
  | some sp =>
    let check (params : List String) (body : Expr) : Expr :=
      let ren := sp.params.zip params
      sp.requires.foldr (fun t e => .letin requiresMark (.assert (t.toExpr ren refs)) e) body
    match b with
    | .val f e => .val f (insideLams (check (lamParams e)) e)
    | .recFn f x e => .recFn f x (insideLams (check (x :: lamParams e)) e)

/-- A program is nested `let`s ending in the value of its last item. The `requires` of
    the contracts are checked at run time (`Binding.withRequires`). `refs` are the global
    variables so far: the names defined by a top-level `let x = ref v`. -/
def Item.toExpr (items : List Item) (refs : List String := []) : Expr :=
  match items with
  | [] => .unit
  | [.expr e _] => e
  | .expr e _ :: r => .letin "_" e (Item.toExpr r refs)
  | [.decl b sp _] => (b.withRequires sp refs).bind (.var b.name)
  | .decl b sp _ :: r =>
    let refs := match b with
      | .val x (.ref ..) => x :: refs
      | _ => refs.erase b.name
    (b.withRequires sp refs).bind (Item.toExpr r refs)

/-- The positions of `insideLams k e`, from the positions `l` of `e`. `kl` gives the
    positions of `k b` from those of `b`. -/
def insideLamsLoc (kl : Loc → Loc) : Expr → Loc → Loc
  | .lam _ b, l => .node l.span [insideLamsLoc kl b (l.kid 0)]
  | _, l => kl l

/-- The positions of `b.withRequires sp`, from the positions `l` of the expression
    bound by `b`. The check of a `requires` gets the span of its clause in the contract,
    if the contract has its spans (`Spec.requiresSpans`). Otherwise it gets an empty span
    at the start of the body, where it is added. -/
def Binding.withRequiresLoc (b : Binding) (l : Loc) : Option Spec → Loc
  | none => l
  | some sp =>
    let check (bl : Loc) : Loc :=
      let start : Span := ⟨bl.span.start, bl.span.start⟩
      let spans := sp.requires.zipIdx.map fun (_, i) => sp.requiresSpans.getD i start
      spans.foldr (fun c r => .node bl.span [.node c [.leaf c], r]) bl
    match b with
    | .val _ e | .recFn _ _ e => insideLamsLoc check e l

/-- The positions of `Item.toExpr`, from the items and their positions. -/
def Item.toLoc : List (Item × Loc) → Loc
  | [] => default
  | [(.expr _ _, l)] => l
  | (.expr _ _, l) :: r => .node l.span [l, Item.toLoc r]
  | [(.decl b sp _, l)] => .node l.span [b.withRequiresLoc l sp, .leaf l.span]
  | (.decl b sp _, l) :: r => .node l.span [b.withRequiresLoc l sp, Item.toLoc r]

end Diva
