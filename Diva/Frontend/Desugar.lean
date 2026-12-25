import Diva.Frontend.Loc

/-!
# From the items to one expression (trusted)

`Item.toExpr` turns the top-level items of a program into one expression, for
`run`, `analyze` and `opt`. The `requires` of each contract become `assert`s at the
start of the function's body. The items come from the frontend (`Resolve`). Each name
in a contract is already the `Var` of a parameter of the function, of a global variable,
or of the result. So the clauses go into the body as they are.
-/

namespace Diva

/-- `not e`, as the parser reads it. -/
def notExpr (e : Expr α) : Expr α := .ite e (.bool false) (.bool true)

/-- The term `t` of a contract as an expression. `a && b` is `if a then b else false`,
    as the parser reads `&&`, and `a || b` is `if a then true else b`. `length l` is the
    primitive `List.length l`, and `t.i` is `field`. A global variable `x` of `refs` is `!x`.
    An element of an array is read after the check of its index. -/
def Term.toExpr (refs : List Var := []) : Term → Expr
  | .int n => .int n
  | .bool b => .bool b
  | .var x => if refs.contains x then .deref (.var x) else .var x
  | .binop op a b => .binop op (a.toExpr refs) (b.toExpr refs)
  | .and a b => .ite (a.toExpr refs) (b.toExpr refs) (.bool false)
  | .or a b => .ite (a.toExpr refs) (.bool true) (b.toExpr refs)
  | .not a => notExpr (a.toExpr refs)
  | .length a => .listLen (a.toExpr refs)
  | .inRange t a =>
    let e := a.toExpr refs
    .ite (.binop .le (.int t.min) e) (.binop .le e (.int t.max)) (.bool false)
  | .field a i => .field (a.toExpr refs) i
  -- the checks run at the start of the function, where `old t` is `t`
  | .old a => a.toExpr refs
  | .alen a => .len (a.toExpr refs)
  -- never run: the clauses with it aren't checked (`Spec.checkedRequires`)
  | .sameArray .. => .bool false
  -- `a.(off + i)`, after the check that `i` is one of the `len` elements
  | .get a o i n =>
    let i := i.toExpr refs
    .letin Var.wild (.assert (.ite (.binop .le (.int 0) i) (.binop .lt i (n.toExpr refs))
      (.bool false))) (.get (a.toExpr refs) (.binop .add (o.toExpr refs) i))

/-- The condition `e` of a `requires` check, as the contract writes it: `Term.toExpr`
    backwards. `if a then b else false` is `a && b`, and `if a then true else b` is
    `a || b`. -/
def condText : Expr → String
  | .int n => toString n
  | .bool b => toString b
  | .var x => x.name
  | .deref (.var x) => x.name
  | .binop op a b => s!"{inner a (condText a)} {ppBinOp op} {inner b (condText b)}"
  | .ite a (.bool false) (.bool true) => s!"not {inner a (condText a)}"
  | .ite a b (.bool false) => s!"{logic a (condText a)} && {logic b (condText b)}"
  | .ite a (.bool true) b => s!"{logic a (condText a)} || {logic b (condText b)}"
  | .listLen a => s!"length {inner a (condText a)}"
  | .field a i => s!"{inner a (condText a)}.{i}"
  | e => ppExpr e
where
  /-- The text `s` of `e`, inside a larger condition: in parentheses, unless `e` is a
      number, a boolean or a name. -/
  inner (e : Expr) (s : String) : String :=
    match e with
    | .int _ | .bool _ | .var _ | .deref (.var _) | .field .. => s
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
def lamParams : Expr → List Var
  | .lam x b => x :: lamParams b
  | _ => []

/-- The declaration `b`, where the `requires` of its contract `sp` are checked at the
    start of its body, once all its parameters are given: `requires t` becomes
    `let %requires = assert t in` (`Var.requires`). So in the body, after the checks, the
    precondition holds. A call that breaks the precondition fails, as in Eiffel or SPARK.
    `ensures` and the implicit `requires` aren't checked (`Spec.checkedRequires`). `refs` are
    the global variables (`Item.toExpr`). -/
def Binding.withRequires (b : Binding) (spec : Option Spec) (refs : List Var := []) :
    Binding :=
  match spec with
  | none => b
  | some sp =>
    let check (body : Expr) : Expr :=
      sp.checkedRequires.foldr (fun c e => .letin Var.requires (.assert (c.term.toExpr refs)) e) body
    match b with
    | .val f e => .val f (insideLams check e)
    | .recFn f x e => .recFn f x (insideLams check e)
    | .recAnd f x e => .recAnd f x (insideLams check e)

/-- A program is nested `let`s ending in the value of its last item. The `requires` of
    the contracts are checked at run time (`Binding.withRequires`). `refs` are the global
    variables so far: the names defined by a top-level `let x = ref v`. -/
def Item.toExpr (items : List Item) (refs : List Var := []) : Expr :=
  match items with
  | [] => .unit
  | [.expr e _] => e
  | .expr e _ :: r => .letin Var.wild e (Item.toExpr r refs)
  | [.decl b sp _] => (b.withRequires sp refs).bind (.var b.name)
  | .decl b sp _ :: r =>
    let refs := match b with
      | .val x (.ref ..) => x :: refs
      | _ => refs
    (b.withRequires sp refs).bind (Item.toExpr r refs)

/-- The positions of `insideLams k e`, from the positions `l` of `e`. `kl` gives the
    positions of `k b` from those of `b`. -/
def insideLamsLoc (kl : Loc → Loc) : Expr α → Loc → Loc
  | .lam _ b, l => .node l.span [insideLamsLoc kl b (l.kid 0)]
  | _, l => kl l

/-- The positions of `b.withRequires sp`, from the positions `l` of the expression
    bound by `b`. The check of a `requires` gets the span of its clause in the contract,
    if it is known (`Clause.span`). Otherwise it gets an empty span
    at the start of the body, where it is added. -/
def Binding.withRequiresLoc (b : Binding) (l : Loc) : Option Spec → Loc
  | none => l
  | some sp =>
    let check (bl : Loc) : Loc :=
      let start : Span := ⟨bl.span.start, bl.span.start⟩
      let spans := sp.checkedRequires.map fun c => c.span.getD start
      spans.foldr (fun c r => .node bl.span [.node c [.leaf c], r]) bl
    match b with
    | .val _ e | .recFn _ _ e | .recAnd _ _ e => insideLamsLoc check e l

/-- The positions of `Item.toExpr`, from the items and their positions. -/
def Item.toLoc : List (Item × Loc) → Loc
  | [] => default
  | [(.expr _ _, l)] => l
  | (.expr _ _, l) :: r => .node l.span [l, Item.toLoc r]
  | [(.decl b sp _, l)] => .node l.span [b.withRequiresLoc l sp, .leaf l.span]
  | (.decl b sp _, l) :: r => .node l.span [b.withRequiresLoc l sp, Item.toLoc r]

end Diva
